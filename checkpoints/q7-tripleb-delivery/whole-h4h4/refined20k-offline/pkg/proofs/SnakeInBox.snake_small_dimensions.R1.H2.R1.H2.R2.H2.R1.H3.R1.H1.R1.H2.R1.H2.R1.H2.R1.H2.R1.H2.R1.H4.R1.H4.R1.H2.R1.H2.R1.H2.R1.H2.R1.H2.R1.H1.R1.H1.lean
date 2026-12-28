import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c619c32863) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xdd5b324a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1021f43d86d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x134838)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x20238460881)) (.fork (leaf 0x1d61b43584b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf7de825a)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbfd782ee)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x129e4c276)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xde19c31847) (leaf 0x14685c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac728e3)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11a62d26e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xba1540e815)) (.fork (leaf 0x1de1bc2782f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e00260)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xced96242)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 4 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xea1a432825) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x11e23445883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11462126a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfa1b43284d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfedf625e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc758723e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x132e5e27c)) (leaf 0x1e639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xd219c32849) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12b8a6)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb6d66234)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12263d272)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xde19c17827)) (.fork (leaf 0xfe1dc33857) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x109e0c416)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xd65a5348)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1418d2)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xd219431825) (leaf 0x145e84506))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b924c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023f44087d)) (.fork (leaf 0x14624c41803) (leaf 0x15687c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x5d03a)) (.fork (leaf 0x1d61ac2582b) (leaf 0x14b866))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfbdf025c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xc357f2fc)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12de54278)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12a8a4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb2d5e2ba)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11e635270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xba16c0e81b)) (.fork (leaf 0xfa1d432855) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106e06262)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd2d9e33a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13a66d4d8)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe65c5250)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x63e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x116e2626c)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15222414809)) (.fork (leaf 0xde1ac3382f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1308b0)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xcad8e240)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x134e624c2)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d21e434865) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf3de0258)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbbd702de)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x125e44274)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xda19426845)) (.fork (leaf 0x1021e434859) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10ce12266)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12589a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x140e7a284)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da394668ad)) (.fork (leaf 0xd619c31823) (leaf 0x144e82502))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xdf5b724c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x20238440861)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x110619430)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x87)) (.fork (leaf 0x1d61ac3184b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12e8ac)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x11e80c)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12be50278)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce19c31847) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb0d5a2b2)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11c63126e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1021c437831) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105603262)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd0d9a244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x140850)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe45c1380)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x19a2744688b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11562326a)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14620c11803)) (.fork (leaf 0xe21bc3382f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x120810)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x133e604be)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d21a433829) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf1ddc256)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb8d6a236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x13a8c4)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee1dc33857) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x10ae0e41a)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd85a9248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13e675282)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 40 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xea19431825) (leaf 0x1448d8))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x12789e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3345688d)) (.fork (leaf 0x19224444809) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1358ba)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2102202402803004)) (.fork (leaf 0xda1ac3282d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfcdf23e2)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11f80e)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13065927a)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee5d5254)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb4d62234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x139842)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xda19416825)) (.fork (leaf 0x1ea1d432855) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x108e0a264)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd4da2246)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13b66f4dc)) (leaf 0x1de3b4758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23d4798b5)) (.fork (leaf 0xde1a433827) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe75c7250)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3cc6a8d3)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11862926c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xda1341680d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x121892)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023fc70881)) (.fork (leaf 0x104169) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf5de4258)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbdd742e6)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13b8c6)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0xee19c2b847)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1538f6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10de14266)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdc5b124a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x141e7c4f6)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 19 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23b4668ad)) (.fork (leaf 0xd619431823) (leaf 0x144681286))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x12689c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb215c2a853)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x85)) (.fork (leaf 0x1d61ec3786b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf8dea25a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc0d7a2f2)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13c848)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe95cb252)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac738e3)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11b62f26e)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xea1541a815)) (.fork (leaf 0x1021c43786d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x131832)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x122814)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13866927e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x114e2226a)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x11620c05803)) (.fork (leaf 0xda1942682d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xff5f725e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc7d8830e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13365f4bc)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d21a433865) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf0dda256)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb7d68236)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12363f272)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xde1ac1782b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x151872))) (.fork (.fork (leaf 0x10614b) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x124898)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13de74282)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac7386f)) (.fork (leaf 0xda19431845) (leaf 0x146685508))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x13224444809) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x111e1c436)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x73066)) (.fork (leaf 0xfa1b435865) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfc5f13e0)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xc4581300)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f65727a)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xed5d3254)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11a804)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f637270)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x14227c1081f)) (.fork (leaf 0xfa1d42a835) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10760740c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x123896)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13ae6e4da)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1bc34867) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xe6dc6250)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de39c678c7)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11762744c)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1025fd260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xcbd9031e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13f8ce)) (leaf 0x1ee3bc738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023fc778df)) (.fork (leaf 0x1d21a432829) (leaf 0x159eac556))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf4de2258)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbcd722e2)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x126e46274)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xbe15c27847)) (.fork (leaf 0xfa1ec3585b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10d613266)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdbdb024a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x14167b4f4)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x103163) (leaf 0x145683504))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xdfdb824c)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023c440871)) (.fork (leaf 0x14622c41803) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x110e1a432)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x5702e)) (.fork (leaf 0x1d61ec3584b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef25c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xc2d7e23c)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12ce52278)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x10f1f5)) (.fork (leaf 0x1ce19c23827) (leaf 0x15069928c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb1d5c2b6)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1388c0)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0xee15c1b817)) (.fork (leaf 0xf21d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105e04406)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd1d9c244)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x139e6c280)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14585a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1288a0)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x19a2344580d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13683c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12222408809)) (.fork (leaf 0xfe1bc35867) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x105147) (leaf 0x1005f93f0)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc9d8c240)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1346614c0)) (leaf 0x1da39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10ea1b)) (.fork (leaf 0xe21a432829) (leaf 0x149862))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12c828)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb9d6c236)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x125643274)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x20230440841)) (.fork (leaf 0x106a0b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1338b6)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xd95ab248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13f677282)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 6 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023c4778d1)) (.fork (leaf 0xea1b434865) (leaf 0x148689288))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3544e895)) (.fork (leaf 0x19226444809) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x113e2026a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2402803004003004)) (.fork (leaf 0xda1ac2682d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12f8ae)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc658523e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13165b27a)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21a433865) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb5d64234)) (leaf 0x115195)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12163b272)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xea1941a825)) (.fork (leaf 0xf21dc33857) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd5da4246)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13be704de)) (leaf 0x1da3ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce1a433827) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe7dc8250)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc6b8d3)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13783e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde13c1780f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xcdd94242)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13766727e)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023e470881)) (.fork (leaf 0x1d61b435863) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12d8aa)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11d88a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x128e4a276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xbe16c2784b)) (.fork (leaf 0x104a07) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10e615266)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdcdb224a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14267d4f8)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 8 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 34 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac6686d)) (.fork (leaf 0xd619431843) (leaf 0x1438d6))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x12681c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1021f42e83d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1348b8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x5)) (.fork (leaf 0x1d61b43582b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf85e925a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc05792f0)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12a64d276)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee19c31827) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1298a2)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc728e3)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11ae2e26e)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x13a2540e815)) (.fork (leaf 0x108a0f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x103e003fe)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xcf597242)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x137e684ce)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 34 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xd219422825) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15623c45883) (leaf 0x2b3))) (.fork (.fork (leaf 0xe214427849) (leaf 0x114621440)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1b43282d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfedf63ea)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc758730c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13365f27c)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xd219c32829) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf05d9256)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11b806)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x122e3e272)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x620bc1682b)) (.fork (leaf 0xfe1dc33837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x124818)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13d673282)) (leaf 0x1de3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3ac738cf)) (.fork (leaf 0xea1b432863) (leaf 0x146685286))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe05b9370)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x18624c41803) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x111e1c268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x6704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfbdf03de)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xc3d802fe)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13d8ca)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1478de))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xecdd2254)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb355f2bc)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11ee36270)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1422741081d)) (.fork (leaf 0xfa1d432835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x107607262)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x123816)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13ae6e280)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xde1a433863) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe65c5388)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c678c7)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11762726c)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19222424809)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb212423809) (leaf 0x101dfc260)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xcb58f240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13f84e)) (leaf 0x1ee3bc738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d21a432849) (leaf 0x159eac292))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf45e1258)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbc5712e0)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x126645274)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xea1942a845)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x10ce12422)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x14167b284)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x145683286))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xdf5b736c)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd219c32863)) (.fork (leaf 0x12622c41803) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x4e01c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfadee25c)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x11e88c)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12c651278)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1ce1dc33827) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb155b2b4)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xba15422815) (leaf 0x138840)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1021c428831) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105e04262)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd159b244)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1408d0)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 9 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x390360680ca18822024) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x128820)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x2bb))) (.fork (.fork (leaf 0xe214427811) (leaf 0x115623444)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18620c21803)) (.fork (leaf 0xe21bc2782f) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xffdf83ee)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x120890)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13466127c)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e47a8e9)) (.fork (leaf 0xe21a432849) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf25dd256)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb956b236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x124e42274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x133836)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xd8daa248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13ee76282)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 40 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c4778ed)) (.fork (leaf 0xca18c22825) (leaf 0x147e88288))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe25bd24e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15226444809) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11361f26a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1b43582d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f82e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11f88e)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x130e5a27a)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee5d53a8)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb5563234)) (leaf 0x3283505a09812a24842014)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1398c2)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x15a29416825)) (.fork (leaf 0x1ea1d432835) (leaf 0x150870))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10960b264)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd55a3246)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13be70280)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xd219c23827) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe75c738c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b8d3)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xde19c2782f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x102dfe3fa)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcd593242)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x136e664ca)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023fc60881)) (.fork (leaf 0x1d61bc3686b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12d82a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11d80a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x128649276)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xa213c2684b)) (.fork (leaf 0x102a03) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10de14426)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdc5b1360)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14267d284)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xd619c31843) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdedb624c)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbe16c2b853)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15587a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x110619268)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7)) (.fork (leaf 0x1d61ec35863) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf95eb25a)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xc157b2f4)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13c8c8)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xce18c23827) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe9dcc252)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3cc738e3)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11be3026e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1021c437869) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1318b2)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x122894)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1386694d0)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 20 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe45c124e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x15a2744688b) (leaf 0x2b7))) (.fork (.fork (leaf 0xc214427811) (leaf 0x114e22442)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12620c09803)) (.fork (leaf 0xe21bc3582f) (leaf 0x14c868))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xff5f73ec)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc8589310)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x133e6027c)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d21a433849) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf15db256)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb8569236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13a844)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1622b41882d)) (.fork (leaf 0xee19c2b837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x10ae0e264)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd7da8248)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13de744e6)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 40 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xea19431845) (leaf 0x144858))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xe0dba372)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15224444809) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13583a)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x79072)) (.fork (leaf 0xda1ac3284d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfcdf225c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc4d82302)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12fe5827a)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xeddd4254)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb4561234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11fe38270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x7a0d416825)) (.fork (leaf 0xea1942a835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1328b4)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd45a1246)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13b66f280)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23d4798d5)) (.fork (leaf 0xde1a433847) (leaf 0x14c691520))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe6dc638a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba36c6a8d3)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x117e2826c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13a2340e80d)) (.fork (leaf 0xde1ac2782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1025fd3f8)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x121812)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf55e3258)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbd5732e4)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13b846)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xde19c27847)) (.fork (leaf 0xfe1ec3585b) (leaf 0x153876))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10d613424)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdbdb035e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x10218428821) (leaf 0x141e7c284)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x107163) (leaf 0x145e84286))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdfdb836e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023e440879)) (.fork (leaf 0x18622c41803) (leaf 0x185703604))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11161b268)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5b036)) (.fork (leaf 0x1d61ec3582b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc357f23c)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d653278)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1161f5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12a824)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb255d2b8)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11de34270)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x4207c0e81b)) (.fork (leaf 0xf21d432835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x106605262)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd259d338)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a66d280)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 5 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe5dc4250)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba354668c5)) (.fork (leaf 0x19a2744888d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1368bc)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1322240c809)) (.fork (leaf 0xde1ac3384f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x130830)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xca58d240)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x134e6227c)) (leaf 0x1ea39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x110a1f)) (.fork (leaf 0xf21a432829) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12c8a8)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba56d236)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x125643484)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x1021e43a859) (leaf 0x152874))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10c611266)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd9dac248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1428d4)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023c4768d1)) (.fork (leaf 0xda1a432845) (leaf 0x148689510))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1922a444809) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x113e2043e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x640a813024043084)) (.fork (leaf 0xe21b43282d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfe5f525e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc6d8623e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x13e84c)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21a433865) (leaf 0x148860))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12b826)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb6565234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x121e3c272)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x7e0dc17827)) (.fork (leaf 0xf21dc2b837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x109e0c264)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd5da4346)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x141852)) (leaf 0x1da3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1bc33863) (leaf 0x14d693524))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe7dc838e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c728e3)) (leaf 0x11018f)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7a0d40e815)) (.fork (leaf 0xfe1bc2782f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xce595242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023c470881)) (.fork (leaf 0x1d61ec3686b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf75e725a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbf57723a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12964b276)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xde1ac2784b)) (.fork (leaf 0x10817b) (leaf 0x154878))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x10e615428)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xdcdb2362)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x142e7e284)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117e3a887730e751176302860304d9116e2108828889f1c6c22744598c0217fc13644578af6222a22ac88b0cbe15ea229c8950f2a1edc42f80a3111d11463ca87ee889f1c6413641c183822232226c76f0e75112e37486eb11450a9e15388948893222c32f843e888f1c7c3008546888b1c7413643118622224a221c5fb112d110614084f2887f222c3a8857a887b0b2c162826a887721144154439911e053c1134437828e10d61bf837b04dd10ce0dd888c8863002440c885710ed10be44b883910a2108a215c6dd126a1b82214c845108e0d42211c82f112d10863ce879f04d9107e37686e704e10806100826d0f3e225a20ec57f111510662c1888a8813043c088826e880f1b7c4494401911e028c10e84eb112a1e84414433986760ce413543ff810e03921fec317063a09ba1fdcd211a610b0e1618b6487ef0b0c5b143f585862d821f9c2c316bd0fc61618b5c85430a8453c43ed854229da1f3c2a114e90f5e1508a7287a70a8453842ab855629aa1e6c2ab14d10f1e1558a66878b0aac53243bb8556298a157c2af14990e4e1578a4a871f0abc5244389855e291a1c3c2af14890dde0058a3c85770aec4f64367857627aa1b0c2bb13d10d7e15d89e6855b0ab44e642b3856626f21adc2b313750ad615a89ae85530ad44d642a3933e0a8c154899086970a8c4c64347910a1a1a1a2c8850ab50cb6444853c85f31a643db42e781460b961f5810085c71c543b4873685a70cfc13542cd96ee2de4153c69b054e224a161cb5900022d6a160c1b7111900c60808031020d0afe409888d057b017444942b78f461e9413642b1938a024c4e342af948209dc52142ab94be29840aec88d02ba223c2e48894854b293c46d8a50854329b413d8a6e853b28b45158a0311a62812005c9f100160ae415d8a27053a27744f689fd00160aec1568a27053a28a45088a13140628144fc89eb057a276a14eca1913a6232c4ea400b857e0b0415d89ef0572278415b89d10566270c15882a1054a0aac157829d001634bc69689528017002c4b0429d853a25ba157c2af12f10aae1558986854b0a944cb42a18542269a158c2b113690b064f88a00857f0aec15c82ad142a285c5018a0513e227f44f689df057b27344e288c3138d0a8e151897b04e625f2151c2a312fd0aee4f1827913c90ae615682b7139d0ab615c82bb055a0aa415189a11346266c4c78991131625fc0c6897c85770ad44d842b9856626fa15bc2b7056a0ac44d942b78566270215ac9a9000626aa159c9b704ea26e2158c2a1055a2692150c2a505422652152c2ab054a2612155c2af055625da157c2af056234b469589508563002c4af42af853a25b2156c2a10552264a150c2a50542260a152c2ab054a25d2155c2ab055a34ac694894e855b002c4ae42ab853a25aa154c2a105462602150c2a5054225ca152c2a5055234a4693894c8553002c4ad42a5853a25a2151c2a112e20a8c1528d251a462522152c00b12ad0a8e14e896485430a841518d271a4a252a151c00b12b10a864b3829d910e258a005c88312a90026004891300150a6e004891100150a06004890f001509fe004890d001509f600489090015001e00488ed0015001600288b3000d09ee00288b1000d09e600288af000d000e00288ad000d000600088ab000509de00088a9000509d600088a7000509ce00088a5000509c64448885113d09be4438883113909b64428889113509ae44188871131099e005888100110996005887f0011097e005887d0011095e005887b001109060058879001108fe43a800a847321cc005423790d6002a11ac8690015086640e800a84071a7c00342018cee000a0ffc671001507c62dd800283db16e400141e98b6e000a0f3c573000d07862b88006836b15bc00341b38ada001a0d7c541000d06b62918002831b1484001418b800e147c0024189800e14740024187800e146c0024181800e1464002417f800e145c0024173800e145400241718006144c000416f80061444000416d8006143c000416b8006143400041698006142c00041678a0e00220b2c5030011058e278800882c313bc004415f899600220adc4c7001105661fb800882af0fcc004415387e200220a8c2c1000904e615f8004826f0af4002413585760012099c2b9000904c615b8004825f0ad4002412d85660012095c2b1000904a61578004824f0a04000411584fe0002089c27d000103fe13d800081fb09e400040fb84ee000207cc273000103de138800081eb05cc00240d382e2001205cc16d000902de0b38004816b059400240b382c60012058c161000902be09b8000815b04d400040ab82660002054c12f0001029e05c800480ff02dc002407d816a001203dc0b3000901e6058800480ef02bc0024073815a0012038c0ab000901be054800480db029c002406b80fa0002034c07b0001019e03c800080cb01cc002406380e20012030c06f0009014e0368004809b01ac002404b80d2001201fc067000900c60318004805f0184002402d80620002015c02f000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xe2452a42a98b9e2a0208ac35f0b960ac41ad82a9069617ba089c11301f204541ac8437084d16ce292826d0a7216ca2a4c549111d156e13a809d0ab504ee13b818302aa04ea2dac8950d2216d2378c0010d2a19e214dc29b10e116de00085b68dcf1914448459384ea164a2b6c22d028a15b42af457184e616ca040c275014202022a5c2750ab5151e2b888968a87223c0a7854a8a831f0c3e285430a81002600488768a3f147c445450984ea151a223c275088d120e0048482896712cc00483e309ee1422370c37511920dba2bec88b0afa247420c46df833a235c0cf46498c92224205dc27901751896312888e8c43188444746238c46223a30fc61f111d19ce00386728dbb000433c46db8f72225236cc7c111291b4e3dd88948da31edc44a46cb8f7e2252364c6db1125141614d850481d303a4445457b8af6222a361c57d1115192e32588908c8f191c44844318eda10c2141c001050509f613e8782885710ac44946af8dc6224a355c27702750fe613e83f88d4309d404040ed81da222a072c0e51115039e073888a81d703ac445469f84e600ca0dec1bd111905d613d8174837306e44464075800601d22dec2770b790886110888e8447088c447421f843e223a112c225111d0c2e18588928d3b0a6c43843138626224a184c30911251a6e41788968d27002443b468f9052225a326c64d11211a2641888968d0f20b444b46839056225a340c2750a8d19de3248890871f191444843618012142215ac38f06c228d45168a2b0cee0d8451a829d145628b451b85a51432287450489f1056919de08b888a86c30d8433b868106c227c415a8a0b13e60d7c2e582b106b60aa42f7834b131222dc4c5468186c2281450489f1056919de5018a0913e20ad2287cc170a1e306233ac74d0e710b7616b82dd04d519c644b885f0bf615fa330c0c9018e09aa248c88b0a66124232ec88d029e07140e0464184c2015c080463f880a09aa2f7c5ef133911862308cf48c731184679436186c2288a158c2b11391172e2e589d68c67223c0518261043918b6668881519a50c7e5e4831f179506ee13a833b0375189e580862d1605187613483ef0b36040a30dc7510e71185e35e8535008a222a30ac2d90e71183659f82691679182e5878b1116022c0c57a88eb15d918265e486ef1795038e44580e5119e038a303c4350bff0cc41de8358837f06fc44645f9907e20e445145d98526135c21345d3896e05ec24945258ba61764136426984d22232187c30f11250dde2ed85dd04d90ae61398524855f1fec35f42ad911e1714314862085571c34384826c82170414464810a854b0df41bc88a085432f241978bca80170a942fc82a105560acc52e82af001627c415689f906ee0a74506400b86ee0a7415c8a11144a002c51f45f98b9e2a1a152ca99152e17e41528a888bf30acc52c83cd07da0e4e2e78a8485670e4c2fc8361144a0acc15c8a128bf328ec1b08a21143228e451688d514550d861598a0f13e20ad615189f485670a8c15689fa85470d842fc85ff05660ad42f782a28bff0ac44e545f98b9627622f7c99900be266a2f4cb4b000e2d322f2cb85000a2e1a2f1cc5307de31422efccc7100633221b3cd110536344a15dcd190012346a15cc2ad13fe0aec2e582b913b90ab61b385df05620ab22efc5cb13b5173e53d88910bbe29f2166c2cd1129087610e888e8b9b22340e480510865116644b8459088a20a22e5c9d3014a27522e4ca2b145a16c42d58270808f222c29a8883008d06ee0448080836f0ccc1438358816722340db80b30375170617982f106b116ee13c826e8b731d4429986b68b6f0a7c16b82828b6b1f443e045b38a4e14922c9c7110aa2151a2c3c5870839160e44785490b03026c137457f912e20a449c882e85a70cf41694227844e223a2bcc06d00e207da03dc0a700f607da2bbc89710ba1e54414412d86d604b41b842e590260afc17288928ae7076c0ee826a8ae321043c388308adf1604445456d918a07ea2b5c17b0ad305140e281a08abf08b40a281fc8ab70774040405f80be22322a9c4990806109a2a6c6f70dfe09c22a5c22d0449152610e8223016a1516117826e8a8716b42d788a28a831f243e287c30f8e09c42d385a9114514f665387cb195114de0fb88bf03f514c63b0876d1145148e38f87368a4316cc2da88a28a3f15442bd451d911a224c25884b708c60c240db812b0a3702cc13744458e3e111228cc71d0e71145e67b84eb19f1145638f87388a27224433585fb0c95144632f86468a1f1cbc39682708a1b1a04285c4d706a1141e46f81bc8a0718e445145018f321e5c136430d861a224a279cab5159513c65808233160513be2d085a3095913b63b7874089c322542e384e089d3152422344e78ea21cea271c4cf03f5138644a885f084213763dd89350f7d09fe66d827f19b9132e3a8844c8703305c1c08c188993329c65487d10fa609c2263c261021513165f68bfe897b317c13e8c60895f33ec25744bb8c4e223a25cc64b112112c644984b706190a061408d04895f0a0468144ad90ae214445144a98f7a225224ac71d08b91246445865f0af9120e42b866f10ed120644a87b9128e1ef2234c5d70fd9119e446843308c6130444a880108a111961aa88f306ad118e44684b70865118667784d919e10a0667f82811a01)) (q (ReplayFast.packedGroup 6 0x2abc0e68ab0871b305c1c68c18915309bc393803d10d9229e0518100914b2b5c56f489f829607d244ec7a3113118ee580863b1605205e0a5842c8013205c004489b90021fa244cc67d0db9222616d82d504d5221e5b3829516d10f5662083d518852216052836a9107246435e4881981e309243fc05b0fd921f629287e8872b0e54137487b8e7a1cc41408743072612bc1f6462b8c5609c243ccadf15e91a1620f82710d0a0aba43bc54f0d0121d6297859f0add21ce29988090d6d159e2b386808b3b0a2413540c5911616742aa841c8187030c062826a8443088446f822290e31714312480f901e21be3fa87ee90db067446c81a28c6b0a441bd83588c5f18142e8852b08b9161e20f86350c5d142644585510b0e1422435c38f1242192a434c529057102ae042857304d602ac0fa486384a6192a42dc88f045a053c11244dd89ba22522e8c5d50ba209b242ac4d702960d440fa828b0ae514ae29582b88f4f1e9c44b4085867e030c0424853911e08bc04d8220876b19841da45579116155c2ce841c90931e243c5826c908f19fc36e46238bae193a25dc4bb123e188a417c67d0de120b6275868e9053073c0ea8434904f09ac2b9813a903f09a4325481d8392010436f481b918a0d5a112c88f044a23341134507911a141c21944d989b21a0a3fec5d70ffa1fc201cc2cf018a00e231fc4030c7d205644a885f111d097612e826311411fde3be8727011a11923f6c037018a05e434f47e1828e06823eec28b05051f6e134838e8faf19a4328864a8efb07140e484348edb05f41c7425b84b6192a396c1550d551cae252814b0e530664471819a8e4f07140e4826e8e4702441a843b587c20ed22a5c5d710021fa2042c0a1010a152a390c2530a251c3602081c9033d1c1e44b88410f1a1a0a01cc039030a1a7a37fc2df05c209aa317c44b0c5e107a076c3811849039e44580ed1182039a37ecc81192d0f9e6398c4707cd1bd660e8c308de72fcc60646e397e6301a348cbcf17c90b361668bb88d172e8c5dc45e997462efa2f2c5e90bc919e65838b1c8c1b2c1c59144fb89f62bc22f7cadb15e1178e56d8af687a70f4c565405980b22a9a2efca8d154d173e5468aa08b971584655872d192915862ae872d193115762b0855d0e5631d22b0c5e3190515761f883e70e5231221f8c3f10e4e30ca1f8c3f10e46307a1f8c3f10e4230221f8c3f10e1a2fd21f8c3890e0e2f9a1c4c34b0dfe2f421a5c2cd0c1a2eea166c2cd06960e241f88b6e859b0b345d2434b8aba0d2c37e8b348abb14fc37a8b1e8a7f13f43798b0889fb13ec3488af289f713ec2f78adc89f70f4c2ef8acc887b000444986950dc61a8c33c43d3870e173c55b438780b20f4c551405987760e1c5474033801e00341398059087a00ca270c16f02d61382274c2750ac213a2261c77d0d1511e63be855c88c321bc29f440f8986103a1fdc4fd08f1012627d804885470a8c3b642a98546287415485cb14650eee15183bb07f6287a13fc27f08c11d2e13f874a8e7b1cf43a547d5994a32da3e5cca3196d1f166528cb48f87328c65a47c198f6323a3dfcc7b19191ef661e83f48f77305461547b9982630aa3dbcc1518511ebe6098c288f4b2fb460047a1978a2f6a3cfcbc717b51e6e5e38bdc8f270f5c5d742c396520b0a3c1cb2b05851e0657f8b128eff2bfc58a477795aa2ba2005c00b15851dce0058ac08edb28741dd42a38eda0a8c4fb476d93e6282a15dcd0905750fb668382ba879b342468643939a0e3432159c2b315550ad61598aa880170acc0058aac85630ac454842b38eda0e4c1f683cd056a0acc52d476d85622a523acc2b115250aee68582ba850333f4140446199da11823a5cceb08c118e667486388e87339c31c427f998a09fa39eccc304fd10de66084368e6332fc21b43f7997a0fda397ccbb07ed1cb663f85e38e5631c21facc4f07e90fce62683f2897b312c25e85e318b112f625e8c668e571ca43958c450bc63152395c4bd18c51ca6617872798361c8e602872197e21c365f18707979a1bfe5db860d859a2e821ebcb7507ad0f1e5b983c6878b2dc41e245e596da0e22166c3f10c1a17945b582cd16f517962f28b888c1b2e4c5ca42c396760b0a1afcb3906bd0d6e59b835a8bd32ccc1a543f18dfa0fc42f48b310c1a2d022f4c5e9169d1bf658d86f5960a1bce577869195b217be56485df9566173e54f83d3870e2a2a1ddca3105510e1e2e585cf07a60eec5298a2f070d173e2e78a7e8b97286c1fdc9f3140d04564c5811486cf262408a42bb87f60aec1b38d1685770aec68f43fb87f6172c1b38d148b970aec68e427f84fe33642ef8cce84ff09fc6714437886e335c2ef8ccc886f09fc67043f787ee33542ef8cca87ef09fc66f43f587ea178c62e43f5897a31aa1f9c3f30bc6316a1f9c4bd18d10f9e1f385e318ad0f9e25e8c6487af0f5c1f382cd17050f9e2f28b9087af2e4c5ce43c7878e0f5c1668b8087af17945c743c797262e6a1e2c3c5078e0b345bf43c78bca2e321e2cb9317310e261c483c5059a2df21e2c5e517150e265c98b9685870b0c1c4860d16910e262f48b5686bf0fdc1af860d168d0d7e2f48b5486b70fd41ad860d16890d6e2f48b5286970fcc1a5860d16850d2e2f48b5085630ac41f382b514ae0f1a158c5cf15050aa615483d7078a) (q (ReplayFast.packedGroup 6 0xf5c5d8494b878e2eb2488c3c7175512f625e894a87e730ec1f944c18982223228ec0650a391e8e3d189508fbb0b74135863f0fb92426385897c85f30be444a472389ae1c8a054c0ad015120be48888968a5b093c484431b8a52222c296831a8a1b19f428647d78fae2242415c89710821e1c41547098e1220ba425c4db10951c5e38b85668f231c743c848e588ea25e23bac8e5111900263ba800885530f3c154486b90d622421a2c09306890d1e14a83468bbf1d642ef49cf90ba1a224e6c8450d0d21864308686939717dc34149c98a5e1af24e3c14b03e5271661c83f29387016c34f45c38b8616f245dc795112d041e08388bb02111ef63de87be938314f444a47fd8f0a204c3fe49bf984226f64a58c35097926ee32f89b08443007c00b888f0a8a025c11049b98442223a48ac88b083a24542b749b787de041a4daca2d023a28aa03ec07700f926ce4488253136319dc4958646935f132444a49ad8c12224a481cbc912062f2a37ac6f507cd01f603e81f69357224433386550c951e662ed87990fcd26a63b7874d0e8122e640187ee8b57068c45c81a0822f045c2d5888a85f3204c17c40e981d2222a4d3c13704dd26960fa807903f5268e4478aeb0c4e268657a8b0a92ab222c5028954933f00f40e481a4856f0adc36e4545845a1512389c7130e2e09b2305cb110c162bac57a48f58e2a1dac39b430f91260c3c47a830c8fbb0a7c19987dc933b21742a3490d8e1624324cdc4a10c7609c24ccc88b0ea214cc36140bf8e161d3439c40bd817a02fc135497988e6225413787d112f1265e4a48c88932b12dc1604993851a09ba4c8c09303ed263e4778354931b0a4446048cf8202233c081498b8ea61d241aa49898bf6218441946e1854e1b824c3c37111ea0dba28dc1a1009a146a460c35911820d4a4c2c8910ba214424bfc16d02d225fc448498380ba12c24c0c0a306e125be446896f00cb224c4468055096e0c34032846292ff195c2e8864692fb17dc422883292f717ec42f883292f3000c13849778d2e1b723c8c791108d25d644681bd117606fa4b9c13f049e07d24b8c7510e7125be02e851c92db20043f84815912209a4130892110d502a6054813b102911264458533089125a6129896880c30184025819e92d7192c13481c092d304fc0264967829a067a4b2c0a30205258e25c826908650a1e1aa835901120a1c1354961820a01bc080481b903600c4096826e92bf224c3048bd292bb217c347481b821e026408341b786660a1c40d81b688530a4c214495b8ea21cea4acc28f0849255e03e807703e5116e44b885f08b5255646983ba92a7175429c852a869f254c1a7492f812224bc26b8953920a0d423aec76f0e6d1d5e3ab875d1145254614a86dc856318b454e888d151222ac1588aa5157121ee1b3887a8ac30f544598115110e18b42b047bd87aa1ef21f3c8b307aa0f9a397c3670e5d157631688b307aa0454443855d193912f61ea84bc8eb318b43ac45e5910e17921e2c887078914fe31681150a7e2c8a1e3c887078d1e4e4438792856b18b415a494f8c5a0ac202cc1150c5a0162159c62d05650d2e3168887022a0d2a166c1150c5a221c16644fb8c5a045427d44fd8c5a045427e4389822a18b4443838917c9253608a862d0a7e2c721c3c62d022a0e1a1ddc62d022a0eea14ec62d022a0a723bbc00b0eed1cf61b3873c84ff0d9c13f474b86ce1d2a21bc367086d1cc61b387308f8322cc3e047bf91661efa1f9c3d507e50fd61ea8c3f07e9252e4598c76929322cc63c49418eba1a72026c19b009a068249ec293077a0cc41a8493989e22c3a49bc7f30ff2228a075c31907f22282074c0eb116a03a249ac69511311c46387871104d923960dc88e5038124ce021824f0e550e2e198843508c90e161c2838b114124be04884d7069d249644b85fb10c21a3a490c5fb111d24761e08464923328b42d28a2a85472fbc1c082a2922722442fd88910a2619ac490864487a704543168a9d07a524463c686888637093c072431986320c6c450490f8ed21d02486c7490e71242e045822f03f924260a58908913f135c44f4909808612940d24907863e2ef447ecb9f174d23de45983d518fa2ed44498ba9177a2f645f58bfb181e309461c83f318f2322447b8c8518ee12f461a8c2118162fdc5f488f997a62f5418f8b9f0d1523de1b38ca1116e1f543a5873111b70a043a184af11b523ce1bb87e690fb200443e48ed87ba0cc41b548e1896e13043b9c7fb0fdd002e3168773001622ac54d400b856a002a459cc6d0f4e31ba316ca4f029a29421b3c62d1129045608a88b3111614d41b343d5988631041ea88dd8ebe222a46dcd0f057515962b2868091b300dc24c804f8296066a01ac04f006a1a7a3f0c1c50fc12356456863504dd1a3642f8795106519ee33d868d0db9234e51681171455080e10186ca91a31e3441948cb8b42168c451487590ea222a2acc0930ab211922cec4a502961cac213803b0b3923263f2868e918f1ffc14d420384061b42461c0d304dd220e44186be90b30c94137400990b2002245bccb31922326a44fc091113d076655781d915611286580863716050aa625084d10a090a8e5fb8c0b18410a76151829d05510bae17582ed033522ce1b38045022922c65d38bbc915f03a402580e4915b02341bf84649157) (ReplayFast.packedGroup 6 0xc84550842480a7072402986de8a13094c2ee88970f2a222c22e83770d0615fc431881f0aa2164c41b88570a121074052852102052a8e3b888ca9543134c4504a9f89de232c41b868885070a7c1414a9b8f0a1dca54cc8030fdd027e063809f02012a5e07f8572952b11cc23a826e9527224c445889509822a0c44b8795141a1f9c40788b90ffe28f40a588910bba0ddc53e845d0aa21d842bf84ad0caa2984123819b03fe218a548c52f0d712a3e3c288130ee52a365fc8c0b07023082545c76f14f9171e126819c8b87171c2e14a878132041a542c26d0a720ae24b6c79512d92a0e3cb893492db175c4b645f1908a17c2540c0a3119d29fe53c86e294fb1d243a042cd859a0d2c3488a7b863e2e7a53cc68b0d2129de33e89768ac3225c2b086829397225c42289ca94eb22442eb85f70c8d29ce42d858290a3214434446238bf6188a538c12d0a9127c61bb88f893cb10dc46d48f98ff61fc23bccbb511262ea45de88f88d271de434949e38a621d0249cc2790e4d246e34a86dc8a8f13ac2a342439602090c58148f78ed61d02459c5c509b915860a5856086db026c1b64887922a15bc29a819a8d2f1c1434b889c90f71f343e788a28e8714a42bd46af9126101c48d86ae8c5b14e4434453d912a324464d853c8b971d0c257456189b62104213451784a6191a1ebc9e313e224e41eb43f78a2e278c47b43d3927227c41e943d58a2e21ea1b3c93913e2278c4f28560822b278c49c89f113ca0d9c31688b307aa221c08a85cb07ed15764f1893913e227942ae469193c61a4229fc9f1127214fa3d2c9e30f4913164f184c480b327c402c42cd93e224e416644fb93e224e427d44fd93e224e427e494d93e224e44a6429d93e20a72279c93909e5002e49c800b15a62ba2140c517050112be28b84ae94df278c5f44a6d92722b42535c939159d29a64f18bea94cf136c3414a658492071c0d04a6386ee1fc2530c75b0a6a15ea52fc5c70da118ae34c86d88c5318a43154a5d8e9a1ce2019c26b0cc200ec0194a5b812e040a355c1410d550e2601d8a08869724e44f189f106961a44520838891b7145c3a588da94b31e5444a4a5780a6012c1fc4a5589e22baa529cb0d15ae17ba528c38304dd1c1e44b870b0e0d293e306835a949b1e543384a4b912e210c4e54a498ff61e343f44a478d0e250c4f549a782a203d4137406380fe018c4d34a4587d20d824e6c8970e162732521c14b127d29065d989031769145e28b889519ee219c67c45178a2e223a3bbc93915a21dda305cafb0c15260e4c18892947f225c3ca869a9053200423441d1905207441524247883a245c20c4243848e090c1374a3d82fa2232396c1410e5924e656281df158d17f64478aed15f224e20efc8910bfa077c44746f797921bdc5e54a3b8242040a51cc2890cc128de4cb8c9e8adb15b45174a358cf21792519c0b701ea0892518c6e30de928be2a2826f011e07f2514c373119a0dd24d0cad709e22b7c4d04a278296242e127890a87870f441e14955828e067a1c3c9f11432234c1c3414391260fac02e8893096e0b24184413b828604ea113c545044d0eee4f883bb12a928964888bc0902f126440b4a238296276248cc09303e917d62f985f504d90eee1dd829d12322862510c5290ea21af250fc45d112116f62ed85bc87870a4c49743b987720f0a50ec04500861af2223c0a50146111c44740e780c6039a50dc2a7080d285e1ad8b0b16412856199826a920b0dac482836c94270a8c4de435b93ca0d6a1ebc9e507ad17964f285e486bf27941af478393ca1e0a161c9e505850d2e4f2834a859b2794166438993ca0e22508c7510e81283e14b8282941b1e54505c8130fdd282606480570d3d039e445803d01cd281e1ba807306d516fe2df896694030cc419b87388877225c385843a93ff225c38a868e93fb196432748a5961e182c31388a4927f135c0fa47a990061ea43d384268db72254368893f0db514f66568caf0a7a31f437e48e5994e32a43e988e493f72f245e582a110b127e611681fa93ef07ec0fb825313eb024c2bd49f3846208ac45049ef8e921ce24f6cbc90a9a2f2a346c8030fd117c62f8868c93d70cdc34749e989b61a6a4f3c225045a160a2d6c0a307c20daa2d3c5a70b5a13224f2cb2f04a62cb2159c2b3153a2a924f1cbe1066e2f7a472cca711ca32a2260c4c11126204c44a49e189b621041aa413791260a641ba81370621277e148842493bb1bbc192889293b7136c34d49d98122093c0fa89d791d207ca1ffc88b04d6030c1ff40e391160f4402180e293ab224c02e83e50611274e0e581c71141248e3f789230fcd27461f0803092fb2a242ef8ab9157622ac54d85ce91a3217c2f8884311a125e633e82ab0db9188e335862292930ddc335864e819b133c212404980920332496c2bf058123ae04881f48a7714ec29c830887870f0c45041d783f623140fe41d183a2075c21a44bd89b612f23c0cb0104862c0a1abc357118a0d623bfc7810efe2c045818af915da23ac57547c1866e0cc439b47bf8e921c2c3a041b58d8606d42bd401580220054169829f07ba0daa25ec8970d0624b434443f587ea12f21e2c3f50f7d0d6e1ad83c4856b0ad455e42b385662afa25ec9490f810fc64a48c8a87cf12f460e8c3687af0f9c44381150c5a0fc21e3c3c7110e)))) (q (q (ReplayFast.packedGroup 6 0x128625085c894db195420e4a6b92962f0233cc67913d92126424884704d929a64ab80ba94cf145c0fa462b976a224c5d4868b177a2e7c18f80aa87db225442e862a87270e4c1f64a6184c2028c1f08a709347268c1814a5d853a173a52dcbc114a72f5c52345e3973e1a2a0d4cad715be178c0d4477398223092320c6610c811a2e2f480ab0ee618245da868a895f32b4257478395ae13f451a8a550bc9188e32f8622856f05b40b882b6878f1e0c1e342c385860f1a3c9c7830f2529461618792879b0a041e6439385020e4a3d2ca690f4929365348bfc948f29a45fd42b5856a29b2159c2b314d90d7e593835e944f2aec5354867912a219c275888e910f221c44549e793ce223a46bc8d7112d170e2e1889093bb1c2c4d4496d902625b23a1c7431115269e530888a8f17291c44b43f98f160fe2123c247111502a605780a8913b1c3c44e49a1814e269a43dc749121d1a5e44a86970f2a225a34bc4c1008a225444888970d2e26842bb46f990f632a213ec6f904f9268630283770fcd260620481048713094c32342d185a20e224bec0890ab5059e3848cb0812b02540b3494d82f205dc13545e5929a17921c4c179071125e604780ba8e131c2465347cd8f9a32a24afc11d14b514fe5858a4e86b714fc1ad49038ed629f247bc4f30bc5235e41e868891331dac3a047bb8e9a23da3d8c731095d1de60d088b5033d0ac61588a6a8ee72f54537472d911a2a74455834a8ccb1ffc33289408c7328b40908a2a8c531e343b944af84fe1cbc1408639079a12bc15d46118cd2192a092c1770e59048e09181248c1f22641bb42038c52184430782028a0314043f3467d90be225a33cc27b13f515862b085e48b77329c65484c908ea11cc2dd42cd8b920b32322c3e1130117b613081008b8f028c13088ce8b8719ac3224471838e171a196c05f0659110623884408ac313fc33c43f98bda170a1ccc2a712090dd6537890312bd08c65de80aa835728a45038a5083530dd42788b0a82b71d2439c41598ede1efa09bcb2506bd033655c8a6a808b130444a80cd049e225c3ca8045112219c44e5888f02962a0c3f388b9147a17741bb888d034211740d581a9105a299c09b88e903e6087c04980a50d0104de10e81f5014a024c34040ab97a629ba022c895112e1e544488671111e0334449888d121a02141ee84c1153624cc25f84ab02961f9c2ee85db147a272c12787ef10061de44cf8569034229940d581a9008a0bfc44483a903b628a45138159134e1c9c11887b0808b225c4e58671111e224c45e804501561d2444983dd0296093c1d783ab0cfa04da055c1a903561d241ee84bf0cfa00dc44983dd0296223c44b824f0d0620b42b08a67026e10941cc833d0a0a15cc0558a2702b2056c2c180d7134e0fe23d8c42507062a821fcc32107f119f60ef845d144e25e433e8727054e1af44ee8310826f20b4533813701171514137808b03e50b9e13082e68ef3093c0a5819a8087011402186b68eef23a410f4633911e076c0aa86328e132a5465446918bf60e3a0fcc1f711ae07e2306c4f315c1160639386de8a130a9c36844ff89e617ba27cc331098f10d41b644bd949a225a23bc5c50fa61372228c72f081f18e4257420785e62e7a0adc4db108a07ec212815b13e50816102820706d50c965e48325179510363bc8a6e881712b4419440191260a6418b831087f7090c002899a86eb2b841ba43d5800a17221d3c03b03350dd657589a315ea294a1b6c37506e20a642c0430396420d6a0b3c0830d4103360668a5d111505660fd84bd0449055e449822f0a8a0ff414c8310819b22440ac83ab074e0ecc44588950982225c3ca84510fce223433888030bba223c181889102b2225444b87950ce2223c26087e7147a11443ff87f51006222c4468a9b02961e640b383a7075e1d3445e80cd03be23a40ed8561105a055c128850909f2000427f840f08150c0e44989a91506117405182610ac220b4018864106d604b454b8548824b049445042f7814619020b1ca9f112d0566445874d1512253c159877714da280c1dd897d14d62b943bf8895098232e454983dd112e33943ca8891139619c456b888f15da17f427889a10f062c9c1af83c7111a2a7425588bd1156173c27985ef0c1a0d6c4a587730f321f9c3f78c7d147a177440187f50ffe052c0ac814b14060eec54485cf115613cc2f788bd09e20f746488c0307520c0c1d882c705fe0bdc5da8b9f17922f043d08b17174e2f5c33c8bbd14d217945e987a50d1629bc3488bfd151a303c3dd80ed078a0fcc4cb8c9f0faa0f546588ca7195211d40518261021a0dcc030843482b303340ef88e903b615842bf882d14ce10940ab850904c2000438489790cba102c15387b1081a0c441fd8053027211dc137816306d9055e44781a1035606a4051821e819b177451e888b112e29f444688bd097e12ac3ca8671111e0f743a6840104a60944284870912f2098432e82a70296299433883dd019a19c444789cb1116225c1ee874d09be13ac466882d11421a2422e84db106e1c24212831102720c9c0ab81590a8a0dcc0fb83ad0126131c551841c819b0c440298583064204e406688a08803052c53288bd097e12ac44b87950ce2223c0d0804d035606a411282310a8a0a6455388970f2a19c4541845d08021582553c3110272) (q (ReplayFast.packedGroup 6 0x16ce57685e48b2b1be4653409d813a17b22b8c63f15ed14ee31885868a6f2e7c55144f391260c2c47f831087930f2446e44ef8d2a211a259c897088a1a0a249c5eb0ed9076604486a083a72abc558888d03b2074a233c0a50b2a040221dc65909ae023c12989c68837225c2fd895c8807094c0a5819a8773217c433888f014604b21b4c5fb0d1d0d760ef85f703f10d6e19b83310e710cfe44b87150aed0cf63a8871511310cbe44b885d13fd0c9e20386a30de10c9619b837b11810c5e139863e862b0dc41f786c88543093c46c428f839201542834283886a1df44aa41a99006126450640e39116024412780e282b70eec3ac8aa5019a173c27981a915ae13f41ad8a55149d003600682d9121a225a045c45d1059003600688970e16056a006c5d705060174006808b112e0a0c540888f112a1e54338408b9116197c04581b11362223c173813b0cc1022e201808a8507225c14788950506222c32f85330eb615f418b8895051e0a0c445865f0a6615f41508314862f208c4a3865f0bae200414d87f1101a13ba18ac8970bae1e5440088d70d121fc441b880d1022232a150c8970c0a197c38785d10cee1624317428f8506222c32f85d70c8d0a0e44a82830f4e19c4447808510fe18fa141c89515de223c09d800d0362021443f826a84ab0cbc42c424b861a04ac18442198cbe191a108c2a70d9e0c220eac26915b1070e22e868283630cf414141838132040a06ec31701b9058e26287ae82bf0a6418a4159829e09ba098c545064e27ca07dc17b0e4e070a06ec299062502ee055862b064a0a841218a34806b057436d400d912e003416c890c801b003444b870b0e921ce2006c035001a03ec045c05d0f4e101444a86610ce20b9c4474083912e17dc21d4035912e00d438589ee806b0a5400687a7112a00d4045828f0106225c38580390836105c1ee888b0e16197c44785d715c2191c33b81df11161d3424589a90e8201942c6854513222452045c88b0cbe2664299874d112e1c2c50886b70ee2202c4028162806b003444a841b082e10141ee8083111e03ec3d38897096e0214061863f0306016c01a869f0262151438580390a6e077c416886b04d2119c259808b058202cc12588bf04aa0374108826f017605641c2815f061d055e2728a44810700343d38671112900e644b85f7108a2af2006c897001a1c2c4f7400d95d20f740068a8100ba0b9c130809f0146040c445865f007204ec51c408192be2ae201cc0c9096e0174098888b04c20a543ad85330d8607544af812101ee09bc56a8660801b175c574889515de00e40ef84b7043223c409d828f05122bc44458ae110b6003402a805b04de151413582d30106089404081b10766124a006c35d112e0864574803902760a24578888b15c20a3c3028603112a2bbc1ee82950f2a15c4006833f02ae246c2d94157912e077c42d888b0cbe0a5425b8ac50612160c1b481570a761694568845c81d70ee407545718f2a0a54135827308ba14ec34a87a28a7712dc18482a70db90d7610c8ae9112e00e409d828915e2222c32f86ef0c061c44293857d0b1215c20abc0a110b62b141848157158e09bc1ae80830175086644a889700720a5410c82950ca6225c01c86030e2209cc3878ae902760f7425b808504d603dc29d862e8ca72b74445421992a6194c5748897007204ec1ee84b7010a0862329cadd1115086632982a701ee227410c46538612017c02d826b000218ba10cc26b030b09cc22e40398bae2ba409d86470cbe222c0428185051200e20c2c89515e6191c329829510020862045c131030a02cc13580350115086644b8abd107a1e5410c857e8277076c09d42198e9229f43b186bf0fe208642564af784d615cc09d4af38e16225a578c085007300e41354aef912e1e543384ae9912e223c44a87950ce107560ea888295cf197c3274861912e17ec43041d383a609ba570c2690ddd254e4a9893508b9267644b870513392b763ad8ac2817302e40f946ef8cbe19220c2c29501ee0a243a486ee830706140c146ef86120c54377888295b702dc069897495b305741604a8180ba09845404ad5827a209a326c6670c9924ae44a86d50d9e247a30fc61f0c4224ac4474ad380b60c3a568c5270af92b3e09985448beb195c2fa8646959b02cc4c04131825204c418a4acb825204c41854a8187d62a02564c64b106619a42564ac78a86160c099836c8f9b1f346534ac580aa0c741874015814600543304183830609aa561c53310021ada01cc05b0071075602e83e513aa1bbc18a41cf839e07541374ac18bee195c3234abf8ff61e1453149358f3a24d255ec687128e1a0a40dc0c104c2028c1f0881a957719643234a5b96160d7a280c3770a01247e36c891f0951167e4888a5a847b08f40ba452f911614bc2cf86c29573048413744bb8976223a312c6670c492ade29786c2956b225c2fd885f147d0e1e4458a05070d2ace00c8017003622a2556cbd70f492aae51a86270f052aa63c184fb0c4e28d2553c6b50fdd0a0e16a82829547224c5d9860914f10bf65e489ed05f609ec17e4a0793f609e44f642fd979227ec17e8a069543224c5da831f0461025604a826a809f093c027499b9336000c12143cd879a0aea54fc6590c9d2a5e04c8108952710844bd4a83854e1a642d64a7198420fca537ca8d07e5) (ReplayFast.packedGroup 6 0x10f450884ed08ba222c3a284d90226288a16fc80302821de215bc88d06020bfc14c872703790aae2fb82770f2a202c2ee8445105a028c1b541cd824a0504232877d0ef2104c20a835082c31df423240078ea209dc00387630b4605843df8a110126111429486c304a6196442a41618ea21d8c2d18a110b0215ba003c33d111a055413b85ad0f2a06ec15582df067a1d4413b888d0cd2168432a841d0d8614a429a8445000e130413b84450caa22340aa87950972287c28682b7054e1ecc0b0888d0466081452a867282c30bdc1ae40078caa001c0aa879511361f9c3f788030282067c0cd841b039607240e281cd071619cc2a8860f04a2218c11982a7044a0d74514826302c222840e5838507061c9a16fc8250f2a0aac19e888d09820a3c38b86a30ea209dc16f85dd10d2162433b42df888a2844321858d143e19dc28682b70fb21adc3d9857505be20c2412c7e70fde17743ff8445095a228c344868f106e08dc26d863508ca1b641ae877d054e1514102805503811c5e129813f0cb2157c0fe8545053210d451446a3911a1304147833d0ea209dc3ca86c30a5211143218a1f0a1a0adc15387b305ee28a41ae822d0869190e2898795103e20b442d84c685ef136c41842ab8ea216b4049841d0f2a22340dd827701260aac09f87510c860b7c17b82470e8612e4222858d1421190e3ca81bb04ee024c15587510d461c5c3ca889b027e06ec12986430cc6202c256880312d215a4344870b118a18d451747178e86231c22284ad10611a8e3a882770f2a06ec3518663095a28fa351c7950e86231c2228ac88b5b1dc440884828b0314a4222441d8b4229b217bc4db111a094c33181fb134a228c11688370c6a1c9c13786a3051e13043f742df827e1d444128a110b22107407e86431006202a155c7510f2a17dc32c82470e86168c2d0844514221dc420585f9118d06ee406886e805b009c1d8802c82271f5c20540fd883a094c44340f9802622543ca8027111a0ec40bb8a3d0fce204c4498889005b02840dd4027802622341d2839b07520ec407c8273005a009c16d82f7112a2234448889310261e64155889709ae1e544a2863512ee22e42c040f9912e2234009857301fa0b544498ad501f2077c1d2839b07520ec43148a8b02261e5444a41139172225408988910002077c16f85db0bba0ddc049844501161a0438b8884822723e405182610202017c05385ad10ce15fc4ed8112951715cc00982d511262b543f3879511290aae1558a8a95ab204c44a42df83be2b5438582df105a16b419f889495ab135c1a842df8f2a2252009c2e105be15cc00948f984c22b5237fc81311f1004e17082df111a1bfc00985709087136c421809112e52bbe4098abe81171114045412986f60d5c09483728dff0ec437f80a103752ba627284df13a5230e21a8a28885b10b446181a0881717e42054add8d2a022c5414ad99126112c298842a90f71e5444a43138e0221ea01fc313007e0c2256ac0a313a12b4644b885f08b12b1e0a584a50bb12af63c389ce86d30da444b40af815e09aa4aec57312b92ae61fe8a968387070c44b4aa391ba151254bc893062222f41894a95957a225a548c4d705161ec24f2ccad19ca27920fac08903ba07d2543c36306ca087a533c3770a5609b252ac1cd037d293e1df83b713a5107e356841f0d4e06d251cc2690ced277e11681c502e9275e54a89df04dd245e0a584d713ae290a1cac22f122d0e3660c838d0729230e02688c293ff0a4c39149ef940e29e24ccc89305b226624e4c0550865271e4488377071e09a42e646918d2222424ccc4b713a9063e1f2805d12c103960c8818f01c9141627a8504932701fc1aa4991811e07da342c41f15221a1248bc08f03e51aee48b86ba931f0ddc434454d84e2153454849038e02240a0acc507037e01540ac49458f2a2512493c677124e0e3a4c5c24f0296013c47181989017202c3f541d583aa25fe47181b892ef023c4afc37f06a924960ef85fb0bee157c4474227844e223a2fac8910bee25fc2fa4861912e1c5443089431249257620d888e92ab0fac0814953811e07e244dc5d711350b9605182e4928b204c491492189b61a6a20cc57d08321b0c04983c906a1246e1f783e10e7524561348261112224841c746018cfe25da250caa9094228d22b2c6010ac90dbe153869906dd23fe14a835291f70fbc3b4837091e3024c048844891d7024c1a8402f809600bc08148dd80aa12c2192c70b05220c9246dc88d04de1c9c05a897491b302243d143218ea610d43d18359011e264a0f4c32113e505360a681e914cd234612788ea917f1d74452c5db0bba111244ec42104da111437846758e1619d244cc08d01d103ee0a780fa90b31114468410f821e2a5a333c8910ca2199c32544318cda10c2423c88d02f612dc1474823849207ea3d8c14b0aa514f66488c87193614f465987b08617224c26082bf061223ec185480b928a1fa2037c07f00de0dc2402c95b0e76222c046898a8f47263c1a946f995be17f457d88a48d93007400b8099086a0dc2039c06d00e60d4a053c8930ed21a643644079814e01e41a946dd84a6077c32346db8932052c393817b0ef11a8e401880103411a860e4802f0dbd194e658873111b518c61bb89b08c57225c38586828bdb1ab436145eb8dda27222f2c10f150d))) (q (ReplayFast.packedGroup 6 0xd621a888f098e219c01a40e5886a039413742278ff2223201ac88f06da28a446682a7053200d41134127853e049c51446bd86ee1f9a015c6550cc6228a014c02b0051173e3cd879f14822f022c3c05d096e0c22281c3bb0b9d095e37586e904ae140c2c346178d7a185a1a2caa50199079e0f38344865f1e1c197478b90ce0cdc3c548719126007c0108870910b2be458743fb8c720fea118c89317661824118402980520c221edc3db06f228a243fc3370f1521de19888c290e30f743ce486f86ee14ea432c6631281215625688a3106a20ca418c7570a5d20be40987ee90571c9c339449589b6276c24a882e904b1fec3f846ef8ca21bba2e2c5c511292066433869a8ff3053c0e286728a47148c44e43138626225a2aac6590aa917162e287b1912a1f243c286d28ed31da427342e585ca09b23aac3770f611a763fc86630eaa20ec34e47df912e181419f47d98e7624ec39c47bb8ff6202a1fcc5db07f11a4e432866f10221a4a3d9c4c1125910e61168438829305244fc47b190261f9a27cc3dd09f1115629984548f3b224c1638ab88f2f219c4ed47898bae2b9a3bbc4a50eed1dee21a87a28ef322fc29d47778fc21df421a804110d91d1e3ce869512a11cd626d8a948aab1554123466580a228ea293c8010cc90ae622289708103222c29382b90d86017c040861c8e4714c43a3873a8c5b177431645678e36159a069c1d102b102de06980b70ce51c5e44681c913911c4e14985fe8e1f0a2c0d84703866218d2380c88f0c6e21c2142c285141d029e44b8795014d1bbe334864e89e709a4373425584aa13ca35fc4c110260c3a288c8910bae1442046c08d12bd1af649886b88beb1c7438f88910ba217d235dc49d038a1b7a329cc9f0f8a194a355c70b10551aa614487b0874f127431f814b074d1a8e50e86bf10061ca233ec8970f0e292a33bc96f112508463cb82108ce722340df88bd038119962eb880a8c8702dc0dc45258e3a1c7c29287e88a1f247c44a40e98a1e000c074463b8ede2842318c3c10715183e227898885cb1c4c172460180a2042a2eac4d513a5160625384b5114106960e281470349154e14585528aeb223c05182268acb28b40408a2a8abf28f4260828e87db225440983ec8a771e5440987e68a570cc44bb421d8eee0872277c16d02d20d963ca881311e50c6e0ef868e8627217405389290d1d0b8e4de8381184105ae448879502d50816134820482d70b8c1988715121e1d4444583130bba0244277875305c609cc48e87230516257404882e302da05a40b580c106362a141b28269040a105a1b2c3e106ca233a286c1df0bee105a277c05f0e2a243c34c876905721aa440986e489d7175429544cf813625e2178c53505e21af2259c5a70b29124e2fb8659103d05460998151084910f640c843c8907222c204889904dd010e27b804288cf153c123443d8ef6120a1efc6bb0d7d0cce1538699145102a6416804f888a225a021c3df06c1008e36f80230a0d00de01b81df082e17dc44b403780860cdc46488970fca0cd4199888d147a013c01b863f04d602a4355895d1129105e127889e809f175c51e8499009d010e2eb888d147a126420a8417086a1f943ef85dd0bb6107446a88c10ea60a54021804e883b136c25944178bae223400b801b0db510560a381c50ef1104e44b87111395100e44b844f0aed0ee626b8990875f191c325888d04d201740be82c0875313c431d888e856b0ad455782b3129e2a244738ab0874b2984447415982b222320f6c66b092505360f6814c81031694040438d8e021eea1c1c5fb12910c9e3188890817702ec449430b82d2263a180c85d0771095e12b853a851f0a3c44642ff8f1213ba17bc65f08050b963c4860085bf204c18540dd81ba224a15bcac11121086610c889085571bbc448428d95762242114cac5112508463818a76840b249c44841fd9062225a0e9c71f0ac9073613484668277101409d41ab87de08420b0c9b1112104fe16d887e824b1c3c49a40f9907e1992074c38d182d039604787a2814f273c44b406f8036005c0e94045912217dc32c8646805b223c2b98226804f0a341bd835680271c7c43b4007802622341d283a90762001c05182610202017c02e88971122009c449889505ca1e5450687990fce1774222808b15ba0c9a013c88d004e001c1d883a504c2028c080805d1126225c1d4802d11f20984051810100ba017c44a82e5014e04b42a2402d84c2028c4dc822902ba22541728a830f2a19f43684007912e224400988950f2a06ec2d682f701f2004c44a87951136009c44683a507360ea41d882d505b600b4135806f05aa0b6c016826b058e03e40098895004e0e941cd83a9000e02441d483af07360e940098027112a03e416382db05aa00b41358007067a22340aa82770f2a226c072873501d204940a08083121625cc12784db082e104c26984cf0abe07f40268831008a1de445484eb053208140d58a4513a503a63ca889b039a2232072c88d0f7e284422285dd10d21f9c02f84c102c206f2037c88b012201bc48181cc80df1e54445809101d222340aa813f06020bfc15b81bd00fe01bc0728867121624242fb89db06a904fe3ca889b111a222c514837b0efa04fc16f82aa827f222c127813f0abe22bc51742f791261dbc4098a0d0fce1e643ff85dd088a) (q (ReplayFast.packedGroup 6 0x225c067818d111e19740aa8031019e14cc32c875100ee09a4214805f111e197406d8897112610cc25384b50382057444a8535031a126431a886d12ce09bc09080e1048e119c0498421069e0a542de889c80631e5419f87990c6a111405482b904de1d04003812107de165c018881b07660ed423380010a010386070846508e20964152412180be162448d812112c901de1bf8355012609a402f808d00da01dc12385891236040a214c17d0519050e26e86d3054e050a1f9ca3d05190dee2f3846883df227c1f940db82f6118a067c2690cb2017c146817d035a1d44067889706f6196406d877d0ab20d5a06dc65903de033c146817d04d2017c219875102fa1264232837d06f2135c0a58351052a1adc2f081a114ca036a1bdc5d70bb611143a083ef0b2e11941bf837b0efa10cc44a84c10f2a22bc3f7888f10061974025896481b709442c040cf8ea209a402f8093087e161406780db0b12042a0f7c28d035a176c2eb817d05260d5c3bb8895112e111454a81ef085115663a882910fee15642bd454390ce150c2c146858ea21fec34248998ea2111427648338126245a19ac7150669122e3d38a3d09161f9a0f4c78703d116be38588328ac3223c57684f10ac1169e2d389af0b5e1652413ca53120e24ea40ecaf50ca713c450b42f585260bd21f9c3f3078a194a3d2c35911820d4c44580930ebe19642bd465589321052308c5db0fd1119e32c846680eb072402a80748c0305ec4cf41e1911e0ff40f08318866b1d4448740f5866a285205cc0f5017113d624c804c890b05ec24e881c88af300c54643c993f626b21ddcaad04761e921cec6550c210e464e98a4f07220d5217bc22f12a50aae529893b047729045de4223929a012a018c0a300610766050833503b1078604d84df0476088a088c1110c0106ce24c82f683231c9c0c8829102721092025c72704de012c36f416183be09a41c7413d8366078430f40d38776289c54e8502810b2264446406592fe0cc44b4889112da224c1ee8487091e121448084f509ee2234042826900ca25a427b84f5090a123c243897f010a09a4198889112da224c1ee8091078204f444780d308c90196032839d07920ef40b088911116197c299826912da224c06984570126135c47f8ac282c3223c33582aa80cb2244445865f12da224c1ee826900ca223419885d702c214440ef885b09ae18d44bb826e8557063c33b40d381a6223209ec269111a224c448848f090a19ac4af80c100ba2b32042c8910bae2634448896d0556222c1e08091111a0cc444985d7010a263c02f805500b61b9c301860514ce0004413826b027a135c4c4498f8556222c1e08091111a0cc428381d108c9263644785fb071d262621a8354855722442eb82aa92ff25a4448896d11260034446496992d2175c448497d91ee285c181894b89e2252a4bcc8ab0199006e1ee801b053221da069c37f06f6034a4b9c7630e8a1d024b7c5f9095a1a6a4b4c79512152596130896492bf1e7c446495189ae2762420c1c9038a13e2195c33111a907a6420870b12f501ae0358890826304c41958544826307a409842658a0613fa035c5d104c901a6034806b0201252e57584fe929314cc3a886b889c722844f984e287170cc41c5863500ee09ba4a3c88f15da13c457a8a5a853b0a745138a9d14b90b0e2ef85ef0efe23cc161408184d2020242ac78710a90166484805892772f64523493597b229323d2cbd90f4924c65eb8a4c8b9f252c2e7492d92962f0a488c9110b9d0d7e586835e86072c3418142b5856a2b8a005c2b500150ace1598ae28bdf0acc57245df8566002a1e9c3d30bdd0eee1dd85de8eb30eec3ac429d853a177a04ac66101291a3624c868c8eab1d54446426784ce22323cdc7150f35239e55e8896865f0cbc44b447788ee225221cc439111d15562aa888a8dff1e1437f46ab8d56225a457c8e7112d195e32b8890857f031c15f431b915e2242120c5af04810c2e3d3831a82db05b418549298e8a1cea493c751088a1ce248fc3e10b8d0b0e09b82c2921720043f44909853a1d62481c88f15da13c444248f3911e2bac313888491cf1e5420d48c789b607f2462c2530c8d1f660bb8155038113f64098a9a81e713f407947b38ea21f6232bc65714e90afe19d897c813b0f9404e41b9857e130444681b911c61eca0eac88d04d205740ea4643852205441a945b384f21c222c3c587112503ce55585b2813b017404e40f181e603c4321840891871054204488386f626322aeca91054209aa1b3c55d06ce32ba351c8830d450d8625a836085cf01741734135826a109a45fc331004d22be2eb82b6913f300c151437595420dd405544cf845e0dfc26742ff8e3a0bfa31bc29f0cc10256169809487a30f444ff4625901a00aa285c8910a0b003444644d58112142a12bc88f04ae1894225427d89aa09441df850484cf0174231426593762242041c8970106251c4e6425f901a1fd43f8424184ca097c12082670eae09f2119c6370466223a44cc97f0581221e5da88930b9e1e8453d89108ca7265c329412b8982204c15f850706122234186812b0e4d0c8e19181e88ff3111422d40ef822200f4077479f9126266416c83e500ba04ac258479b866e0dec51442d791260a7c16b83088eab05ec4ca46e982da05a43aa436d8ea21452178c29505e1) (ReplayFast.packedGroup 6 0x13143d782591432234c22b8aa90242303c61289c507ea32440718795037617dc41781cd0ffe25ec41c8667076d038e5da840d054626f41f88c9f0faa14f437a86e301c62e7c53c853102fe16ec658873104fe0f34207872f195a326c6428c7d07f221642ee87ba84b31e542fb85ad0b86144c33381470bb6177432d844508150936142826a83db223c44a8893115e07363ca853b0dd2176c222410f8e4624da085cba9177a0dd2073c6510c99030e0bf8a78806317dc06180310cb2192a061c0c30bae0ada061c8950f2a043c445810b00be17dc145834111260f740e6817d02ee23143f384c103da001c35f8309053e2534061808701ce0e6c0a7863083db07b444741cd821e0d04449888b051622543ca805f0bee06f4087828b021622542fb888f0f2a217c44583c1066222b44f48883039a22a420a868d111e176c2ee8445115d06f61e08331115a06f412980d9070e053c0e2896a837b0cc41e088ad156606f41c340d9916a096412683dd06620a3c25f84ab054a247451480d905f601d20dec14f038a105423881bc870f006c1374341912a1e54085853910261e6450681bb0ffe044e21e87950bee1114276874502250a2e44a85f7010507361298512821f042c08781ad112a17dc3ca85ad0fd206ec3ff814712dd06b62fb86ee828f1d8c494410f8bb6177422288950f2a17dc08585ad0e6e1ce40dd87630e9e1f5c205410b912a149c0e685f7021600c432c81ad06821112085c895039a017c445810b0a4603c2085c88b112a073438e871f06ee14ec4498a81111e189c50c8a89053a22ac1c3860d15d62bd44698a050e162a7427d853f185a292463e838118062ed45f789090bde182c52d8a6b0bbe1dfc1e38887098a1ebc3de8cb9162e2aa467283f681e3247c4478123066e1e543f384c11016200c42f85f713d2220c524848107c203040878727013e233c0858acd081203c44a6814705161092291c5db0bba1112102c71d0e3e0ddc102448184d20e3a0e6c5f7039a00c432c84b8839b073444a84811115073644a87950a4614ec44981cd11162a0420d888e8a47073444585dd0bb622543ca805f0a4622543ca841a8a47223c54085c711260fbc41785230d621cfa2aac17d071d08ce58182331601062e010801f079105fe0b9817f13d906260c4818b13d914c600b8019079112063ca805f123e106c447447189822a62232c60914a5115e5d380e3173d104e5cf85e30bd224d2201c45713790fce5f7838114610efe4da8678876f14c439b439b8fb60e6c3f343b590262afa0d6c1ad0c9d0b8617087ec8737017c2608084872f111439c42fd912e1e5403b84ef082507be44b85a30b4225ba0e6c8970bee0ab432c864a818b253c2f785fd026e28946018bef1406031428184c905fa07345298ba7181e2ef461280ab03dd0e2e552897885571ad415541cd95da073444740fb81f609ba1a1c60d128d0d062f985db153d0ab601885f7112d0aae35983bd052623ac2bd409d8cc202741354297857e15c211cc5db080508d62eb88010fd5060e055840d0dee060a101ca6b104d08065d38120839b183440e419d82fa191a06dc3310c6a0f842e680b301b609ba0c6c9b50791060e2e48aa882cb05f40bd853a82471c2c2f8411d813204740814121925a0aaa08fcca719521f344d787cf1061038658b86528073225c388803881b70e2c0c140a1884219c2018c0310106225203bc8130f3100c60188337066225c2018c0310ebe036c1e083a1072e01dc05088970cb211c402f87150e82165c0708894814300c406d83c10ebe0efc1d083b707360e5c03b88970cb211c402f81210efa238c0e281c90cb2017c2c4866b0b2e284423386c3111e1c740c6853510ee2ba4136869f06e209dc04d80a1023e1c9a090c0e11129047e14b826a81c309a44b088a702160734393800506020ab4070827081b7036c44b40e1822e155206dc0310ebe14641b683770519033e38f889510be11142108a5e80ef00c43af82690cb2017c06783f308660704260889502ba1e6403b839707820e842388897112a09a402f87950fce06b422287410b2e229c0e6888f10be080c3104077819e017c13483f3112a10cc26080310ebe01dc44b40cf8062033c44b86590ebe0f0423883a1072e017c134817b112a10cc260877502ba2964070849914b20e841e0839700be09a406d889302f610cc260877502ba1d7c32c865d023e0cd41d083c1072e22540ae875f0cb20a9c199887706820d0c47c8121083214e444c85350b7e16f208fc4810da208d411c88a70cd216242cb8a110d5e1b0c410844b0d5a2502070c88f10be080c1da40cf912e017c13480db1126256c36683ef00621d7c226811f12e212640bd8433094e12d4260877502ba19641b684650cba028c07084d102ca17d40ce8535005e0bc406740e192b60fbc226889502ba03844b285c710ce137c09186d1040214a43614471835e2ada234c8091291119644a888f10be1b4421081ad05190ed60e6861e81c309a432e80e0823f1b1439d40e18e76028c30e88fb086a047c15240cf886a1e9203bc7950e721f9c3cc81ad088900c626b87510cb201dc01886350e4d00c644b8429019e14cc29a818d04d2017c21984c1112a00c4070842909321b7a070c8af0f321112018c05f04d210a444a84330982070432c875100ee))))) (q (q (q (ReplayFast.packedGroup 6 0x40bd8655112a0444000801302f6195424c888f112e2ad43ca803704be136c44188c30bee039c26d838f071219b455988a90bf210d404c88050c3a1d8415e41118026225444788970bee000406083c1156a00dc14688af040a136c192811081f3223c44b8123112903b65d3823081530cc41ee8847044e131a022c4e506c1004e44a88970cae222c44b85f70cb212e4156816d0026223c05188970bee222c3a881130a9e0a340a088970bee03b444580130226153c210842f111e196425c82ad0842222c4498751140217dc14686590972011440980f9083a0ddc222889d015207b43a386eb0d4a278c0ff8418828314641bb41139116004c44786590ea21d0c21f8247140214d40008499112e17dc32c84b904d20a340bd858f0146246c332828306e2219c02284451191004e44580130a9e222c44b85f7051a1774089412195220a5a089c8970bee222c22d80450889004e00088970932222c32c85130bee12e4156826902f603b444987510e8610fc1238a01123614d408981210282233430c866500260a0c0c1845a8283000444b85f702f6196425c82ad0cda12643a881130a26224c48d8a0110be09a40a08013088e1c7c3098665152a0a0c41f883906e6095c50d4141912e17dc22d80450889048644b817f088e050409041838666033a0bfc89708b6033c37081418efa1b7a089c813112503b600084b7111619640bd88970bee12e41348717112e17dc32c84b904d20a3402287950bba1114457868f111e219c11384f90571038e60180ed01b2303a06dcc0307021eba06cc931047624d206aca2d0b6228aa062caeb111e103405581831552061c1df408d81460f8432040018002225a022c5f30bb60a32018ca9d0a0500565d9889314d61192001c09b06fe261a000c5f7011a1964000817d0c8d000600080450119000600080e3011a124c06c833100620f742fb85db0bba089c26388950f2a02a2000c03101c6000406d887a8003035450187590bae0ac42f788ab153a2a24281860d0c16038c01880d9112a1e542ef877f011a124c0e4805503820554648828f0abe17742ed8003066219641c08001176a17dc65c8c03088a02a43a88a9b18fa1fbc20e8ce5010622bc5f782ab06862e7c1e38887098a1ebc00a8b170189005600a82e681b302342fb80d90519036e14784c10fcd036604685db0bba0ae206ac08d0cb200c407185f7033a036c44a879501aa17dc0468659033a175c06d88950bba176c06c40db8bee023407180311502036c4fe81ad0cde22543ca80f90fce051c406896e81b702342ed85dd124d03563f384c1051e03543ed822681ab0f0419884f9070e219c2bf88ac811b22543ca888b006203543f384c101c6036c09f83c1066217dc54088c50002001c279808d0a4e22b40a0817702260e1c0a781b882832acc11383868227222c1e083dd007a00fc14f83fe81b700c4071888b150222542d680d5035a1e542fb87e9028e1ffc3fa896e81ab222c06a88950bba176c2eb817d01b31e541e083310062038c54085f7088a16b405481bb108225cc0418a9509b617e438181bd115a194445e881f02b103562ee85db0062038c4458a810bee11140a387370e721dc43a788950f2a06ec3eb840a818f0ff403a826e811b1e543f3880d0bee21142d7870b035a29f43f487630ffe12b201cc29910e10006071808d0002124c01886590bee067444a879500720734416408d912a1e542a588950a7617dc0718031112a1e5400087791116031c1e0833102fa023407182691116225400087790782031c19880310bee05f412d81a9115a10545598386811b089c01c8797011a0e1c06c8ab28073089c3bc84f900aa028c06a4001912a1e5401880e30bee2a0401c805d07d60984051888b0cb2195c323817d044e044c06a84df09ca1e5c06d8305000221da089c0e300622a0444586590bee191c2ee85db057103564768841060a10ca063c2fd112900e62fb8a811116196432385db0bba00e2018c893112a25142fb8113085203540898659112622544098795006217dc50680c7087a203c3ff81ef08ce21bc34a84070d4e17b2090c2851125031e07185f7112a1e5444988130f3213bc01881130cb2035450680a305720f841988261000202a444981ed0d9204b4137827b083d00060d481c9005e2744332819f018e03240a0846704d6000443740d591262254506880309de204c3cc81130f2a038c01885f7082a05fc12c83c1101e1ffc14584db10720cac55980d511f210f43eb85f908960482145c5f70f2a224c1988803082a206444c881a850b0dbc18a4113912a224c0b285f701c6225444988130f2a1e6427780a9112622542fb803101c61e54409888b04b20cc42778799101e28343ff81a9082a044c40d42599126204c3ca853b0dd2073441785db0152028c0f686a70e7107b6215840707de0e620bfc89505fa224a090c767085504464458111090503c60be87e681c7195c07140db81b610ca071c88f01c617dc44a8795051a176c2ee84450835036e52780da81c7223c44a87950bee06ec07185ad0b86144c33385db0bba196c222840b0e8a1d8c3a040e3911e225444581ed01c60174457852301e1038e544894f140a034c2f788f3162e04dc1618c2d111e2254091838117de1e5444588ab15d632e46018a9d0376140c30689a30b9e) (q (ReplayFast.packedGroup 6 0x2e7c501875915ae067c1598a19112a222c024805f153a0e2c37c879315be32e455a84db097a2fbc2fd885f0f2a27ac45788ab029601746488bb518fa04144b080cb015e300c173838115d62bd458b8511026e2a240308911144a140c15181890e12131418a897d17521a2c5fc86f30dc61ebc4408a7103fe0f140f640af8f2a052c44987b30e321c6c1bb87e7098206e4059871704de2b2c1258643084e0b5416d8089015d032e446804911222254445805f115e200c40585dd0bb6111202fcab509b6126444985fb029601741f580cb04d2245432588630bba176c15b805f05721e7c39340cb912601744b08499112612dc02e84630cee1c9c2448acb084d017e4ab805f021103165da8b9f174e2ef454e88931406222c062865d01e5030e0a8829106b101f63a8868d0a320db41bb406d98fa1edc3de8c91112a08c413d80c30b75019e2bc807d0205017e038806d03e50126501889111162a745da8893162e1d6456b82b30bf6144415886f9026e22344558adf1512140c4be8a6b01b2067c5cf8a510b9e0c141f588950f2a052c42f805d192231f426b8751097a22bc4f5833f0e3e1c74193837704a6198c48a838f0d1a1ca43368361008e05ec0bb8cb90d7a13040ea8049111614d438488e500be00bc2b780a30279012611d8c2d0762198414f89d4808f094c394802511160adc0268727008e0124321863500ce0e84065436192ae02644aa435d853e25321a5c2b712c50d163a8851906da21f21a1c8950d7e142454b41eb8a8a07ac321417588ea05d20adca191406222c29f80d502b50d0614983bd158e0ad431f419f8566067a19dc8e509922694129852e856f094c32f81a0845f135c129865f056d000e117808f00060d7417d40ed863a03b2074cbef18fa095c65487d308ea03a43db87bd04f731f43b986f3138a26fc51b8203990a045e3e588b70405036650c8ad7173e2e9c5de841301b21e0c19980ab145a28ac13d811713d9062650c818882cf14c40b34333973e2e9c5de80f286570a54049872506a50b8609187dc830b0e9c31f81850a2d0b362d982e081e703cc2f14189854606220c6c253123103ce055818d01e5062656b8a03111629e4189818904f61e04166432393de1b8a13ecc0317ee038c13e431f87ae07ba18dc83710a10c4e56b8a79031614c41e4824306250c565298827031614c41218a168433224422e821881db01040764313936a0d2a183c9050532152210ec77112e600aa037cad70b761324037821c860b2ab41dd831f11f90a8e56b8a030a0613fc151888a85fb296c4a5835e8217042c5fb42fb90ce15fa146cc7d112a32442dd828c85eb15442b3427d981609f2116c8950a8213720bac22d02e9035606a83fa85c3329c4728411058708bc1dc42a38942060415141cd996207320f6ca3703d90af63c3841a843b13fc1d48a3483b3321c0ec41ed83da087215dc5c907a5002e642838100150ade0fa83a6856b0cec26a42ad8c72090a155c7cb0a790a8e56b8a3507f603ca150c795088a1a3a146cc9b039b07344f2425984b2224211dcc03070208ea145c291125d0a161f085e48217042c0734281912e1c543ca831284771ebc11d427d94e20f141024203832e080a13bca3719621cc43db89bf0f7a32140f68c9b095d002e1b3800a84c71f943f186d084771ef411d425b912e17dc19f4259912a000444b85f7067d095e1c082318f6e1dcc1e28230843b065c10e420384060f32126c8ab06890166455805884772204118c7c3138a065c51b821d879a32c410142058f8628dc0cb8cb10726080e398811483ff30841f341ef8dfa32ba0f6c3f10f8907661f88ca0839b265c3e241bd9822309a0d6cc0f0f71067e2ef877e832f339439e419199ca1d2a08acce50b95002e08a82b5129e2a942818a2715be182c09b8a2514a6303c61289c5132e327c57a8a17174e2ef40558bf7181630844de8c85193632cc21b840f00161dfc3c98911098a1ebc3de87cb04fe0aec1408d0e81030fbc040411f823e222a0c3c197032102864338494811b028444b401389ca004a008c01101190116131804483071f64446417f864604c200dc021003500e601c889282830874447412383ba0762089c39d1121033624d827c802b080c00a405980b20332076c4a505e9039e5cf80ec817b19ac4354087829e06e2028c05103810026336800881070b5416d809c80bf12cc2d485a68087129c15240378e1626a2009c2630085000644b831b112e02f444a80130002020c091814101ce001c0008013112e17dc05e8895010604443b787c1022622b421e817b0caa1f5c01b88130f2a1fc4462842f04be1ffc55988a915b218c446a805f0a72021c20e82e10c7e09dc1264113915a05ec32a84b702261d7414788d504de133426882990f360f6c1f4830713a6141a0a0c0010026225c07380bd112a020c4498113024717dc3eb85ad006e051c3ca8647085e097c32d88a2822705ec32a83c1066222b4423838682231d4c1e0844c810717dc04140bd817a195c44b40bd912a225c05e80e700262a0444982ff0cfa1c7c1da40bd8002004c073817b054204ec0488a910aba03d405e855a81f32e7c4498bb30c12167a073c0f9111e225c2fb80e70cd61b9c0008037002503e644b888f02462252073c8970cae223c44a80e7066e22ba073c0f90026) (ReplayFast.packedGroup 6 0x12ea037cbef173e280c3ac8ad7033e0acc4468891112a011c54e824d0df21e4c56f8795197222ac0a5888b0006027c5da8c2d068a1d44544851906da140c1bb804911ee221c26280e9111e2bb416180e109fe2c5c00a808300dd011e446888b0006224404f889511261d44023800d121a12f4084888e808f22340bd84991126222c3a884b70296135c02383dd05b2033419880f109ae052c445853301aa175c31189f70126223c5218ae10e2e07aa078c1010e42223c009801b05861c9c36f853513ee04c446e81ea808f222c44688930ea2135c0bd84b70296117c4ad851906da0d6c1bb80d901d2223c09d82c3023205ec24c888b008e1924323859701e1046609182e105ba016c34f84b1030e141a029c89300aa014c25841099126223425b801305b20f740bd84990296222c26b80cd00360b0c39386df0a6a27dc0988aa28203135c0bd84990296224c4d2856b09ea1ca40d0826f030e0a6454b40f182da1172074c5fb0b850366445851912b612442c6858b0c5e1e22037cc7d19220e04601888117de2fdc6058a71146e1ebc1e2889504ee284c4728709055605cc29886f500de29fa06ac4551115027e04f88968193232c2b7818d0af903162ee837708ba0bd205dc5fb0cd60e3c2ee8238813f222c19e800281072ed418188b1017501fe26b808f06fe0cc41a940038006225a031c75915ae0acc37c8885055a016202fc4ff02b5002e56b8a19053a2b7c5758af5111e280c3ac82b30df2222c52d835f01aa0f4a002cad714320a7456f8af51406002c50b8303000a090c31c83d280932b5c47b82fc80170a7456f8a0311162bd450b830304660aea001c88d1126017444a888b0092223c13080030016224402f82c707ca020c17389650192018c449888f05ce0f9402e896500720cc41308087013e005c03f85751452055431b409f911e098442d889300ba0b1c3ca83fd0d7e20a2031c09f0ae60a240d8829f024e0c4416f80b700c5027e252814b11260f9402e888f12ca098404f8039058e22543ca885b018a005c110811900ce150c2ba84e509a605740f08342818b00e4449879d06ba012a05bc79501e2089a036c26f00da256204ec1df0aed021e0ef85108107017c024888f00060ef444a889307ca0b1c0058891111a0404076814b09ae0a4c2528425158e225442e82611126017438a830b00ce042403680870915017e024888b001622543ca8003111a223c130889300ba0a4c26b805f05960b141f580bf0ae6052c03387b30146259442d84a512e20d14174833702521354111405f89ae000c024800b11222234447889511161e54130889300ba25c448687510a320cdc38f86bd098206e4114814f00bd01b644983fd04de04bc54b400b80060124447888d1126017444584b70276002c1f282d105ae0272005c89307d6224444984b70592223c130805d0962092c18e80cb0ea217742ed839680072234024888f1126017444a800302f205ec0be81770f2a1f9c260800b07ca0274041829f0611002e4498a030eb22b5c15980491206067c5cf8793111a000c58b813712222ed4512888f09e22bb450c8891112a05ec54e838b15be2bd450b830504c205f43ca87e70372053c65c88ab185a149c4868a890a06036419985610626002a001c88d112201244478895016e01b408080c50e16224c1f2889504c2017415f80e909ae0f943ca814b12c20b0c1d681df067e000a074c109111205540c182c10e4e0a4434b40c591260f94130805d09ae025c003810880db2ed45cf804914061d6456b82b31206223450c88931122225444780b7153a0e2c56f8947144a067c3c9891115da2bd465c87951156052c130805d111630b44ad890d0a4e0fbc5f7807d15120e044b284c50a062c5c030856101c20c54062806c80172fe46488895176a224c63e8a0311162fbc12b8ca7195203a43e887d31806100c50385c90015025e4b08097011e0eb41d089930205042626b82611126017432e88950f2a052c09587ef100604241488425025e04e454b410991260174025826f0e4e040c02981c106220574153845282031e5444d40b7911a224c130805d111612dc24c813b016e0f9416c879f061a040444984b704c201742eb88470195040602980fb12c20b5c33040b78932224c44684b70296098402e888b12b602dc3a883ef0a3225c41b6896506ee018406580f385321e6a065c14b0a8a03ec21d82c303be191a036cbf700d902de2248093122e065423140af80221f72024c8951116223444880490f2a129444985fb029601741f580b702f605f44718511136602bc0cc40b7911a22544488049111612f42fd879510be27ac55a84db016d02be05787e6816f1294449814b00ba02dc134881510c61c342b482eb00bd02de44984a502960a4c212805d016e1444386805f01ca0ba431a40af89820bbc176830c80bf224c1f5840101c9012644a8891111a017c0bd84bd17de280c3ac8ad7033e2e7c58b8a51056628644498a9d07161be409b8911098a2ed45128adf111605f448a87950fce06e465c80490bf622ac02e8c9118fa0fac28881011512086c2818aeb11ee25f41518189062a2e9c3458bf90de606f40578891112a17ec19f40af9806036c1c08a6f0dc60f1451b81ff0405017e4468891112a17ec42f805f122a17742ed82a080bf224c446889107d6))) (q (ReplayFast.packedGroup 6 0x5ec1148053111e2bb448184f1045e04dc1e38887098a1ebc3de85ad153a093456f8af5142e005444089c5146e0194022889080cb2a242818561081a284c6428c9b116e073414682cd02e6077c089811e80a705ec3d384d71122225c42f89130e420da43bb83a7066e2362023c8970e2a1dac39b404591161d4406c402b912e00ac0018895111a222c022890d00ca052c029889100fa027c0ef81db03ba044c3ca82fb11262104023409f9126222c0018045121a225401580650296014c446889100fa2ed45cf8ad714062a240698adf0eb20acc37c84bd128e28940cf8793110e2bb457a84f111561e543ad8c9118fa1c2c3df831b013e2254022800311162434015806500a622440a5807d0eb6042204fc1bb153a087428185570a5e13fc264853f060a036c5da8ad701a62b7c57a84f111562a7428184ff0a7e2e9c5de8cb91806052c44982c30cf202ac07183c50f86065c1e681150e6232c451b8a6f14f22c5c51a407d91161e543ad885d0e0a08443498577013a0c6c46b88c7018a1174294825f0191014e44a8045111e12f4448404580562e7c0018c91112a2ed4449888d14061d6456b819f0566222c5f784d7029622ac448805300ca2a240698adf0df21e4c0228cb9153a140c02488f7110e131403e8b1701c2027c2b0840d01960e7c1d5897681972fbc5fb8ba7144a31f419e8c0301b6038c1c08c0b078a29c451b87cb022e065c64283cd03fe0454371873102ce29e204fc5fb0cd61c8405d80f10aaa0e540eb801b0412082c41540838456208a03ec8951122000c44785fb0cd6217c1c785dd0bb60a82022c053112a00ac032847f090e223424784f7019a222c001889111260cc403e888f008a04ec247848d08fe12dc1d982e11386064c011407d8296135c21382910e42144c0d0842d011e0e44122843a80df0cc426b89770e0609ba029c88b0006224444688ab17de00ac5cf8c91112a2ed44498c7d14061d6456b819f056630b447a8751180614641c0879501b2117c03e8a8906da0d6c069837715be1be43c98b1701d204dc5768887144a2bd426283150f5e22043de89c5146e01bc074888f0296135c44984b7090e12342478045084e014c12981eb0dba0a4451c82250772032c0d3815880df32e454e850309fe020c5098c85022d011609d84d70296154c0bd8499112612dc0fa81a103360e542b882dd030e2b4a015c897111a225401580451116000c449890d03be044c288879500de076c0ee82fb0afe2174420804680df224425e888e808f1e542bf870b0c5625cc41e84ad037612dc24c817b00461f72022c02b013e07740ed8bef14061d6456b819f173e2c5c52882b31116000c448888d1126077c02385111512034c37c8137110e13145da8a2515be0e044558c91112a31f419e8c03153a1ebc28188f712fa0c5444083c501aa2bb42b084ff081a2fdc6058a71146e011465c806f022e329c6548c850fa611d419181fe81e302ec06a404580360cc41ee84d7096e12640bd80cd008a1f7401188410e4e137c047839081ab077c3358215042e083c3b680d4813f000c4488895111e19ac34885dd0bb6223c3ca8445083501be56b897d01062e9c13e40479116000c448802b03be1d4428c895b06da0ddc2cd838e807f2004292402b912e224c44a809f112200ac25e888f121a0f740a5888d09ae00fc0378895008e1e5444688930006027c448802b097a223c0a582c31116135c63e8ad714061d6454e824d15be0acc37c8947173e067c3c98887176a28945768af509e22c5c50b830501b62e9c455889b1512140c27f808301c60f142b0875b1972300c64882530aae0cec33c8a7914de0812037ca4303ea0d244a681270e1d00fe4468893112a027c4488047005612f4447814b0586222c486801b0e4e1e5444d83dd007e094c15b8a4303ae15b40d184a3093e0d341a4828f14ae12fc4f9403f911a224c44a8003013e2244023802b097a223c0a582c31116243400d872718fa2b5c5018759153a093456f82b30df2251c5cf819f0f26221c5da8a2515da2bd42788b17142e0c1406d8ba711561e5444d8a890a0613fc04180e3078a15843ad8c031922155c33c8a7914de1c2c53e80f10dbe14d42c886c280572e7c501875915ae067c159888d112222540238a9d049a1be43c98adf197222ac0a5809f180632445da8c7d17de135c1c085271512140c02488f7110e13143d7802b111e2bb427882c301c213fc58b8015010628d44408bf7078a302c5388a370232027c1c08c03176a2fbc56b888d14061d644488895008e2a741268adf05661be4455889300de0f742938a890a06012447b802b111e038400a8881173e2c5c57684ff01062fdc6058a71033e1e4c44384c502960b0c0038c7d0f5e0f1400d84d70f2a000c648825304a2048c0be87e70c921304134885b02ae09bc02a803f061a0a7c0bf81011299048e129888b0ea222340a582c300361c9c26b8cb918fa03c436f8535036a0cec102411982920f2453c86e303fe321408b4101811207e2078c14b058632e4401868d0fde157c384820480572244023889300de027c446814b000617ec33587210eda290c0eb80930a261a44015820d0412082c06ac8410ce500ae2ed85dd112a217c001866b0bf61e5444587010ea216b40e9844510ea06ec1bb8973005619ec31e82710ac6) (q (ReplayFast.packedGroup 6 0x29c451b87cb111617ec4d587ef0ffe203c65c8041112a1d4438f874112f6278c11b892a808314dc37181ff190a22dc64d873104fe1d44218871f0e820f343b084510b2a32b201cc5010d2a1b643a8871d152608dc4f14009800a000c44a8813111a222c2fd89ab02961e543f787ff00ee059445c880f09de1a641f680090c1e08dc3ab844b1146212c3b2884d109e1b94230847909860cb40c085eb035e09041a380fd02e2079a002c88d004a0014015c13b00220482002c895000a224425e888e800b2a444468025000a04ec0088296800b31f45f780030c1200ac5d98b9f14061d6456b819f111a2bac01187930f42131401c8a89001603e40208c03035a0e0444083c5112a223c42f88ab143232444458b17000a039c5fb8c0b14e228dc3e588130f2a2a7415185370dc607fc64288b7193606440e683cd194e32a408a85b508ee11cc21b85c913360c7a020c003066a222a01cc003112225b444a402b911a0094015813b057e02ba015c88d004a22543ca84b702f6000c26b8891111e217c2fd83690056121c40b8adb0e3a1c7c1cf89c700dd00ae44882d90f2a217c1b483e5096e0174548817b0352052c26b85d312da1014330871d0e3e0ddc48a89b3031e041439487e10342012c0c3815e8053280c2818ad701a62b7c57a805e804b000c44580250ede256a012c89711161d4444889710a321c7c015802506ee1b74446888b000619d43b4889502ca06a40a587510a3225c438f81df130a06843be8729009a30b4601838117de2c5c501875915ae0acc54480d30df204dc07c8881138a31f40cf8b9f14a2244426287af0f7a2b7c4558337153a140c4be80e71426321401440258056077c0a588951122000c44589710e3e1d4428c836509ae154c0d4888d02ca139c1f783370ed2017436786d70daa12dc1a581c9038a00e425b81df11220b9c2b984c7004a084c0d983ae8073223c06785dd10d100ae4488895000606a444681650296222c33a8769070225c438f87510a32139c1f78c03066e2fbc501875915ae067c5cf8b1714a230b46488c7d056600c454480d30df204dc488881306ee131448a87af0f7a00e444888950352059438f836507de1b3c36384b7005500e607c8881138a28dc01c889106ee22540d4816502960d9426b832713660adc49f89a5009a1f84393808913ae0a442708427062e0e5a01cc88f15da0b0c00280e71426321464d81cd0e121a8403089648063135c448888b0ea22054478865f0ba201ac32182190c92223c42d80a3010100ae02e814b09ae1d4444a80670056217c0678529144202cc16085cd0d720a540ae89d70f521b2a015c05d111e216c4b280f3009500a663e8c91146e135c3a888b719360a340e686ed0e120bc403c8073011e29a2011ca1914061d6456b82b311161be4442806300b208cc1ea4015852a0f7a001c893111a222c44a80030056225c00a82c70f2a2244036802300aa0c740208075008a1afc2d280290e56224c163888b00820c7403a85a5112e015435f879504a62a9c2be402389ae008a014c88b0cbe0dec2be402380460054446802b006200e444a8893112e1e54448806d0ce2223c2a283dd1116052c0fd81f303ba076c043859d0e5600ec2b98349024d008e26b82531126223444b8895002a1e54448806d0ce2223c018802303be0bec0ce881f044e13e2011c02304a60054446802b0072225444b8795112201b4338888f0a8a000c0a581f70126222c44b875b048e27dc2948aa70d6a204440686110e220c6c465883d0535008e124825104a60054446802b007222544498897058e1e54448806d0ce2223c2a283dd094a12dc0bd850b00261aa403d81df0dba15cc17d8863103e1f8c02d803b138600a401180fb0962075415381cb070a0c6422084a880f700ac449888d112a225c00a8795112201b4338888f0006142c01c8545094a052c0fb8093096e223c009817b0492094412983dd1116091c4d385a50d761b7c06381cb013601ec4dc84df01d501b600a888d005600e444983dd0006225c44582c7094a052c14984d7158e0ef4212807f0bfe24f407682b500de1c9c1be89a106f211b4023806503f6021c2d58199129a03fc1778a9680cb223c12881e304ba28ca023c89112261c842fd866b0eda16aa018c03111160e3400140458a161212018c88d112600ac00a88950006222c018888f058e0ef407684d7112e21743ca84a50296011c44688930056005444a800300620b1c1de80ed094a135c0a58293084a09440224047872a019426b814b072a224c16383bd01da12941498425004211ac061806d066e0f641f183a3013a0aa402340658a8a15b4137872703be021c0a787e1033227ac3b685c104d22a1a023c08309c5011644784d7052600e4303893d0bfe11bc0a7846d03c60de41b1825d13cd00c644880bb112d005644b890d162e22340158c2d1156000c6488895176a31f4501875915ae067c1598bef158e1e9c0238c030702011465c8053111e2bb448184f1026e0f1c44384c50f5e1ef400a802b112e2b1c3d38045068a222a00aca8901a62b7c57a8a17002a22044e28a37022e3214509840d00621582029c891112e217c1b488a501d10116445888d11262254001802b11222b1c0a580470702300c5f78b17112e30b44558c91176a31f4501875915ae067c15982c9096e) (ReplayFast.packedGroup 6 0x24540ea806680b7222c448888d000a077c0bd84b700ba0fac3a880030a66197c02d8815130a21ac36183af04ea1c7c2c780ad05ba047433b84690d8e1d02033c88d00ba0fac3a8889510be00ac38f80570e3a2bbc153858680c722ac132405998060fca029c00503be0cfc44a4035912e01643474031912e1e3434740059122001400380011119001e12d8894800b00140018035111622440028003112e1e343fd804d00a600c43a884450e820e5c5248629111a0cc4003802b1129001e02e84c10f1a223c2af8007074a06ac3c8808a806b224c5478894806322543ef82e480570af444b4005912e2244445888d00c600144458751112e22440318519112a1e1c01a841b0e3e01cc44a8063006a01b4037888d00ba222c448889707d612dc3c3885f0bf61d4428c841b0e3e27ac0338001124205ec1bb89b3122a099c04280b30efa00c4015407395de224a002c00500021c544b8406f9116224444b87870ea2146420d871f15dd01b64458897112222540318787006a17ec42f842308361c7c41a87510a3216b41c181470c4a2afa01ac89111161d4444a8063112e1464037888d02f6223c130889111161d4403180670002028c21c8897096e211c1f5805d04ce0c1c26f84e5006a01b444588971122018c3a888950f0e019c4468001111e0984051884707d60c1c02e83eb096e09843a8895b0e721664079816d01f6028417b406d92ca01b417b811b0ba901b607d806d0ced01be449851515dd00d63a884e714021b5401a406d81e61852033c8970e2a1ce2031c895111a222c448889700c6224c19a800100061e1c17f806708361c7c577406780c62234448888b112e224c19a8001111e2254001878705fe1d44500806700ca2bba033c0cd111e028c446826102f6004c1d28645137217341bc84a713e501960b781690115018e44a888d1122225c03185f7067e0002031c2d9111a12dc44a888b1122225c3a880030f0e018c42f841b02f61c7438f83dd00ba01942c382a706ee245434881d500ad019644b878708361c7c38e8aee80c7000c16c888d096e22544458897111e05ec14783eb00ba098428380650e2a0cd447380630ced01960e581c7111e0cc400983a509be033400d88a10e4e046c267406389b60bda030c78d13e1017e41d880710c901260a7804880b7202433f85b880b3250c3434057912a1fec3d886d304c61b443e386ff0d7e19dc13c854c802b054c1bc8329002a0d5a02ac7f9112d014e3c7861080a30004446403b8b8a22543fd87e304c6143c0ae87c7007625d2026c5dd0fd1012e37982e2809305144ef404783f20d545678350808b13a4342404180ba09841f2878511c22a6c3dd8097010a28f40958155111100ee49c854c807322543e488b28063222c299865f10e60cac2bd402b82f6224c0a5849900ce146c39482990a6a095430b401f8a0a224a00bc017003d000e0018896803f223c00f885311be29ca014c2d10129004e25a8012804b02243bd4023886a0d4c19089f48007222c4468003000a008c4ee84a50296132c26b8293084a22540b2889112da12940a5870d0526135c389893d0c0e1df41bc837d0eee11b402380648047001444680031122008c0128895111600a43ad84a50296049403b84ef141a05943ca836508ba1c4435a87ff0fea15442c9851f01fa029415b84bd063615fc447886710ae09841f085210282069c4b24029894a052c44584d7077a17643d388950a9628340b2870d0d6a01bc49e81c501260adc21f402580462234002889105a20d0444a8795005619c44474023800a222c00188910cea0a4c26b836d0ea2280428c84e707de223444a8365092e052c0b28ac7084a1e9c011888b0062077c4c240238e1a008c14984d7011213541a982f30505008e31f818504e600ec13686bb03e2039423983010285002e30185db0c8d002638f863a800b001444a80031116225c00488910c5a01dc44c40098012223c0128897000a1264446817b0296224444580030c5a028c1f0813b04c22a4409087510cc2015c08688990b4a180c2ed80fd0a2e20ca004c005112e22543ca8052800b225c012889500062234445800510261e54004889109de22e403b814b00520494388836508ba1cd413a8593014a008c44a84ef00ee204c0b287951172002a011c3e105f6008c3388894804718cc00882d304d60dac07f802280532e7c501875915ae067c159800500062254409888d004a1e540048891046a0ac437c879315be22ac5448a9d0a06012448888f700ee059445c84ef04c213c465c8a19192231f44458bef098a00a40028003112a224403b84ef088a22ba014caed09fe14fc5d382010016300c06d83e10702220458b83c50ac21a2c5fb8c0b14e228dc08b8c8503fe1b8c29b872d00ba006c05b8564804703dc213400b89ae052c13088950f2a217417c83ed089e057404e82c30016275c0e480508017052c0e281748013225400287950006204c445888f10be00243ad889109de1fbc2fd880f00ee1c443ff85af106e26ac4f14009800a000c44a88131122223c3ca87ef0ffe203c2fd84ef10be222c4d5803918fa2fbc5cf8a030eb22b5c0cf888d15d6008c3c98005000622544098891046a2a240058911098a22ac4478795153a00a400480db174e286458b82a30d1624b407183c519220e045fb8c031816)))) (q (q (ReplayFast.packedGroup 6 0x10d40a280b9003a003c0f9858111b500a6127817b0296126414587f7034100462fd8010801b17ec009870b001a2324028400d87c20024060870b004a1e9c2fd80130d0e136c01a8499000e052c213829502f6093c4cf881700520a1413787270db622540d280b90a5a003404980d71126041c3a487bf014a00e4362868109d60232015c699112e0cbc38a816b0c06181442440099116001444a80010012000c44b878710ba1c54446889110c20cbc0fe888f03be136c17b802b066a12dc16783e50f3e260c02e8261063a03ea015c8970002222c19a8892805312640a58135102d009e38a8896802f225c344868303be219c0098016804b225c00983688047225c42188e68043225c38f86050d1d006600c888c803b02d405881f28033001c00c801d098222543ca8015049e1f9c3f78923100605f42b4401d8bf6001c00c80150122093c0a2801d038a01744ba808502fa09a41c7401d800e02d426b81f2803317ec00e809109ae006200ec89500020cbc0014019896e008400e8019049e05140bd88db03e5004e42f8894801f008400e81cf0479002e1e0834e8007000c004c00105022252003c259111900060008003112e001444888950012217c2fd887f002a001c449888d096e0b2411483eb01ba07a43c3892101ca0174445849d02f607140a282b712c500260038005112622341f580150592161c14f888f096e08a406e85451122017413080fb0026007444b888b0012003c21d875104e6002c1cb4013911e028c13082d10ae600b40aa8028801f005409d84d7000a00942b8400980b6222a003c897112a222c448800900061e1c003885f0bf610c401589ab0d361c7c38e8835001e22543c3888b10260114531400f802a00144458891112e001c0048003112a00ac38f871d00d612742fd888d02f612143c3885f0d3620ec26d81e913d610c41de80cd0e6600bc2b581c50d76094c12485350d8615ec116809302ba27844ba837906fa1602003c8950012000c44887fd1116004c00383370c35001e007888f002a0014446848504c2001c0ef885b086a009c447888b002a00144468485001e004c130800703be216c01b889102f612741e783cb11de2ba436f853509ae052c15b8022804f0a4c1ab4007911e028c4468261001e00540bd8005093a002400180070ad6053c024885b049209440a081e303ca13943c587a300862b6a003c013185a223450187591116002456b82b31206067c58b8137078e223c2788aed1512034c43c8a170b9e300c0078bef0702058c0038a350076119444089c507ea009c3a88a00804f30b41308bef002a05ec0028485093a225444b800900061e1c01b879701ca062c01383cf07962ba436f8267040e2ecc0298a7900b2012c0184037886a028c00288fb0e76135c1904013911e2234130800f002a001424283bd05a222fc00981df10b615d421a826f02aa06dc04a4013800a2234168800f002a03341de8331111e004c0bd8485093a225444b800900061e1c020856b038a092401b4041877a0cc401784350f2e1912018c1d90062324201bc253111e053c00a8005103e06fc42d84a703b607941528286801f0054002888d090a223c44588970012000c44a86750e161aac01b854703be003c1d2863305a500de44b80371115009607a802480032244000888c806301043e5804d00620f32022c69d0fe6043a018c115008a32b40f789c118f9005602b88970006005444a8785112222bc55a871f0e3a0ddc3d587e8802b225c01880570006222c00a88908063225c4468057111e0f841308003112a0014018805711222254001878514161ba403b84450f561eb437881c28063224c54d87bb05be06e451e829f02aa00c202dc0bf112d015e02b82811129015e44880011119014e5d9810a80a303a4448404d99660642022ccb3086d01066438c9a80772ea449640398d460012019c31b112d004605e88908017002c448400f801e0042018c2bf006500be45f80e4802b1e3452487fb0ea201342ed8396800f223454e8062800b22344488005000e0002004c0511121001644b80151126000c00284fd112900164488015111a224c0298003000a222c3fd878d001200bc44a885f15de00e4022402f8ea21c743c8867f00621d02004c78d0ea2246c0bd8a01111e23a404380a304c2225417f8aef00120db403280cd0026191410f812d0d9207440a7826f005e173423d86de80631b041ef4015800600140ef87071116000c00288910076014c448888b0006001400a8030807729243fd878d009a176c22282b9112a00ec16d82d512b900ee3c681bb0c521d443fd804d1492176c2228741047e1b540ef84d7057228f4260805f111a01741f581ab061e0c24424829f04ea257450485350d721bec42a81131356010444740318ea2146444681df02f612dc02e83eb0f1a256c28a897106ee0cdc1c78825122a07542cd86d50eaa02b4018806905b900c644684b700ba0fac0d5851d00ae219c364401580b6222c448800500a6000c06682d9066222340ef817b096e01741f587510ff61e3444a80150f1a1fec16c833103be05ec3a888130dfe0bfc03085db0bba1c7c3a086c7055e1ae414a8535141225742db8ad1006211f4447886710821b7a00ac4b10b0e092c00a82a70076223425b805d04c202a457485068077223c42f803b071e) (q (ReplayFast.packedGroup 4 0x584025805d07d61024081809904de00f444a88bb0d1a262c300803e8043004c00280070122093c01088af1129008648b888e8027004c015802103be001c20b402b80a6222a010c88d00422254499801d0785008644a833f0001004e00f802700020cdc1e8400f80560004007888f0296001c4a8400f911a110c009803700560004003824f0296225445d88af097a00ec02484d713d600840188041001e262c46187e111a20ddc04888a911aa18c421a816103e601c440280d1022226da01bc037112900ae02b80450055015e19f889480572254015800280a71d4439c405180261162026c24f0029007600e8896801b003444b40198032225a009c013112d00fe01f88968097014444b404982ca225a022c50d112d010e348889680830c9444b403b8352225a01cc629112d00de4b68896806b278444b40318e3a225a017c71f112d00b641e88968053215c44b401f8e16225a00ec01d12da007a00ec7950bae242a008c2690cd60f94060805d130100360488019001a223a007c03d131500260048890801b093c0a2892509b22762004c88d0012225a005c14b03e50026005888f000e00241278091122d002e004800d0662002c004800d07820cc400880288017030414284d7000e093c04883c1018203bc066817b00160d54099837d06f2) (ReplayFast.packedGroup 3 0x7c25e874d0afe18ac019888f0e8200a40168009111a2a043b181bb0226228a006c3c10516288c447888d00aa006400885dd071d0006002800f112600040138007067e029c0ef80130002218444788bb000a003c44980090ff60032009c00900260f0400a401389b62184447899d004e002400a809100462234023813f067100363f4855f0fdd0006002800f0012224c4468001000e02441e083311176004c2ed85dd009e0034012888f0036005c2af8038802f10d41378035002d004e00487ba800b001c00980050122093c48b888d00260014010888f000e135c0078893003200c401783770122093c0a58a430082))) (q (ReplayFast.packedGroup 2 0x5bc0b4817100a2135c511888e8017001c0008003117600140078045049e135c00685db0026007425e857f111e00243468799111a1ed44c585bd01be0534474800a8027176c003889307820a2c511888f111a00640088042801b001c000800f000a000c02284d711260034000800f000a000c02288931176) (q (ReplayFast.packedGroup 1 0x224c293888d000e01340a580030002222c003814b097a25444474003808a135c1e089510a561c0c447801900221db44544001800e000400188bb0016) (ReplayFast.packedGroup 0 0x224444a8005001200044458005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800240000004000040000000004006000a000000420200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800240000004000040000000004006000a000000420200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800240000004000040000000004006000a000000420200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 58, 85, 87, 101, 102, 114, 154, 174, 202, 205, 219, 235, 250] 0x40008000800240000004000040000000004006000a000000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1358ba)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x3303605c0a013425044) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x146685508)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b235469895)) (.fork (leaf 0x13623445883) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x12fe5827a)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x1e23bc758cf))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d432855) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x165ec4298)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ca19422825) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfc5f13e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x139842)) (leaf 0x1822844f89d)) (.fork (leaf 0x1a21842884d) (leaf 0x1de3b4758cb))) (.fork (.fork (leaf 0x102131) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1cc29833) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1488e0)) (leaf 0x16a2cc51833)) (.fork (leaf 0x1021842f851) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13b66f280)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21e434865) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d639c728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x1328b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 28 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 42 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 36 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 39 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11862926c)) (leaf 0x13e25c4781f)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x19a324628c3)) (.fork (leaf 0x10616f) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x14ce92522)) (leaf 0x1622bc48831)) (.fork (leaf 0xc217c2b84f) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2744680d) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x13666527e)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xee1642b817) (leaf 0x2023c4768e9))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1dc33857) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1706d929e)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce19c31827) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x110197) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x13b8c6)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb615c29813) (leaf 0x1e23b4758e5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1a232462889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x15e6b5568)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xd619c31823) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16625449883) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14167b4f4)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f861) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x15787e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21b43584d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 29 6 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 38 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 49 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 41 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x11562326a)) (leaf 0x1be2844f88f)) (.fork (leaf 0xde1442780f) (leaf 0x1ce38c53867))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x19631461883)) (.fork (leaf 0xde1ac2782f) (leaf 0x1de39c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x14968b514)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x133e6027c)) (leaf 0x1622a453889)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21dc2b837) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14e8ec)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xff5f73ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x13a8c4)) (leaf 0x14227448821)) (.fork (leaf 0x1a615c2a853) (leaf 0x1d632c5586b))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10d1c7)) (.fork (leaf 0xf61cc31853) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x15a6ad292)) (leaf 0x1e62ec59893)) (.fork (leaf 0xce19431823) (leaf 0x19222424809))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23646a899)) (.fork (leaf 0x14224446889) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13de744e6)) (leaf 0x1622b44682d)) (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e234467891)) (.fork (leaf 0x1021f42e83d) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1558fa)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 28 7 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(prev h 43 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 37 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 48 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 40 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x11c63126e)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0xa213c26811) (leaf 0x1e23a473869))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021c434831) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x150e9a28c)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be35c63857)) (.fork (leaf 0x19e27c4888f) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1386694d0)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e434839) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x176ee65ca)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c32849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1101df)) (.fork (leaf 0x1722644a889) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12be50278)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1da3ac668ad))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d439835) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1626bd296)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xda19431825) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13a2644a893) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x144681286)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2b9)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b43282d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 30 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 45 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 38 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 35 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 42 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11462126a)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0xde14427847) (leaf 0x1de3a4738c7))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x148689510)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742a81d) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba35462895)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e8cc)) (leaf 0x1ce2bc538a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1942a835) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x168eca29a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x390360680ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16e2644b893) (leaf 0xfe5f525e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x12263d272)) (leaf 0x1c22844e899)) (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac718cb))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x157ea8290)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1c23646a899)) (.fork (leaf 0x12223c46889) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x141852)) (leaf 0x1622b45288d)) (.fork (leaf 0xb215c2a819) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1548f8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d61b435863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x109e0c264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 28 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 43 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 52 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 32 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11a62d26e)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728a9))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021c43786d) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1468dc)) (leaf 0x1622b448831)) (.fork (leaf 0xbe16c2b81f) (leaf 0x85))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ae34c63857)) (.fork (leaf 0x11518d) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1376674cc)) (leaf 0x1762b4558a3)) (.fork (leaf 0xee17c2b817) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43b875) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1736df2a0)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ce19c23827) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x129e4c276)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728cd))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d234464889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x160eba296)) (leaf 0x17a2d44a835)) (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b634c6589b)) (.fork (leaf 0x16626c49883) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14267d4f8)) (leaf 0x1622bc5582f)) (.fork (leaf 0x1b61742d81b) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b635469853)) (.fork (leaf 0x14622c41803) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x18ff1862e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1b43584d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17a2744d81d) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 30 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 34 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 50 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 41 6 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x116e2626c)) (leaf 0x1be2844f81f)) (.fork (leaf 0xde13c2380f) (leaf 0x3d8740e71c431853066))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a631c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14be9028a)) (leaf 0x1622bc54831)) (.fork (leaf 0x10915d) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1b235c698c7)) (.fork (leaf 0x15a2744888d) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x134e6227c)) (leaf 0x1722c454889)) (.fork (leaf 0xb215c29817) (leaf 0x1de39c5786f))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3346284d)) (.fork (leaf 0xee1cc33857) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14f86e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce1a433827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x125e44274)) (leaf 0x16629451883)) (.fork (leaf 0xe615429843) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x19231c62889)) (.fork (leaf 0x1e61ec39833) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x15d6b3294)) (leaf 0x17a2d459835)) (.fork (leaf 0xe619431843) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101d9)) (.fork (leaf 0x1a228448889) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x142854)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1b21e42c857) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x15687c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d61ac3182b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 29 3 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 44 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 37 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x11e635270)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0xc214426849) (leaf 0x1d239c64869))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1181c5)) (.fork (leaf 0xf61d439863) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x15369f28e)) (leaf 0x1762d459893)) (.fork (leaf 0xfe17c2781f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e2bc4788b) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a66d280)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1528f4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe21a432829) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12de54278)) (leaf 0x1171a5)) (.fork (leaf 0x1aa1742c855) (leaf 0x10f1ed))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d6334658c3)) (.fork (leaf 0xea1cc32855) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x164ec2298)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1ca19431825) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2744a893) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x145683504)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e635c69893)) (.fork (leaf 0x15226444809) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x63e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1da394628a5)) (.fork (leaf 0x17a2744681d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 31 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 46 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 39 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(bitC h 53 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 51 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 42 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(finish h)⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x113e2026a)) (leaf 0x3705009d1342504601c)) (.fork (leaf 0xde1442784b) (leaf 0x1d239c718a7))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x1de3ac578ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1448d8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xba16c2681d) (leaf 0x112a23))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19623445883) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x130e5a27a)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xea15422815) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1d432855) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744a815) (leaf 0xfcdf23e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12163b272)) (leaf 0x14227c4e821)) (.fork (leaf 0x1a21c42884d) (leaf 0x1da3ac658ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61dc39863) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x156ea6290)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1021842e851) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1b235c6a859)) (.fork (leaf 0x11318f) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13be70280)) (leaf 0x17a2b45582d)) (.fork (leaf 0xb215c2a849) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d21a432829) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10960b264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 28 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 36 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x13783e)) (leaf 0x17e27c4b81f)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23a4738e5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1aa334628c3)) (.fork (leaf 0x10a16f) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x14d693524)) (leaf 0x1822c4568a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x2023fc7c881))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1b235c4b857)) (.fork (leaf 0x10f18d) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x136e664ca)) (leaf 0x15e2b45588b)) (.fork (leaf 0xbe15c29817) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1508f0)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x128e4a276)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe615c29813) (leaf 0x1e23b4758ad))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d232462889)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15eeb656a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xe619c31823) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x141e7c4f6)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1b61742d84b) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x20220438861) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x18bf102ae)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda1ac3284d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1da39471865)) (.fork (leaf 0x1422744d895) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 38 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 49 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(prev h 41 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13683c)) (leaf 0x1be2fc5089f)) (.fork (leaf 0x19e17c2784b) (leaf 0x3d8770e71c431853066))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c631461883)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x149e8c516)) (leaf 0x1822c4578a9)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744688b) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13466127c)) (leaf 0x1622a452889)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1dc39857) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x16c6d129c)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x125643274)) (leaf 0x1c22844e821)) (.fork (leaf 0xe616c2a853) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1111c7)) (.fork (leaf 0xf61cc29833) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x15b6af292)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xd619431843) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224446889) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13ee76282)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1b21642b849) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x102139) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1857032aa)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 43 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 37 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 48 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1388c0)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x1a214427849) (leaf 0x1f23a4738a9))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1111c5)) (.fork (leaf 0xf61dc3a873) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1478de)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x6a054))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1be35c4b857)) (.fork (leaf 0x15e27c4788b) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1408d0)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1776e75cc)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d21a433865) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1181df)) (.fork (leaf 0x1722844c889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12ce52278)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xea1742c855) (leaf 0x3d83f0780ed1c83305606c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1d439855) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x14c868)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xca18c22825) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2644a893) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x144e82502)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b635c69853)) (.fork (leaf 0x15224444809) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2bd)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17a2744a81d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(prev h 42 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x114e2226a)) (leaf 0x14227c4b88f)) (.fork (leaf 0xde17c2884f) (leaf 0x1d239c638a7))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x148e8a512)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1962ac45883) (leaf 0xe35bf37c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13365f27c)) (leaf 0x1ce2dc578a7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21dc39857) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1696cb594)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e27c4c897) (leaf 0xfedf63ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12363f272)) (leaf 0x1822844e891)) (.fork (leaf 0xe615c2a853) (leaf 0x1de3ac5586b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1e61dc39863) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1498e2)) (leaf 0x1e62dc59893)) (.fork (leaf 0xe619c32863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16224447889) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x13d673282)) (leaf 0x17a2c45682d)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1a233c64851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d61b43584b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10a60d264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 28 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 43 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 37 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 52 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 40 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11b62f26e)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xc21442784d) (leaf 0x1e23a4738c9))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c437851) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x14fe9828c)) (leaf 0x1161b1)) (.fork (leaf 0xbe16c2781f) (leaf 0x87))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19e2444788b) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x137e684ce)) (leaf 0x1762b45588b)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e43a859) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1518f2)) (leaf 0x1722d44c839)) (.fork (leaf 0xe21a433865) (leaf 0xba15426845))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13c848)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3b4758cd))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x161ebc296)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd219431825) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x142e7e4fa)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e635469893)) (.fork (leaf 0x14624c41803) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2b5)) (leaf 0x1822fc5789f)) (.fork (leaf 0xda1ac2682d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 30 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 45 5 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 41 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11762744c)) (leaf 0x1be27c4d897)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c634c61883)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x14c691520)) (leaf 0x1822c457831)) (.fork (leaf 0xc217c2d84f) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x13f84e)) (leaf 0x1d22e454889)) (.fork (leaf 0xee1642b847) (leaf 0x114a27))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3344684d)) (.fork (leaf 0xee1cc2b837) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x16f6d729e)) (leaf 0x1822e45b839)) (.fork (leaf 0x1ce1dc33863) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x126e46274)) (leaf 0x16629c51883)) (.fork (leaf 0xb615c29843) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b232463889)) (.fork (leaf 0x1e61cc31833) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15deb4566)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xe61ac33863) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba36c698cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x140e7a284)) (leaf 0x1da2b45282d)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1887092ac)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 29 4 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 5 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 41 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11f637270)) (leaf 0x14227c4e899)) (.fork (leaf 0x1a214426849) (leaf 0x3d03e0780e91c832054068))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1546a128e)) (leaf 0x1762d459833)) (.fork (leaf 0x10aa13) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13ae6e280)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x17aeee2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21a432849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d893) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x13d8ca)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb215422815) (leaf 0x1181ed))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1656c3298)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ca1d432845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16a2744c895) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x145e84506)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e636c69893)) (.fork (leaf 0x1922a444809) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1da1b42682d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da39452865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 39 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(bitC h 53 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 51 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(prev h 42 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x11361f26a)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c718c7))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21bc3384f) (leaf 0x1da3ac568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x144858)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xfa1742d84d) (leaf 0x3ec3f87c0f71e43585b076))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea35469895)) (.fork (leaf 0x15623445883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13065927a)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0x1aa1742a815) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21d432835) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x165ec4586)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xda19416825))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfcdf225c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1398c2)) (leaf 0x1c22844f89d)) (.fork (leaf 0xe214426811) (leaf 0x1da3ac718cb))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61d439853) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1566a5290)) (leaf 0x1e62d459893)) (.fork (leaf 0x1021842e859) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1b235c6a899)) (.fork (leaf 0x11218f) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13b66f4dc)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xc21642b855) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x17def42a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21a432849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x108e0a264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 28 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 36 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 39 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x118e2a26c)) (leaf 0x1be2fc4f897)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e23a4738e5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1aa324628c3)) (.fork (leaf 0x108a0f) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14d69328a)) (leaf 0x1e22c457831)) (.fork (leaf 0xc217c2b81f) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3646b857)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x136e6627e)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x19e32c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x150870)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be36c6789f)) (.fork (leaf 0x114197) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x128649276)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xe615c29843) (leaf 0x1e23b4758cd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b232462889)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15eeb6294)) (leaf 0x1722d452835)) (.fork (leaf 0xe619c31843) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c698cb)) (.fork (leaf 0x13625c49883) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x141e7c284)) (leaf 0x1da2b44682d)) (.fork (leaf 0xf61742d853) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f841) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1578fe)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 29 7 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(inc h 34 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x115623444)) (leaf 0x14227c4781f)) (.fork (leaf 0x19e13c25847) (leaf 0x1ee39c53867))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a631461883)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x149e8c288)) (leaf 0x1622bc56831)) (.fork (leaf 0xfa1742681d) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x133e604be)) (leaf 0x1d22a453889)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39867) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x16bed029c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x124e42274)) (leaf 0x1822844e821)) (.fork (leaf 0xb615429843) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1101c7)) (.fork (leaf 0x1e61ec39863) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x15aeae292)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xe61ac32863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23646a859)) (.fork (leaf 0x16224446889) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e675282)) (leaf 0x1da2c45682d)) (.fork (leaf 0xf21642b849) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x184f022aa)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 28 7 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 43 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 37 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 48 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x138840)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0x1a21442784d) (leaf 0x1f23a4738c9))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x10f1c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x14785e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x6704e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x140850)) (leaf 0x1762bc558a3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc69873))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e42c839) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1776e72a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd219c32829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x116a2b)) (.fork (leaf 0x1b22644a889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12c651278)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x1aa15429815) (leaf 0x1da3ac5686d))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1d439865) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1626bd578)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ca1b432863) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16a2644a893) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x144e82286)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b635c69893)) (.fork (leaf 0x13224444809) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2bb)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b42682d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 35 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 42 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x114621440)) (leaf 0x14227c4d897)) (.fork (leaf 0xa213c2380f) (leaf 0x1ee3a4738a7))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x148e8a288)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21742681d) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15626c45883) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x132e5e27c)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ea1d432835) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1696cb29a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2644b893) (leaf 0xfedf625e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x122e3e272)) (leaf 0x1422744c821)) (.fork (leaf 0xae15429843) (leaf 0x1de3ac6586b))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1cc31833) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x149862)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xd619c32863) (leaf 0x12222408809))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1c23646a859)) (.fork (leaf 0x14224447889) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1418d2)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x109e0c416)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 28 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 43 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 37 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 52 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 32 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11ae2e26e)) (leaf 0x1be27c4781f)) (.fork (leaf 0xa213c26849) (leaf 0x1d239c72869))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021c437869) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x14f69728c)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee35c69857)) (.fork (leaf 0x11718d) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x137e6827e)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43b869) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x173ee02a0)) (leaf 0x1722d454839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20230440841))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644b889) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12a64d276)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe616c29813) (leaf 0x1da3ac728ad))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d236464889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1616bb296)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xd219431845) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x142e7e284)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6354698c3)) (.fork (leaf 0x18622c41803) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2b3)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ba2844e895) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 45 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 38 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 34 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 41 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11762726c)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x19e13c2380f) (leaf 0x3b8740e71c431853066))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c632c61883)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1be36c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x14c69128a)) (leaf 0x1822c457891)) (.fork (leaf 0xc217c2d857) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2744888d) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x134e624c2)) (leaf 0x1d22c454889)) (.fork (leaf 0xee17c2c857) (leaf 0x1de33c5786f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3746684d)) (.fork (leaf 0xee1cc33837) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x14f8ee)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x126645274)) (leaf 0x1c629451883)) (.fork (leaf 0xe615429813) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc31853) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x15deb4294)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe619431823) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1a22c448889) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1428d4)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b21642b819) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1568fc)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 29 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(up h 39 [35, 7, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 37 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 49 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x11ee36270)) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0xe214426849) (leaf 0x1d239c54869))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61d439853) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x153ea028e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13a66d4d8)) (leaf 0x1762bc5582b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d21c434865) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023846f8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13d84a)) (leaf 0x15e2a4538a3)) (.fork (leaf 0xea1642a845) (leaf 0x1161ed))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d636c668cb)) (.fork (leaf 0xea1cc32835) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x164ec2582)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xda1a432825) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x145e84286)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e636c698c3)) (.fork (leaf 0x19226444809) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 31 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 39 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(bitC h 53 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 51 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 42 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x113e2043e)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0x19e1442784b) (leaf 0x1d239c71867))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x118a2f)) (.fork (leaf 0xfe1bc35867) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x148689288)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742a84d) (leaf 0x1161f7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x15623c45883) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13165b27a)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d42a835) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1686c929a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2644b893) (leaf 0x12f82e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x121e3c272)) (leaf 0x1822844e899)) (.fork (leaf 0x1a214426811) (leaf 0x1da3ac6586b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19e31c61847)) (.fork (leaf 0xf61dc39853) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1576a7290)) (leaf 0x1762dc59893)) (.fork (leaf 0x1021842c821) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11518f) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13be704de)) (leaf 0x1da2b45582d)) (.fork (leaf 0xf21642b855) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x154878)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10960b414)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 28 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 39 [40, 37, 103] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 43 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 39 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1378be)) (leaf 0x1be27c4b81f)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1d239c728c9))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca354628c3)) (.fork (leaf 0x10c16f) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x14685c)) (leaf 0x1822c456891)) (.fork (leaf 0xfe17c2d857) (leaf 0x5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be35c69857)) (.fork (leaf 0x11218d) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13766727e)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xae14c23817) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de33c6588f)) (.fork (leaf 0x106a0b) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x172ede2a0)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x12964b276)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1fa3b4758e5))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b234464889)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14b866)) (leaf 0x17a2d452835)) (.fork (leaf 0xe61ac31843) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a625c49883) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14267d284)) (leaf 0x1de2c4578ab)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1b635469893)) (.fork (leaf 0x12622c41803) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x18c7112ae)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 34 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 41 6 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1368bc)) (leaf 0x17e2844f81f)) (.fork (leaf 0xde13c2580f) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x19631c61883)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x14585a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x10215d) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1346614c0)) (leaf 0x1d22a452889)) (.fork (leaf 0xbe1642b853) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1dc39837) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x16ced229c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1a433847) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x125643484)) (leaf 0x14e29451883)) (.fork (leaf 0xb615429813) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1151c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x14a8e4)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xd619431823) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x16228448889) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13f677282)) (leaf 0x17a2b45282d)) (.fork (leaf 0xf21642b819) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1151d1)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x185703604)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61ec35863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11de34270)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x1a214427811) (leaf 0x1f23a473869))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1151c5)) (.fork (leaf 0xee1d439863) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x152e9e28e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x139e6c280)) (leaf 0x1762bc5588b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x152874)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe21a432849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x12d653278)) (leaf 0x3483905a0ac15029442024)) (.fork (leaf 0xba1642a815) (leaf 0x10e1ed))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1d439835) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x14c8e8)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1ca19431845) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2744a893) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x145683286)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b616c2581b) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19224444809) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2bf)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1942682d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 31 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 46 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 39 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 35 6 (by decide))⟩,(low h 82 [84, 86, 90, 66, 114, 18] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(bitC h 53 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 42 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(start h 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x114e22442)) (leaf 0x1be2844f897)) (.fork (leaf 0xbe1442780f) (leaf 0x1ee39c71867))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x14968b288)) (leaf 0x1622bc56891)) (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13365f4bc)) (leaf 0x1ce2bc53827)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21dc39837) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x14e86c)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xff5f725e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x13a844)) (leaf 0x1c22844e891)) (.fork (leaf 0xae15429813) (leaf 0x1d638c6586b))) (.fork (.fork (leaf 0x760d419813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1e61dc39853) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x159eac292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xce19431843) (leaf 0x15222414809))) (.fork (.fork (leaf 0x10613f) (leaf 0x1b235464859)) (.fork (leaf 0x1a224447889) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13de74282)) (leaf 0x1da2c45688d)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c234467891)) (.fork (leaf 0x102a03) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x15587a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d61bc35863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10a60d418)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 28 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 43 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 37 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 40 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x11be3026e)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xe21442784d) (leaf 0x1e23a4738a9))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021c437831) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x15069928c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x4f01e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13866927e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xee15c23817) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021e434859) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a839)) (.fork (leaf 0xf21a433865) (leaf 0xda19426845))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1422644a889) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13c8c8)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xba15429815) (leaf 0x1fa3b4758ad))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x19e334658c3)) (.fork (leaf 0xf21d439865) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x161ebc576)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1ca1a432863) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1438d6)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2b7)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21b43284d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e81d) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 30 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 45 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 38 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x117e2826c)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10116f) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x14ce9228a)) (leaf 0x1e22c457891)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be3646b857)) (.fork (leaf 0x15a2744680d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x13f8ce)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1ae1642b847) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x16fed829e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ce19c31847) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x13b846)) (leaf 0x1662ac51883)) (.fork (leaf 0xe616c2b853) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15e6b5294)) (leaf 0x17a2e45a835)) (.fork (leaf 0xd619c31843) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ba36c6585b)) (.fork (leaf 0x12e25449883) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x14167b284)) (leaf 0x17a2b44682d)) (.fork (leaf 0xf21642a849) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f879) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21b435865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1ce38c51863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 29 5 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x11fe38270)) (leaf 0x14227c4e891)) (.fork (leaf 0xc214426811) (leaf 0x10e1e9))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61d439863) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x148860)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1021842f85d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13ae6e4da)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f23d4798e5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x153876)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21a432829) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x12f65727a)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xea1642a815) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d63346588b)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1656c3584)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ca1d432825) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x146685286)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e636c69853)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ca31452865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 51 1 0 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 39 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 36 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 51 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 42 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7405882a0888b36944b6444199c2333c334443d882a19b220fc69d0cc1106e56d8adf05391066330841588ca118c14d44079a620aac6c582a687eb34d4586823f16210fce22d845905350fc6296853b07df2b645ba43ed885610c414f43eba3d247e21b0c36120990fa61b0904a87cf0d8482443e586c2411a176c2ed1ec90f8e1768f6287c30bb47b043df85da3d7a1eec2ed1eb90c6e18d8f5687b70c6c7aa43d986363d4a1ebc31b1ea10f5618d8f4e868f0d1c79c43d3868e3cda1e8c3471e690f3e1a38f3287970d1c79843c980163ca21e3c35f1da50f0e1af8ed087830d7c76743b186be3b321d7c1a11d610d661ac8ea0875b0d6474f435b86b63a4a1b1c35b1d210c967418363064a39d21d5c3631ce10ea66968a4e874f34a451843a59a521c8a0cacd2b03290e8e70d8b74874334bc059839f8a6204ca1cec7db13810e66230829a871f220c4824387858e1dec573876e86d704dc6974369a0be41841b3ca4d073a34ca1b0d0410002410a1aecd2f026600b409c435797c22f8c14e403987f200e420043559d523aac04ec785013a34d205bc0b71a610d1e79682cf1e5d0c6e7a5888f1e990c4e79d8d851e79071e7b381c71ed10bb67ac82d31eb50b8e78c8f171afa3bb2091cf0102323c0a005c00b1e263c0478181a300160d2c1af8f1302463b0c7698ee500160d7c0d08f1302463c5477c8efb1dda3b8476883671d81068e76b8d791db1048e7818f011d7235b475d400b86d2048c1af8ed506963b1c1ae8eb706b23a9c0d182ed06260c6c1a382e3001647dc8fa8e368017002c72242e385c6394a1a3c3551cb90c6e1a38e6a86270c6c73d42ed85da3a2a0d1c3571d31048e1af834b03420d641ad8ee91dd63b5c76c8ed31d863b1475c8ebb1d663a847498123064a0c4c7398e751cde398c0d18e6082473a0c73e8e7f02460d821b4c35f0696068477e8eff1dda0d947728ed31d8a0d9e7588ea91aca3aaa1b2ceed1dae35d476c436386c6397c15d8e6086c70c4c7314361903634ba1afcec905a23b2a1a5c1a106ba3ad20d0c35f06c20d2c19283131d0a3a1c73f8e731cea39bc73181a11cc10d861ad8e9486bf0d64751435d86ba0d6c1ab8e9686bb0d64752435b9d1a000c74743599d360b1c74e435785da0d2c74442ed86360bb473c431b868e0c6c734434786aa0d1c72d435586aa0d5c8fa91f31c690d5e0058e4286ab0b8c728434b85da0c9473b42ed86360bb4733431b868e0c6c72c4347868e0d2c8f991f11c650d2e0058e40868f0b8c727432585da0c4c73242ed86360bb472b431b86360c948f891ef1c610c960058e3e86370b8c726431385da3954189831b23da47ac716431b801638ea189c2e31c910bb6176831323de47b47174313801638f2176ce4b05c734ac723400b9a4e38e2004c0091bb6002a170c0091bb2002a16fc0091bae002a16ec0091baa002a16ac0091b92002a003c0091b56002a002c0051aa2001a169c0051a9e001a168c0051a9a001a001c0051a96001a000c0011a92000a167c0011a8e000a163c0011a8a000a15dc0011a86000a156cd2d1a5234f214fcd2b1a4e34ea14ecd291a5a34e214dcd271a5634da14ccd2100150a5e68f800a852b346c00542919a32002a13dcd0f001509e6685800a84ef342400542719942002a136cbbb001509a65dc800a84c729ac003425794d2001a120ca65000d08fe5318006843f297c003421d94ba001a10cca5b000d085e52c8006842b28440014213941e000a108ca0b00150836504800a8413226c00342059122001a100c85d000507fe3db800683f71ecc00341e58f5e001a0f1c7ad000d077e3d4800683b71e9c00341d58eda000a0e9c769000507363b28002837b1d8400141b98ebe000a0d8c757000d06be3aa8006835b1d4c00341ab8ea2001a0d4c74d000d069e3a58006834b1d2400341a38e02000a0d0c6ff0005067e00386fd0009067600386fb0009066600386f90009062600386f70009061600386f5000905b600386f3000905ae00186f10001059e00186ed0001059600186e90001058e00186e70001058636c800882bf1b5c004415d8daa00220adc6b300110536358800882971abc00441458c5e0022098c62d001104b6315800882571514004411f8a86002208dc53f0011045e1d88004821f0ebc0024109875a0012080c3ab000903f61d4800481cb0e9400240df8746001206ac3690001032e1af800881930d6400440c786ae0022062c1b10009030e0d78004818306b400240bf8356001205ec1a9000902ee0d380048173069400240b583460012050c1a10009027e0cf80048107059c000408182c6000203fc161000101f60ae800080f7032c0024077818e001203ac0c5000901ce061800480e30304002406f817e0012036c0bd000901ae05d800480d302e4002406781060002032c07f0001018e03e800080c301ec000405780ee0012026c0750009012e0398004807301c4002403580de0012019c06d000900c60358004805f01a4002402d80ce0012015c065000900a60198000804f00b4000402580560002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd6c7798edb07621c241aa83ad06c61ca41d58e6d1aae39ba0d1ceed1de2068c1ad40d79dae035c76c478984861e1619d831081d32e1c3e783a281c703a4071829a8ee3272c3c188028edb3e644898f9a8ed7155c14d4139827234ba3b4c90b071d1d9e22b8205121e0ab23b2cc890ec7316c70c47298e523a021e0c3c11e151c3e38791bc8ec31c3c8dd475f87823c321aac3551d591c263848ebc8eb731fc62d47599a6202cc1a4870a8eaf0a0c6c382868eab4664645919a8ea705ec06282848ea342cc21990b48e9f440c5a29104842b0854350474d924208ec156874b800a0a7a3a4d027067e40923a3cffb1fbe3f5a3a2d0b3158e42d23a1cb4b1a81184e3098c971a651d062008d5507f91cfe07586cb06211ce60c78d308e6f33246618d408e6b333c6688d3507021612399c47f16e91cc61c086890b091cb65a08b3d1a8110de1be85b10b11108e1c086790b090f260e28317061906ee30881bb0bb90f0e45588b105390cfe19f8d30875f0c741834365863a0c1c1afc26704ca0a6a1a5c1c5060d0d1e64484a88637108c69943139182230c14e42ed917a22d414e41a195ce2b8c14e4123898e130c69f4115a16610dc85a400b86261cb4176831b06b23d241a383c3075e002c0d0834b06be3ca478b8f2b1dae0d9408a8ed91e321f9475541159d623b140918ed91dae3c6478b8eb91d7604544058d2e82473b4c7608ed11dce3be40918f0e875f0ebc77083c905c63bd21e1c3c905c60f0c77c8f1100163caa396c1c71ee50c4e7c28f830e5a0c4c7ba472d86b23d141ed83e307a7071c7b8435987a61cb41e08f1106b20f0c77d472d9e4e0f047858f011e063c9478c8d7f1e2d0f061ac8ef71dea0d941adc3251db90d6619283af1dc50c961e0872d0e620d641ad872906491cc61aa8eae8e5b1c2475f47298e5234bc73f873d1cf91ca673e805f1cfd001e819800720691c8e836800520dd1c5e83d8a908e2b1c5469791350a6e44ca38ad1330a6644d2388d18f0bf24642387d1b90cfa46da386d1d905c2476a1e3d1e10012478a1e1c3af1dce0f1c384834b1d850ebe1e1870d06aa0eba386c7091d811c2e1508d308e133ae405b8eba8e0f3c5c78c885110960ab2382d0ad2182430c85990b5214e36f484e4703812202122afcb310abd1c06168829e879b0e441e6836c81e7008c07946ff9106240a1dec001077a0ddc1b645bba2ea16ec8bb46fd95da1de43b746fb9766295a37cc88f016e0a8237bc7bd0f7e0a7237ac4a905391bce69a86f11c422c4a378cb0b1a69081647e820512011bbe2fe80388ddb34c415482a101560a7c15e82b91a7d1bae69886810dd302ac14f46e7a20644142658b531a691b9611d81ec873311741cc42ab855634c206fc4b501be12ea371cbcb179a0a72355cd2f10661aac370c83f05591b7e20080390b1a161408780bf053d0cde69f8337055e0a9a36ec5051712201236ccd6705091b5e1588177050d1b56229829f0086044a368c18f05411b3612380848d8b2a0c544829c8d7b16c42d9829e8d6b036406d829a8d6715a42b3829a8d6334cc21184271aba14cc69746af800a056c0a683b28d5b34d45888e0f16251aae697883303be20ba354c307062236a44e046a1961a34d234fc6790aa619b2343c2b105511a0615082a7016a1976159829e8c9731c4639838107f11906426884f1a8118de6148c251846309c15688471092350231ad175185645da319c471096e18c65a78b55055918be1f684248c5b2d3c5a58b55055a246c6a0462b8502358414246298b6605e42c446238b6605e42c546219a6a0fd45868383074d18661a081b70939183e46981f31b1e07b2306c6410c760c1229cc44d0a71017e02f873f1a65140634e85008c17214c42a8d408c0f1de43ff44dd95fa1372300d1bf0d4a47022f7c9051bc2240a2f5cc2d186635022f1cbd717aa0a72210c4211a6517867cf8fb48bbf3fac15b8fec8bb721044218546827704ec69745d9962a34d22e6c8891829172e8d182dd2349172644182ac8b7b367c18344cba206132c88245b5a2ea45dc61c8c3b055904f609e8d2e8b53113433245a7889a199a09bcd2f1ad204da2cfd0d721d5165e89f82d5228115868e185608b2319ec332457b9b8219a22b6cd330c22108216fc2df2399158616f91ca8abf2bc45ba455d984a308c6a04533975a14cc69944af91422224257454799d6338c6a04545906a378441b454399d627e46914541982e38ac60d453f915e316a29dc7bd0edd14e633c86648a6b19fc295c2490ccd149e49b88628a3f1f3c5ba451b921a24446a04509a2ea16d48bb4501849219b216fd1c705be4722278c951129e0a72277c8af18b513ae3e487fe89cb1ffc6f987fc89c316246d8858a89bf092426f447388e634d226fc67b0cd1137657d829c89a734cc2128db5084110962128d3289670eec1da829a896316142c680bf0b620a7a257c2cf127e21ac43144ad924a249c23844ab8632094418544a9911223f2251c2cf10d622ac43144a184860c3a24ec30f1b460c2224dc4c9098a0a7a24bcbdb17ba0a7224ac6c904ca075c18244898a9a19b2242c55d0d361982240cb93173a3502238cb3f08e111fe5c28b7d1a8111a6234846b053511ce1fa8b1108e32d0c156446d91122f744314457920e37f448044538282050c14f44479a62) (ReplayFast.packedGroup 6 0x14d233ecccb0cfa092433348979a620ac40c3876a912b22dc459829c8383070414d489386720c420c6c171031a1e7a448c171036a1e7a446c3fb1b5e0ffa445cd31056602ac15248878efe20f44014885939222bc4e04881984e30a415647b3844e01143d9476b9a620aa46b782aa8aab15543b5487f8d3a34c243ec17d0bee0e043988dcb0b051b3e3678c7a90f30dd41b64877807e21921bcc37906d921ce1bb829b02e6156c130887183161e7a436c5650ac60a6a434c5f702fa07b46c681ee8447088c113829e90cb0e042fb83f890c7156c430c6790cd9217e2ad867b0a012176058885b811a181a42cc32702e207ba3e9c7d30db5215e5c485111a69214e8879111099643dc86c90e2909f45648b443dfa29e44ac1ef484da20e4462424d0df21f1211e86f90f2907742e48674839a11a428a1d6d08d21510d861d68360906f3fc480247bd9fe2402a338c6711fb51e967e28fda8f433f147f043dd87ba3ed20e3c1c71f211d367bc8f908e2f071c7c547119ef23e2a338c6710e2e3f1a338c3dd0e223eda19bcd9d0cee34c4338833687bb0f541ee8fa087ab071c1ea8f8c838f0f2c0e38f7a806f003c00682bb00b212cc01b472b8a662eba387c91904661d32293c8b3178e0b3c444886f0a4d14ee57c8777058e250c3ca853a8e1b281c3d24709940e1caa367cbb3146d1a9e6828a348a7b345c5ac43539a2e1e821a8c35306a1146629e851881eb14f407a41978d4e065a28bc6cf0a2d0c9619287bc86c70c9478383630e1a3c7a1e5c32507961c2478445cb8b961c3a38ac7150e1d1d262e58748906b1c543a44833a2e6460a418d171230520be8b99180905345c48c04821a2aa459240ed15522c5206e89183e4901b440488a480ba1fe44523fed10122251fe687f91128fef435c87647f1a15e43123f6d0b121891fae85890c68fcf0da484c4007a022001a3f2d013000d1f667f38ffc8faf3fa47ff47cb9f7a3f423e3cfbf1fa5002e0058fac8f7f002c7d547bd9e0e0f2a192c7bd064a3b7a3decedb1de50f1e8e883c687c7473c1e343dba3a247521e9d1cf23a9035e06b8f948757035c7c9400b81ae002c7cb435987563df206bc7bd07a60f8c1ed80d706b23d1a3dec3ab1f011d861d58f7e878f474c1e342dfa38a0b7a387d1b50e1d1d268d9870e8e5346c43b04723a35e1d822e5d18d0b951c568c585ca87d346241f443e7a30e0f9a1f2d13107c90f8689783e08b2f44b42cb87152271165e2cb914486d341741b443d9a0b60f621ebd05907ad0d8682a8360800f408c00343cfa0420f3a1d8d01f07610eb680d83ac8e2f3ecc388cf9d07bb3e241eac1c71eed0f2e78e8362838f1c340e383dd07aa3cfc78d83ca838f071c7b5470d9e0a1c2676d8eee86ab39bc1aa43eb9cda0d521e3c3eb078e1c348ef43c7878e479a1f5c3eb0e121c348ee4709878e47922e5c5cb23421c448cb45cb8b9646aa1f4c3e9233e1c448ca43e98b9646a21f3c3e7233a1c448c943e78b96469a1f2c3e50e2a44f21f2c59722910f861f0871522750f862cb914687bf0f7c38a913687bf165c8a1436987be0f841b4906a87c31c8c83c43df8e2e421a1ecc3d907be0da483443df8e4641da1ecc71721090f5e1eb83d906d2419a1ecc72320e90f5e38b908286c30d841eb836920c90f5e391907286c31c5c840400786c2001c3a49030800f001c81f43cf87d20f3c3a4902e879f001c81e43b187ce0ec43a4902c8763001c81d43ad87ca0eb43a4902a875b001c81c43ab87560f8406b8f4307b10eae0e38f6e86c70d8c1ef83d7079e3d021b1c1c71ed90d561d8870906aa0eb41b183ab0e5114de5e8886f127e1e4a299c5330a6e34ba3bac033028601340aa83fb1712200a316cb530c591a063408d3088331a6420c476f8d3a1062366c2c7015a1b323a1c31702fa0a1239ad103220a1b9c3a146ff858e1dd43b7455192161bfa042c2c7011a02121e6c001079905a6167855102e605a237ec2c7019e02b404246e5999a1cd236cc2c70df91b5e15881770db21b5a343c44d0cf214e46d1866a8c8301143724637858e02c40424607858e1b322d1cd31030e1a1a2a1cc23184a190431b44678f8e181a004c0090a850a8669885a30b4a0a821a6c33f0699107e233841e8f770c64250446d859e11b2381c0e1058e02bc227824f0e051ee63f08939070d1ede25f8d6b09711ed64008de9100d1ece0f88d8103e51ec63348dc70cc91ebe3358da30cc904de09b813a895f2f7425740cd85a20332245c48b1a691eb616e8caa8da7001453642e185c21b4a3d5c2d10f751ea65898d348f4f2c3c69a4195911e06520c9c88f1a56064a1b6c00106d91e7605b8d2d0f391e8e5888d348ebb000c3ae42d585aa2efa3cfc2cf02d112362468d34891f123c69a4493892634d22a4c2d50a9112462488d348f370b4c44f4799858e02123cbc2bb006d0ece00283b283670b4c0d94079800601e23c9c2cf10c50a961528d30854f0a9c69842a3854634c2154c2a91a611e461708d1c884f109c699441d883a34ca3c6c0091a4504d609a8d2e826704cc697475f906a34ba36dc2c70edd0f4641c8d2e878320bc697435b80121b6a06bc3d101ae3c841718f171e323c8c4228d2f1e063c1c778835b1dae03b476c41a39dae1f7c76c40d78ebe0f047818f0103460f04780875f01ae))) (q (ReplayFast.packedGroup 6 0x29c4504a6b829e21146974a69914234c2533c07500f60a0a532c07100ee0a0a531c01f003234c419d868094c3200c6ee88049217243c4854a5f95222a1420089791a65297678c8f17029e25fc697484da16636f485a43df909a0f7a52dcae9089a34d232ac6550c76296c03983170509296e32a863b062e09fa189ca8d062529668ab915a94af017409a4a558cc6371433447e38fc61f842f141f783ee35640fa4a53916a32245eb8c5a94a30a7454647d18fa23b641718f031e0225fc0698eed0795293e697833b0271231e0df81c30535106e20d88c6949b042414f4a4b84fe01cc1424a499fbe3fd2523d17d07d11c163828972948b089c0fc4947999e251a521c9471a691976158865c8f631a6c12487b0947b2bbc579829c88b311641ba83b507251a7e226869d0d3d0c161868d73060928ee699831b1b6610822a2c5451a5d1a46698833b056a1a4405982a6946f0a6c35a8796946b34c435186d094630c0c80049e99fd6264c7f6449787fa36b41fd4239892e27a211ac235047234fa517c0af0f3127ee2e1829f187227ea515c50b1a7d288e42b8b749443447c8b683e1143f268c8af4a1d816612e2088c111021a09fa50dc40107fa1c7c42b87fe943336b42474a178efe0ab250ac7e30fc20a72509c1331ae204d225cc4bb1b6612e22b6c05d0ad9284660f8dfd1831283e05984ba941b34d40ed86fe9417272c3c187fe940717b45014a099276333c65e4a078006135414f4a03808e07ba500c0b31a6127fe0ba827e93fb2d544fdc003055927e63088d3293e70c9c13f49f182ea16124f7c2350472048a197c32f04fd27b626e8cbc93d72f0c4f4ccef1979278e025803303e527860bc85b30b1d01ae1b5806b0265270e4e1835d01be0a7a4eed09d1a6642f485f8745211220e245bc7d5116d270e6978141015204e2499c9ed126508ce7cc8f9b046608ec14f49bf8a6202cc25a46e1907a1b8205dc1ef017607c24dcc27f017a0a0a4d7c37b080126b608b829e935727d444f49a98f8a200a4d3c37d0b0525ae0be8967807e25160e181ee926b19ec49a481b85a60ab23f3cd35199e25223aacd35128a1e9a38ac7550e291d864b3881a87bf25ac4b383de87cf1d541f3459792ce165a1f5c3eb0ec10d8646b836087af235c1eb43d991ae0f621d5c8d70fcd0d661f583aa86ab0fac1ac41c786aa0fac0e340d787d6035a338c3eb06aa19c238bc35507d61c5a1eec3eb06aa0f721eac3eb06aa0f521e5c3eb06aa0f2a171c3eb06aa0b8a3e5c00b0f951f1e00587c6906b1d5441a45cb8eaa172a3a4c7550e910fa63aa83e8904325ac410481d92d620721f0c96707c10f964b3912507c926964b59150934725ac8a949a1831e1e7a4cfc33b0f7526764e5898c806b07bc01a81f4839f072c0e7829a93370c346bd830e9333075c0ec829a932f17dc0f78047009213924cac5df1ff11aae69781890e5e1aaa4c9c9ad13560ab24c8ca851a65263e697853102720dac0578059053526364fa88b91381262e3d38e0d0f452626023832710d1251e5c38946930f00f44464985867e0a9a267c4cf09ae34fa4c1c43100860ffa4c0cc8918b514ae34e852a92ff3c644228f1686c734d486d84cb06c507460e8897d86720c324bdc33b01a60c2a4bcc42d085e34fa4bbc3ed071a109a243c383090e0274350409b8132026c350497582fa25d2497c689125d25d602385f703f125ce6998751218125c63a890bc92df1d548b7893110661d241f4896d85be1c8c2b089648f7f19ec128862a80170fac3df800b04563e1a005c3ab001525ae8a58bd922990fae79d817f1e790d561f5804906a9259e8948511224d25968eb83c68c1318242ee49638eda3dd208fc1c312a9046e08f811b0975235606988d492c314cc5cf84be843f087c60e495f8736149425f495d80b225524abcbc91979255601d8796835f20fc0d788048e3720fc38d88bd129b379c400494b9082210c6a049499a6a0e0c4a3c7830d4125166f485d890f721044e9880686af0a74176887b06ad0e4e1c9836c8a2314445c88d34814b00fc3cb4087814a021a10fc21f18292506337866c927b030c14f4435886a0a7a49ac69b0cd9239619c88e49217242c1564933921a2402498d17d22fe14248b3916a925f026447c46858bea1a141704363a1c60c9687b910a85c70c941718362925b42f4495d091214d08ae7cc822b1f35219e88184db22090d5e1ab88668413220c60e82091209249e8ad916a924b0f4c1f148fb9f3224847cd48f982fa09fa386c67b0cd918c63868bb483c7440c318910483b7078c0ed87a291ef05f42c541fb8bb207ec35048f584b6097414d424f849a093c14d48ef9f3224647cd48d7a09e0e0c82845af8b5e235a476c1a9120923ae3c9829c91d323a46974867853a219c3c948e9868204ca473d0fb221d021e043879891cb07441824395872a0db246fcc6518de350246ccc8d0f19235e2d68d3e91ab0c7430c4343868634fa465c33b1a5d23267e48fde918f1dec36d48c58eee1b6a461c3051b1e0c2a45ec71b107e20123afcd2f107a1e3c3af48bb9a6a28bc66f86a0916f1e5436d48b18f06275c3ff489d939a2272456cd310d4606443ac48ab907a1df440148a58bda011c1fc48a1854a3624153489f9392227645189c084ef09dc6a0489b83e2360c0fb48998d3a) (q (ReplayFast.packedGroup 6 0x95c5084bdb991230e40ce81891102316c2fc83810b052f46076823314ba29c25e7cfeb057e3fb25e6c0190cb92f2e7e085df1f9229225e2c33b01d6230a5e1c67b050923de2a9867b11ed098e10e8263142123665d288d8977f1a743ac43cb81da34bc780897f07a9068e1e580ed9dae3b640d180ed1a5d2ef67e58fdf16492eee10b82411421169e34e85a6960b02cc5824bb9954642aa47bc5e711ed14d634e844d0cfe19946e88534976f0a6c5dac0b109692ece2a986c708be1c325d8cdcd0ccd2ebe49b893905392eb62a98aaa858b0fb416289788de334d43788e1f0f4d0f2e1e582e312fe3c0a5d5c71f0a4a2d425d3cc1b1c2630721a5c31704a20d2a5d0c3830702251a2a4c153087e15225cdc03100560ff221bc37d086e361c2c64ab38282053c5304945900a200c5308049065607ba27ec4fd156500ee01d8944903713545a7881a973302cc6984b9587361a8c4df4b9181662dda5c1c3b11fea40225bfc04b005e04d232fc65f0cae0c1a5bec367111e15025bdc0810e150b9e17386bb0d8608d40f84b798b2e456a5bbc4b51b7e12da250c31709412dce2a6842291af2e1c46b499b8486266a5b8c31702fa1d0c01a81f51496030435e89a7053d251e4a38d3496df05cc2c24b69891601d424948d78f062c5a0c7cd350f062d8a0b4c18f02d10ec646b83b086c3235c1b043cf91ae0f3a3f2c8d70fc9001e46b800696cb19e42a6858c96c734d466786a0892334d414f849b06f6124251aca3504b634c240dc81b053d2d8645c89f51201052669780d3029204e22aac5550bca1772291c52302a604fa5acc0a1013e07d233ac67505c1074636481d096a710543324a4f9a5e02cc527445188a22ba469a45ab832216aa037c4bf00de12d25a8c4ff089213ea449c31711251c16856870491d334bc02e88e8969305f418b824f012209fa55fc16b02ce1cec55f4b4784b211940578084968305ec2d9858a967b438c87e880d14e620a441a82df12ca158439183e922fa45b450f8a8b221e214c59dc74f21dd2396344827e8baf199c2eb866483a307446b988e492533e644948f9a964b177c7fa4b158cee0b82589cc151c4a305a588c59322cd2b468bc917b0c6a455c4274435a2ea45dc61d8ad0822b42cc85a81150869241e66589ea8c27241c482805f0c2610724e7c9c5139e350250bca171a692436486891109012c3e49d89aa961b34c419d82a7016a1c2a585c2b1050902fe05f858c961322244824a17942e11ca55acd35167e2ad2583c8811482307a582c33b0e152c0e03b82a69603029c5314aff856a0abc69f4afb814e04f257cc0170022105257bc44115ea32f21c3c943070d1e2e45f831715591bfe3c586fe863734cc2138d5d06352bd649f8943053928ae2898a2a95db292c3a9829e9197232c4614aeb9912171c62d4ae18ed60ac43754adb956237744434ad7816614a425a48d7a02e0cac80a40d791ae035c56a8f8e81af035c7d34ad59f323e6c6cb8f8695a7432c864845115d234d2568d1750d0a45da567c31701d607143c441099a660e2c25f8109084909f66cc827c87130e241b642258452089469f4acd979213c465e4acb8ef21b6a564c29f0cba025c563ca6514ce29b40664ac59a5e14a41ae4ac389fe0e0401c435f86be29fc3cf45bd9eea1d347d18fa504563e1c38843098b7a0c22560cd3517121e8a55fc2ed11f9224e1218892957b1f044e04abba21644343a790ef108d2ae618c86b5060d2ade644890b114e242239ec285149603041f6405f8e7a017c6974ab5945a1d52559c5031a7d2ac63bf883d10092abe1428d67050d0b2e7f582cb1fd92ab61838d7706192aae33d8a548faf1f5c7f18fd6955329fc33c87ae83cb20040f287fe954f0c64128831094bf097c4bd4277852e09da4d1c011002e0e641c88525096920866978f0103460b8a40eca7b14bd1d863b0882087cb0f9441043d787ca20721d8c3b107ad0d661ac8fa691af035c7d44821934620821ecc9a322c10da61ec88d706d2426a552c3d9212d2a8e1ec909487c344841f0471f81de1c7a48dc4cb1a6a078c48f891b0e691f1607687c51a5d1f7e07687df1a5d1f7607687dd1a5d0e4e00a83928837059c20d499d8f822672550c5250a6614c454e8d2e8d5706143554975864e25d24aec0d112b927ee1c18bf302fa1a2c2c2498b92721dec3e9418d836a063222cc56308b122de57988b68d0b17144fd454f931634d208fc0db023d097612e80ef08c218da1dec50d0d090e5e2a7845d072e0ef254fc93710d622a43c943a787060e9a3a6c3eb0e992a765c387c316e92a6e69780a70271101e2038d309533223c155833b1a612a5e5478a8d053904ee697813b1aee04d252bcd2f0682295a54ac1311a7d2a2e88f83e0840b3224102486d80b61e5a2f8c0eb01da0fba1c9c86d072516b62f885ad0b190de61bc829a8e3f03c414d471d8e3a1c7c1fc486f90de1e4a544c21f05592a1e3658666880f0cec2034a8399ba1e42540c25106320a0a53fc5590ab60a6a430c86110c6156414d4a7d8a5a13ea53ccd2f067603ac296813894ef0c5c14143ef970e0fba53ac0e101ce0a6a539c761103919560be865494e30f541ee85e104563e1a537cb8716e904f669781391aba04f2536c06900da0a0a4d2d10b0b2f269488d85969143007c00c8d310cba) (ReplayFast.packedGroup 6 0x64c0cb834e839b34bc55a8c49142e1b84355872f1bde0f420d8cd2f1a662ea439d83c1039a1b120d2c1a7100a06940d68900834f069c0d8890084a705f45014205976630f440141bb87da102403740ff84a617441a582510baa17442e785d30b8e21fc5c38b3d15ca1f141d18d3303762dd42998a7b01fe2a3c5468c4718a2313c1298c89079a302c2268dc50c8627e4667878315ea063c57b83f50f46338c67582691a62184c1028d2f155a35dc53a80b306560a9c0b98bff088927e63e28b3d15ca2e1c12985cf0b8e17542e8817d07920c5c501827f1aee027469783f513f22512605c5d10b9e312a5ffcbff0b09184e699880314c2201419589db13a601241868d4107fa07c419f8923086610243098c0b0f59312e33d85011a6121fe128887e8dbb012436e487f88be173c2e8870d10fd2506347894098630c54198830c93f32e8c4fc820590221b8440a820497c7440c268910497a330c461b8d4090a321441564b3d84a22cf25ccca2714851e5e01f879708220ff2492c4cb21b1229616f8561124903fe07f88a495a3459c8b58ad0967b17442e78aaa8e471c8c2b04a9587f20ff40958a948cdf19bc3398d3e95a71a2c66f8584950f2b645cf8a9c84a71f3c1294a038d16332c2c24253862e094c3c189cb189624ec667817d0b9e171c2ea8b871406221419f867b0b0a21fc1288875133a11146978b99054d280e0f78a0317c5094e6258ae504a529c65438bd08c03180459e40ed950e03b4538496f8c0225ba41dcad310751fde56987f68b3f2b4c2cf41c781da071a338c0ed150e19c238bc0ed0e2d0f760768a8707b90f5607683d485c703b417145e1950e17823e5ca870f95002e543800b1f7a3f4a16fc60105bd1586300856098a72b4c8694c07950e3eea21eca871f710a4e56990d484a7312c0be85cf0b8e17542e88253065627340f780350526173c2e88c0685272e1c5468a8f0a3e00fc299867b18a613c42c2858f0ea60a145258ccb159a241c606829f01ca34c435284b7087a0a4c3cf4c53849234c2603c67b18a51c864bc842b019208bc37542539896173c2e385d30baa1744603872104a6192c6984c0781d229ec5468a8f1a6613c418b898d1a5e34c4059878904861a7406980e714c62c341f683fd0a22027460347218ba21c82629c45f0a0234c2087c4010072043c32e4acf8092238c0f74721931a34bc5678d308a231c8428884008e432e3c39087fe91772e3c45d4c4d82fa19ec2c74c4b8b9e17445bc466b8cd6368433145118a222f8a624c88318522e9a622c03f006d30fe0538134987b14441fc4c3582e61e7a616c17d0cf616120c1c1830f3d30963e789c092db18043a4896c983305dc0fb80c105091d965e987648f7b1ef41d84c17911e23f2608c04702e6303e2fb81ee981b045c062829e98130fb44464c078e1a19ec4ff841486b714bc1ad4c038bee0fda472c17d11c92f76542862e97b74274426909e8c03180469847c7950e3eec3e347479fca1d1a2b6c56d1a652ece4018ddf100d2ec61608d3096f309445554b1782e621c2561cd3515b22e1c3d14a879f5e094c7d849959a623f5c7f18994947f117c34e8964943701141fd496597621982479c58d1b0e1622478d10b16f1192e34e8bb28baf011421884968a730e0453f802307f1112622486cb1131086650f916c83a728fc0e98bbb1a62098c10c424b8d3a14e210cc24b0cf614d434e875514b6175a0e9c2631776074c37881bd17b9074e53d8c89043e223c51f8d31049600145488bdd150a0b1c0e681d31a661a742268219117e23c44798679160a2aa42fb8877007e169c69783c10a1a141c24b86c3173e14cc218842f18061bb210cca3f04c62f74698869d150a34cc1638a9114f6322410f888f1776086485a824b238206740c48c5b0bf22f6c2fc844d0d3a075484f8d3303a606f416390891fae092c7d78367148226fc8778d2f1e0220841f580d71f761f1c4b2869d0bf214e453f8a1b0a1e192a50dc6790b4e0e0434e8a41089a34cc1b389bf1a5e00145618a870d761b0c46b89d7143610c4216842f0dda0cc409189611446124a4b2cf750b7a3ee47e787d71fc626543f283ab0fe203b434e81d52196427c0e981bd058e42247eb9185235a44141258faf033a06242da91670a7229fc43b84ff0a1e215c88b8eed162e25fc53890db177a167c80787f9079e2a8c85590c121aa439c87d910f15160f94414883505be25942b0872307d245f48b683d90b2e0d8c86990bd214e42441d89009200224e45614bdb9422220461c8bef0cf229fc5ed803f092e222c0bd83ec98070bd419887970246102c25f464b807a192a5fac8b90ec928fe51f8a7a83930cec53a830a838307240e042878dae0a1a51fc5f7147d2fc65c38b16973720dc1b04a3f97ba2fd45088a3f06ce32ec5f882631a62092c5dd81bd03a61bc4644821f111e2a44561c69d111619ec0028ac305621d0a561c3811a660a7c1f68ac300722e6c42b84250a662dd25fac67b033a06244408c3917ea0e040be858297eb32ec1318bbb0ea92fbe1c08bee97e70cec53a88c297e3250c5ee4bef8cf216321e6c55308c60ddc1e64be585361ad420a863697c701243ff45ff8bfe048a5f0c0b9018a1daa5efc84707bd2f766448a970402087a143c65d053e025c1434257897a35bc25f42198432)))) (q (q (ReplayFast.packedGroup 6 0x25aa0ffc46308ca34c434e8b67118e07fc0bb8171082a1e5c01f82f707fa10ac37541ff88c611944638317089a34c434e896703ee2b3c20a82cf053a1de423386ad128a26cc4d881ff1596203c697833b167a1be43878904852f287c8d689a281eb332c56687cf172e03d457b42799a620cec62e40f5938e151a079c5f702fa34c434e863f15222a146998b6715420c5c0fb81ef007e31e418b863f03de00fc02481f7028a42247ba835501ae1f1c6038eed034616f421e8fcf0fae400400383ab150a427c69987510fe2265480683cf154642ac86082930fee34c434e85df1fae2a447c387110212445c8b390ef1912461431a8279003a00841588b59059608cc3b58b05054a402456b81611a5e02c41d888370c3a1f0c48c83610c4a314c41c80f521d220ec07990fb124a0c1c40688530b2e2a2c1ec83e522da20bc8be83e912da46b432b865318d109e65488a85151a0c5c5c38b7d089a11942318415059e2a5c3e4877916ea1ab440281ff04f2332c32b865b07ea2ab4186879f069634bc19f888f102223fa13ccd310d3a29fc1af8c4d111e30ac60e8c1b052e09e46818367043a341c37d83a896fb34cc5b38d310d3a2a8418b82f50cf631dc53f86ef189a0a6c61589ad16fa0d7a63cc1d30cf611942c180c318ef02c404480df18ed0bd6698869d0cf625943328a7f0162022417a892098ef197403182888dd312fc25d838b0dd131a6377879f053518fe31f8d3098af40241d842cb803a008416582331fea17847e58fde935b12fc03789ac98ab074c33d8583018a17141448c1b00c2315a31fc63f15222a146998b6715421a740e181bf082a259434e81c3037e105469982f1124202c446385590ddd0226058863701be022414f4c4b872212d25d5c7430512290c0488a7e952b1974144463f9a6222fc5428a91191234cc55081c3037e105434e81bb16ce18fc34e81c3037e10540ae86bb05e2194c37788c701620a9c49082af056a2a5231fc69d038606fc20a8d3315420c5c5c3863f1a660ac400e869d082a0c5c5c3867b1896083c3a182890ab202c40488783199e2fcc15384b90f4634bc19f8b5510361f0c0d2463f8c7e02c449080df09720bbc14f80750c6d18fe0e988c70dde0e4431f84bf00de126c14f84d50d5a02743c1827e837707840bb81bb07f92d9e022843107f92c560598b0c95af3bb46978f0112fe19c254ac0451529268e8b68971a2fa0fa44b6485f8bf2316a0acc1591a7d16465ec8bd30b21042636581088d07090c34182b50e851bbe1c8836c82971a340a584be8cfb01bc1f6432986522c522e4c3b70f2e00fc274c4e907f104b638f8310821332242e488b914f60f140848c5504a2318c62d85f91a621a740968d31062e13a417b86ef080210ac5708b590dd504b664485c91172315453d810918c6149422f87cf078a2a3c5468c5b0bf204b4698869d0cfa2e1c3cb845f10be2eaa27ec91918a504b61288317185a19ec0be896b14fe160c0fa80ef025a0c444b884fb02c203243a1814d09f91726084831704a20c1c07780f108be34c434e820e84bb10046ac83fe841f29fc38641d38cf605f42fb8a7f0b0904266398c89117e29ec1e28a8508be31542928c5b0bf234c4124869d03a6357c107820b0212225c4458ae107da01141fe41d395ae34bc0e989f5191222fc62a85251a621a7462d85f9078a117c5c38317038606fc179825d0cfa2eaa12ecd310d3a0924616817d14fe02c422380df0d02223c320890483a72b5c45f8c89038606fc6318c5b1a6234bc34e85f918c609443e1845f18aa32241e28a7b16ce268c6308c670cfa259412e883d0bb632f40e9883f110217224d1c69d04a2117c2928c2d0cf605f453f858301de02c409688c309f612e40b0833118d117262e48c1c84bb14942a280b7134612d414d840904ba027436e4bab8d3a094422f8bfb0e1a29fc2ac825d175602743504c69829613f2544c20915112b5e63988bf1912316c2fc8c6914f60f1422f8c550a4a34c4124869d0166037c56b840907fa0114179868098e72f645e08c6d8bee30b2634c0eb04a2230c19d8d3098c72f645e98b7898bf2fa42ec4c5d8166248262cc5c30b8a0a7a62bc367096931566998a84957729fc5554925a1ca43dc55d892522152c5e1308b16806f00f401b4c5188be141406e84fa942702cc5094c4f882a1c32196c32d0a262c5254fc889153d27c633d89f0988f337466b8d4093171e544c54c3d97a633bc5044241907220ea10bc241042e306a600ca2d18012ec67f58bb11fd9306644484a28f1b27dc3c64c0b912e1baa5ffc0050dc10aae44782aa975305d43cf4b3d815234c434e8a62965f2c146984af789e226323dac719107e1ed23b3c769055a1cbc3b34a179a8227946124a07910630ec5d34a038ef22a5a4fcca97165e2b2a4b8c9cb175e0c5c35445d59f0e1752496c1ab1005248606f86809233427c69990890ea224b2483cb870ffd175638b85d491771e0c45d46c58d8a34ca452c7790f2a1f4a36ec4010dba0ff243fc5cb0e52229239dc867053e190e88184d52209184e56e89068bab17844b180ec8ba7427c6999093214e25c22e7d103220a219c50381e28b8f1e7c1458284879b2ad450b43c189b60a7a1a7ca270d410d2e48c8921055906c66978d330362080455f41978656273460c4193869a) (q (ReplayFast.packedGroup 6 0xf940d58251062e1c0c2d480810966097424188e483574364424910b02fa19ec2cb827f07b202744b781ab14b104c65f38c5e825732240dd83fd026204ac30e85150a2e187a042c085008e2cfc69780d30bee34c419d84171a662a12042cb3f1a5e02143658d31042f097c5e241ab945a1ab2042ca8d1a62097c644803b1a5e235c0428d2f0676097c34e85f7089a1a1c2ad855914ea2a445428d33082e0e8401f8411155209742418a2e810b085c231808508c61194463825f0d3a17dc5c3878302c61f243678bf3155a156c0b9832b088225143ff86210356012438483a4810b28e42318465118e17dc31d80e7010a264251ccbf3059e2a5a10bc8d7170e1e0c10b825f0d3a1f245828b75111e2ccc58f8b31158630543458be8842f2a3c54b85e31112294c10b8b2116463052513c441163e2b0a384c70914711b3e2318465118e17dc31d83a301ce289a10bcba704e217dc5c3878315861ea466e82170d9e31d25f4cbd90f5d289e0428d3291af2e1c66f8bc11a621a7412f8b05111e2e9c51688d7144e2fa462d82ed0f922dd4613cb3316622c4a59fc03b150e117c698869d053128b65908b2316251bde01d8a8709fe1bdc54b87950da72a4412e8b9f150a151469986e108662cfc5208a2d184e1b4a192c32507c1329e2de843c994b42fc6294c518d963142650c5af1941328e46387848edf070c3b74c11863a06fc60847e18fc22a5a20bc3a10822105c1fe467d873619f2650c66f19351ca678c81551e2d15862e583e705be1ca41ed8561078d327e1f68740934314c44d04c9d918e2ab264dc58d1b06161a622c0e71889326611a829e992f2f645fa4159844e01e20abcf1702ae0562144c2891a5d322e64583608e0345d48bb85b50b8a170c3804c9581c2039c53a817306bd18ee328863b16de1052509ca131a5d2c5e46383068e57011460141b5836a2c5a0efc1df0f390a6612f86cb12c909b61368299102a1caa592c03f07f925c65928d308583170c2c642bf9fd63fb44f482c1057e1d2a419c59707b245b44b7883322b6455c31a897099230f648b64c518a4a0edc6284c8f80921ffa646c3150621322e4d18836976b05e42e28a718b1237342c145e19dda3dd45da85e1000a29c2496d0891a66427c3a88240842f085c1d348d5925a1ffa342cc3b0d09208641081a311aa3bb24eec6b5075d2136629884d13b9321e85383a8990334c42ef8ff498fb196431e827e98f715345bc4c79a206441463bc4d109b234fa607c047181d31a611a81ec866b0cd41874c638bee259a32dd00d079d140e26d865a86531ae428183289787153435e8c4c949b05f45e1405780ae29325dbcfa3087906ee0dd83f88dc71b8c1768c5a976b3bb47ba85e101da23bc3834bab837e05a21ccc399176d2b8621589ae934311945d548598152136c25b417182e226822d4c67f0b511e5e07880848e431c3c7cd403b8076166c2c984048b2311945da44058bee31321d4d0bd18a50a261a483a084b3024c1f641bb880a0fda0a5c2490d3a164201dca85007503ce21c8afe8193095412c829a807700ec53d409b80da01ec25c403b9522026c45f8c7301e600ec6448c5b1a66011c2fc83fd081a0c9c0e1814b1a66011c2fc83fd08562d9c69882490d3a0bcc064414b83da05c420a81bb0d3a34c2064cae101421baa04dc0f300762a4445c8c73008e34cc1938c8918b617e405d83fd07da102404d85f91a66036c042409b90b2103420a806f0d3a34c2042c3bb0f2d00ee5428a7b1a66026c12880f3064e011c0be89890bee07b40f7803b117e06fc20a814b076a12cc35a8b47010a0c2c05880c8829717dc33d817d008e318c64483f907fa0a2442b850f081a1024346814b18b612fc2c18bfb17ee13642ec4289808e0ff42158409081a2d9c19682511a621a74390806f02c20fb40508ae0813729ec35d815d04a203cc1938c89008e31cc0be867b0bee0b2c0f681ef028a22fc0df8c5b082a2a4454283f907fa34cc42b850b081a102421883a917f62fdc04d8d3115fe0a221d4c5850b0619141d44c5d816202124cfc0d3133d315688191050e7613642688234982f10ac1d949e393c604fa5d5c0af09692df66cc82a28eb3062c3ac4b5998b245da59ec2811b020a0a56bc5e11f951a865fd8bf70d4126b60ff829e934717843d2496d89361ba2152c0b9054920ee0be867b0b05206e881910510ce196a3d9c3e70ed71ca42b046fb8d3a083a37ac94b1009196e5aa881a8c7f1de4397862785da1bd2312cc170549174e85390f707a342f462990e286a3174c629434d8a8e32f20edcd2f107a076c1e840c982c2322406441f7862e06dc0fb42f58d3a092469782f5030e2efa17acd2f069202cc37582a7026a09e63d982af056a054c2fd8d3e83ff34cc1c5842b084903ce07981b7062e05f410381f682133e647cd823305a20d2a07ac2cb14fd03260a280c90c3a0d341a8862681e7094453d8c7302122e1c64480f30f9e03a445c8b751a66316c29985f90c4a042463980f301d234cc5488c891172316c2fc8b67151a2e1c3e78b75151e07fc18b817d1a621a746308c670bf214cc13c8d2f12ce03d417a82b1062e19ec5fd8bf717561992312cc2d0ab6189416584148c4b34c45488b67062e25ac34e867b02fa31cc0e982c718ee2a5c4448c548753030c4d642cb862e) (ReplayFast.packedGroup 6 0x2f32288ca0511b1033e0678b4688d717e4575412b825634c21b1c92506c5101603585930b361012098c13118410d860e18c44842f085c1b0446984be328a20bc08d04fd104604686fc881b0c9c36743cd97a245da1b5c05302aa0daa16ac54305aa1572035c06b14f50f161c2836c85d7024436642e5836e224a103d0ab218107365ac9174837734bc5358c3e80d701ac103817d03ed0206235808083631c2c03682a8826f33d43c6408188d229fc0da406b80d6020401d81b10fc61f7445c85f7008e32244c08a91150a0ff469987db151a10ac20684111a5e28544448ba71a6204dc2298bed176906c60d885f7007601ac02381bb0a0a34c45c48b75173e2a441fe84111a5e034c19d83a0836334cc54241a78a220ff20afcff50f7904ae7eb8bbc81e703cc32e40c38cba2cf2038c4f10c2501ae04087cf18e60bac01d80811a6201ac03880c302be070c0df846905fe0b94365825f117232241db8a7d170e13fc62d8a8f0bee2a345b381cd04be22e44fa81a70256074c33d82c703621b4a0e6c3c51172319c630812b039a27dc4f2872d0d5a04c43bc81e5174d0f160e98a4d02fa19ec056865d0da6160c53c8005140e212c42842eb950a34ca0f2c889152d073654681a50ef22a5c313888911d906c640986268257312409541a78c7e06920afc2e51a5e27d412f8c89170e2a145cf85f7078a34cc3af86ab16ce057c526817d0cf619742c186d3000a281c370415f84be312409582ad000a1c22061c07101020bfc1798d31034e26740408b87150a17dc5058d330092105a038c08102be17dc0358c89007626dc69886cb034e0c5c03881b10f2e0f145b38d2f1366097c5c38b9f0186119c35582c70092074c3d08c4909fe04aa0d3c081127224dc54b415f80d61b2c698825f010200ec18b80711a5e2294061412b88e21ab41e6809d0efe1a2c53b82ad000a1972061cc891a5e27d406188b9173e2a5c2fb875f0d560b3c44485c908d22a2467e8cef12c9030e6978d330d8a222455f407784be0cec39f407181d61e22035c03b07de2ccc04080e91a6600ec5438d3119122a3454783ef1a5e0cec45c8b8707e2316c12f807103860b9417f806b136e2ebc03b825f17da05f433d8bfb17ee307c13f8b1b013a2fc203bc1d3058e02b40f2862680d72a4445c85f716ce2e1c69783f1151e2a3464487cd103a01241fe842b082201ac099829f016e02b4565829d11121e4c0bf8beb03da030c53f858880e3069c04080e91a6600ec5438d3119122a3454783ef117234bc62d825f188a01c427883170f1203840e981cd174e307c0be8a7f17f62fdc4478b1b0f3e198c3aa4071862e322401d808107de03a46998a91117217dc5b38d31150e34bc19d8b8707e2316c12f881d00920ff405d842b08220fb4053813514d601dc038877114ee0a9c384867702be04aa0f2c05f0265069e698803b150e34bc19d8081117217dc5c380e91a660fc41f78a8f151a2a446448c5b04be057418082eb06061aec3e38049103a26dc4d981e508ce200414e81a711122a2240ecb8714162a3c54688b90f9a09c440e87ff08ce027414e88890f2605fc33d827e903b2e745c989d1138e15742408c3710751f365d38c1f111227e23e3c12b092e02ec208806b07d919ae5cf8b748cc719e41f9866a89ef19ec53f866289d30c5c4cd42f589ee13a2040c2f50d9602040db8d3106720c323d0c5f715220fe2384c6d70cfe2b22382c69d18150bd601d8081036e34c419c830d150a34cc3028d5f150e34bc2508a910be214cc0ae81ff05e91c0e3e487cd05390c3618b825106191bde3c787aa8dbb090c5e246d382fa17dc1db8a4b0b0609fc3a9809d07da1b7229bc8890a6d1b3e33d88f8851f0c5c12f86cb0cf62934367825f0d9603bc0788a7f0cd20a3c331830d037e11a2367c8c3060e0a3c0df81c308d20a6231dca7f1859187e5a187a88c3b141c40e45e18676097c46145bd8f922a5a10bc6710bbe20da0e6c1d3185629fc2024081810229ea0d5c6cb042d02060d58081039a06ac3658081007634c412f8bc51a5e14ec6678bd319de32f449f8a96839b34c43658251178a1a74128831708be2a146998525076e16f45468d2f0f861a745e9803b19de32246658c49039a13fc37b86d311122cdc60a45bd98da17dc33d817d12d6293453f8b671496160c32e80b1181a0e2c260451787d20f9c43f41ab810200ec6448bd319de2a1c5c38d2f03562a1c6978b87150a34cc2988bd319de195c32486530cb234c4582833b0166223c58682a714c62e9c60a836716622c842af84c10be21f2454b835d14a6126c60685f7026223ca0d5c2511a621a7419d8b051186223c3e2855f1829021650f915b22da45ac8be917907d21582040c08108be34c434e8298810302140408d310d3a06aa0e6cd2f156a31243708b870f862e7c2a281cd16722cdc19f86f916250ec66998a848357094418b85f7182205f433d896b082a09fc3d7808d14fd020684490011eea0d5406b87c7180e02147e08fcd0fae001c1d58eed034616f421e8f870e2200ec5438f030bc23f2c3a3900d079e2a8c3d08c8120120ec484890ad0fd61c1414987f71a5e2e1c88b8251062e46b43a78c89230a34c47eb869d0166177c54287a5160a298c58688371a66246444783ed06c2314c49690e921ca1ff487e910f1516))) (q (ReplayFast.packedGroup 6 0xd547ba8d951f35145669a8b890a290e9602483a492bb2574699438d91420e32044c24701110b5e6cf82d6926b059458743dd849224d2095c3dd025521b6008886c832f272c0cb456d87ba15b2567c93b133929e64e68a7894c7071456745ab8c2e16aa507ca0f1a651f063e08a628303003c0c04925924a34ca30fc61f1a690f1e1e38d34826f324c09b46a58e3e1a92459cadd187915ee2bd8660871322cc1c44be588ca099c06c8086818b0cfc0624411848e10424c5cadf131526064c08ca697a3097c6184bcd812e28625dec01b003208ca5bdc021003a08ca49ec6a3096d231657e88c480132e9464280089077210441d47378b1624f40fa434d8e6e0d3220ec9c10656231c01a4031884e00c420e4aed9a5e02cc5624a4182fa0c5c1288aec94232904508473182fa17dc39845c7977a34d2041c08316f513ce6988bcd09e613e433d850085af0b5c17785c68cfb34cc33e839b084d2f3607780f114fd26e64dc8d34978b0fb4583cd33084a357c21349b98cfe092469a80990916123c4dc80fd045923961ca85cc81230244123827e84fb05f4344827d11c906260ce818919122c1a5dfc3170bae2b2249ec03512792ef61ba848a8503025c1404bb5839e127202bcb6900ae124a09acd2f0a6204d2248cd350a1e010c248429988be0a625acc3ed04aa025c59e4b5384860c5c36b4b49802e004420a869d09692d1e69985330d62357c21248718486072c0ba8870967f094433f89b88b9b2f5c64485cc90672f04419472b88621caa38dcb8b0e35168e42b8b8b08010e264a7846c86df0dbc1c444b1853e0df4258456d8256315a221d10d0b2d0e366988d3307720d241c6443b870a0a6a1c6cd330b460fb42b6402b806600ac09a41a78e82069a079c2b1056603cc21d8443053d0c6e14f83ed071a0c6a592cae5153907860f0849692c313141c58960957f2b94074407380e62afa26ac4d909a9251e69a8ae5128d2c8e24583f9013a323a36fcb690dbd2c866668af113d52c6e19f8abc962727944fb872c86470c8c1424b0f91121f92582c69d137d2bee1ba84b30ddd2bae195831d0ffd2b3e45f88339912316a03ac64b21f6443c3fc8a8b07ca438c87b910b106501a603a806909752b1e14d84b310db073c4364a199a6a28642464abf9a6a01ec50c8a7c8d570c743554abd911e1c2a55ac783170e200a53ec07b00e61232335c7c30cd501be1cd806e8257068c1f58f8f176e04aa478c9390db520962e788f0879b0f348ba42a3811a27ca099c0910f31031605b8825026502e606280b9054529e6195817d03dd25ee18c824312f529de34d86648b6705ec2d9858692bb225c507895c94d724641164a6393ea22724f9c17d13e528165748ae5140918ae0ba862a94b324b4423458581ca0c6a05fc0bf0b0929261248d3084b305ec12c4a39816227e2507c42b141d28be2cf87f8942b09245344a138ef229824a5cae5083d0cb635b832c868734c4124868f056a0a9a12ac42b08620952199ccf512950ca6231832885870ccc1a1425584aa0b0a507c38b084d08b632e822d053d16ae351839b0b5514b64e68abc86bf0154210432f8a6614b428f418182de06041af42cd81360a7a15cc2b912f10b264e4832e84ab0b34164829e831b09540c6422d81262b1a0d9c22d03651a5634a8d3e940b092434e866486b71a541ad49f99a621a6c0c8870a933705ec14f47058e0a34c22f4cfc91492315a196c5e9065926063a6876d176d25f634e8b5292df34bc0a08afa92330ac448c496b9a5e14c4509495d8dd6249602a8431147524660bd862a89f7149427d49179fea0f3a48aca4b053d23e6545876091db4304149406b81fe01aa475c54d0d3219923a2c745211123662f388bb862e22ea46bc26701c2230a45dc17d03e922961dd8b24912b34cc84f8751190d224e18b824f1559174e84885d2878f2e3c0c742df85be0f1a43fc9cb1849214634e84150cd91bf6130816882af055c78c44d589aa1bf21f0d10b07c113a619c84e89077271c4014837954a42aa40ed10d07c1200602f84568fef1054517440581fe10123f2c89511d51f8e4ae80cf0535187e3bf861e8f9b19fc22685008f8f1a7450747598d16332c52a43e39a621a74130875887a70f4c1f145918d3a16423c2ca750f091ec648a89171a811e8602f89028f2f0edc53e479385c61c423c6d0c10c951c8622f87208ee302b43cc475f836e25f23aac2e3150e3c0a141c67f01320a0a390c6990cc10c360db830c8dfb136c2688c988df7174420242a59a621b4c32e82a5053d1b4e08b838b096d048e22681230975158687e910e846f3e6411b8f9a887f45e42b042c58a9a19ec3d840f395fe10fc07942c3858a0b0c4bc46cd803e029c34046c58e423e620b8c1bf02e11aae463849c86973e641a58f9a8d4b29d45438d2e86bf005c009835e8cef00540068b4886d31f941b44007800e0da21d5c7e507550f6e00383aa85bf0b7c1ed43d385be0f4a149c2930fed198e14990e88c970a4c873435986b2301a06bc0d7180d0f3e80783ce887b3e9421e463f8d4a34c2173c2fd05cd184e12486fa8bfb23d45f2435795ea0d5a0b8c24502e117265df8d308b1317f4567441b8492192a1c9c7db161d058e0b1841a865300441c941b58ab606d2068c5fb065100de06880368abb22ec69a4543803e) (q (ReplayFast.packedGroup 6 0xdea457c25f0ebd1896534862491232f4c5fa487999de2b7465e483b86620cf469f480d904e3c0221bc4370cb9202634c854d0d0d1f765428a971a660b3c22c829a83bf0ee40ef47bd8be60fda3c2c90f0eb91dd67f18ff88e972dd45798a9680db01b403d84ba8e43011403c4661970e1e0c404457b8e4215ec34c8d350cc22e1c2288b748e7f143c69a885715ca2dd238fcae514dd1bf65c38a8f03422dd237bcd310d3a2cba357c451089a1aba07bc99d0a4e03da357ca9d1a6913be63584ee8ce3175c4b6437b89360dec60b45ed95ca17b2308c5f9183d17b65c38b748b8f2e045ba45419852220c2a0457b8d3215ea29fcc890c2214fa110cce3179231ac457875b0a8e273c4f389c083eb0e4443c40c180aa089c11040bd817a03040fa41bda13e2a9485587eb12e6167c32590fb101a29cc414910f1516287c8b6917d07d2172c1e9876b07ce45e48b5915b0b2e442c0de90f68b4717e42f68c5a8aeb2c0469843c5831622421b8c37107890d7e69983ed0c2e0d7c4bb4539804200740bb822303ed0ef63bf86f685f7089c0fb40cd9a6a299c04b807301990ba669a80990cfe171a13bcc6713a22e346628790840f320c6308c5a822b34cc84f81150fe10806699909f022a081a0feca870cd634d442b85d70cfe1c245a98197135d06f684881bc83ab19c42ef87bc837b225487140679a6a0e046e6853900ce018c2454197885610c456440dd99123122014c883156d008e0cb830305f6008c0338029129e1aba014c9650d3a34c2011ca7b01ba065c2ac855b0e3e1ad453a8d2f17b226f42a98a851a66168c53f8023004a00a42a68dcd077a0c0c17d82f70fba0ba40de8201126e34c42d3869d0a5634d452d8b8715422a740ff8b970dd610c42108425191211ac1b38c5b182a0b2c1fe8c1b18ca31bc2ba827704fe027441d41bd81ba065c2ac855b0e3e1ad453a8d2f17b226f42a98a851a66168c53f8023004a00a46e683bd13660c0c17d82f7152e07540de8d310b4e1a742958d35170e2a8454e8467135207fc42288110dd610c4210842500f2322423584a718b60b2c38588cf03fa2d82357c2c7152d168e4a78951152d15c60be8034877b065c17d82e9151e2a345d78d310562293217fc17b1615089669983b71789065e0cb80f101ba03bc53f419781ba065c69780e701c229fa0cbc0dd032e156c6e6830305f60ba411282ff0ae21f0463142ff85fe1f740118a791319089620a86670d3a34c207ac5f71b9a19dc07a419785fe0ba437e8a91150a05f40cb85f70f8200d20cbc5f70fba0bec17f867b02fa34cc18182e90f8207d44c689b51362272c0cb828504fe292c39e80d5013a168c14f8945000a0e2c357883d0dc21cfc6998b07168e14bc290851f044a2b941de8d348e7f3224387838e81ab0e0c1c0837d128e2452014c0d500520a6a37ec0db01ba036453f469582fa303a304cbcf0e9627a22aacd350936286206ec0dd15210c4e33c848883bf179430440dd81ba0c0c17d8d3503be34c2164c5f90bca316a102c50f008e21920efc679089a1a7433640ff8d2a081206ec0dd1a6103a62f280ff0bb9037606e82fb05fe0bdc17483131a5e1cfc5c380e101ce0c0c3ee894b16ea03a453d85331a662a3c5468c3d059e05cc14e8aab0592077c45c8b871396282c37e8d2f1a6202cc2f2855501fe0df41bb869d0f0a1a041678053152e04d43bc87748dfb162460f41df8dfa077c44e437386e60f1237bc83d16861bda189c31309e52d365ff829e862734c406e8303150a34cc17f82fb0fba0ba44a58a9d15422a3c54689f5169a1bf44e58ab5175e270440787b906251bf62fb8bbf0cf605f416582b3056200d4428829f0dfa0df40358a0e9813117c3094b4d915e27346128aab0591291649b8bd7183118c60228a44873b292c39b426d87222d1a0efcacb0ef22cd4530826d0c62077a164c951129e2a5a0c1ccc103f503de49c8a9681bb0c0c17d867b169a19ec06e80d31a5e0c0c17f8a851a660ba417d80db01b21f745748a7b030622bc20a8a55059e05d407b8b8901f22dd413f82c9152e24ec3dc882307392d36336869d1a6103de3cf8393169a0a1413f80b501ee30220c1ca851a66304461e416f82de060a2c7c67908460e04615858e89c305fc21142c18cf2316416084e102f20a7a160c37f058128e651c8d308e570e043954c459a62062c2e44b4d82ea005c064867b149507ee0fd85d9169a0ab2260c44d0936130261fc9f5067e0e846984c3d94fe0a6c20a86ef86ee1bba244c699091121ae0bf886b181d30de397890f08ad1e063c087aa90db036c01e886c87870f0c2f18c5a986b2a1453d909f21122ee21adc6c306b530864538c1f97a6322462d4321914e322462d42e186420b82606c2651869301e14d82cf09b92cfe04c8b3e8147022c051879897e319e42a68a7692ef25dc14f4beb99121da21d7c8c7075d288e27f8a2296fb0e0c30f4ac196fa1c2a524c5970996442a497c39b0a621302403c8b910651e1e45388328ee7154c3648b788e0b292438243998d460e6208bc0fd022e160a34ac049100d0c9e193892e8d1b1a3434a46e98d3a1ba236dc7730f0e1b6a140c689050124f61cd893c8b672d046d785b287f32b041c183f897d300fc05d4be78bbe34c25dfc67b04a21d0a587cb53177d0d661ac8f9901ae) (ReplayFast.packedGroup 6 0x2d9c2eb90d90c0215dc8ab414b97ea13f20a3c5e702fa09fc04e89448253445c0948d31049228fa097c37d053d04a6698804d222e2a1427c84ed09ea02cc07d8349068601ea092c23d099d03ee6e38d310d8e272c0a5869d016634cc27684e709ea1ae43608249065627d445c8c8917ea217c06781ff149a197412a8a1a819f017c0978abd11f901ee698869d016634cc124834900ba29a409f895d03fe0abc32e81530c0a26ba03bcbf510be175a039cd3104922eb2026cd310656097c02681c50d922ab2026cd310356010419d832b00e601dc35d86c3009a1b0c35d8d3104be1a744a586f70676039c07082fd025234c434e80b3054e223c4c889e7059e01f403d838b019e1f0c357844d16b6206469a8a970ef217dc4a240cf8f8e01b4622829f1912049c08c80fb0f8608ec4f78d350dfa20ac41688fe80f7049c094869d016612dc03d8a85019d013630c849d037e070c02685311a662a12026cd310356105434e833b04be02cc15386f7129626443e380df00da2e540ad829f032a014c291819b027e14640a8804d006634fc53d85f31522125c28a83fa80ef0cec12f8077139e264207dc3ed0e41033e548862e80e717dc69881ab150e34d40398af900220054698869d155101ce69881ab150e34d419d832b019e01cc69881ab151e2e2c3f9825f06560b3c5288a3d150a22dc6998a9112b207f2067ca75093a070c463841505d5022e698869b0da101de46b8c9c80e734c40d587c3173e1d2c5298d3103561f0c5428d33173e29ec1b0874b059e2a443358af3150e34d412f80410656310c14a85f91882175c0398129024e038453a87dd11122e9c13880cf1a6206ac5438d350f862a146998b9f06c219ac579807301c21f743a582cf14ea0dd40928a9114b601dc31f808b0b99033e24b842500920d9c1c285cd0e12339c67a8de70de9022e2ac839480ef34cc698833b04be2c34153854307d901ce69881ab150e34d43e18a91173e29ec5428d330bf2175c6208295188619ac5778af305da01041b0874b14b60cec12f832b0c32178424e807700e62014024849708561c244e980cf11122e9c07d8d3103562a1c69a866b15e61f0c5cf8a7b150a34cc1b080cf1522125c21985e10bae1d2c52d825f015a022c0518b0d0c7e19142e6851105822c6416a40fb918e0dd4554863f0c8a2392067ca911a62097c34d87dd015a2c3404540778bae0cac04e8de70e1219fc21581e104fd01ce40b8813068d01065428d33019e34c4069833b0082272c0d586ab139e2be454381471a69010669880d3067609243fd87f50656010412487fb065606fc0e188c7139e01cc180841509ed01ce069824903562a1c3358d3514b62d4c33f809900e60a0a020c99f00ee26cc07d818101a62a1c3358d3514b601020c0c53101661a7408e89210d5e296c4138a910fa62a5c16787e2828f143c174411d8286014c09f40fb81a6273c57c8a871a6a01062878040806f0cac01b8f7513ae27345428d3301f626a41f582e303463c0477687fb1a6225ec4cf81bf0386047420a89cf0822231a08ec6cb04a2068c77682e31e021f443aa866b1a6a296c59f867f013201cc14140fb950a00dc7ba88cd1f362edc4e689d712fe0cac08e8f0105c60fac0e38eed04a206dc07d81b7040625d207dc30f01f6103208eca911a6614c402e81b704a2186407380e102fa19ec61e85f7030207fc3188914808334d44dc80990286010408940a99a6a1bcc3d1838304a500de4c081a31dda00dc5428c511a6502560e28308806f26040d18eed05c63c04067809506aa00dc5db8f8f1f0e26040d18eed05c63c04195811d139a02a208ec0d306822ed2054c1a313123bb204ac37f13020b8c7808a851a66273c6984037812a0dfc4c08f9b04223e6469a81a31dda1fa43f787fb0fea0b8c78088ef11f6248c08e81470a6200dc2288b75174a209c5cb8345003e02a43628d31016618cc3d187ab052209ec6a043459f363e6449182111a6a1fec3fa823302120fd434582911a82335c049825113e5051e5428d32806f0b8c780803701522c1469840a98716264201bc32b05c63c040d18eed023a08dc7cd8f99047a08cc05481210a6212e425a8391028e272c0698be5118e1aac1a284cf0d7600dc1b241478242094404d8a4c824334cc542411d8d3a34c204ac37f1302068c77682e31e020d54195844d0daa272c41080d31f0e3e3c5db8f991f362ef45bd8237047a126c28780470aca02540d18eed05c63c0408e814702421a3425d40958226025411987b70d3a34c23dbcb7b177a126c3db838b13211b564c081a31dda0944193437f9302068c7768a871a6a29ec548820480e734d4287807309160dfc36a49a99f0e1db44d44a13932a196a505c7cf120d27a6699852512b9271e18b8b168117116c24b879901160fb23f6c3170f111b6e57e86da817b05dc05e82848ceb126c5e6829e8bab17543d2406d9a6202ac03682a6841333ac10445fb938e27446a04419802e00442b184188acb0c7c35d85fb0ce906362b2818c8fd71fac3f68bdb2155279e14d84151895273e29880b307222d22388c1a30e2126c64d887a8937b0e0c3d449b187062b4a4d7c6b90d8234fa0a0c141015204fa42fcc891172217a4b8c97118ad26a67c78bb692e72e1c3e48a1292972c5469843bf877e0db21bdc0210036))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3234bcb6715211a4669880190d99076e1fa81db05591a3e5728cbc8d1b115427f87968ceb34c47eb85df1915199e33d8a6a8bd31d443c645358bbe17a2201cfdf0bbe2e0a11bcd2f1a62029c33342338702100a113c33f054d04967cc8f9b046e04941194055844e015403c444ba122112a25ec05f0a6912de25b8dc50979199e581813c875b424c1d64663882a1222050c5e71859027e050809f03e518be12386368ae303b44d18a5d0d89155e1878d93061513d6877836280df1a6403744ed834626a47ba447f87361a8c2988b90889f3e1c27a442b8f1a13b420dcbdb214d0c461a3829a85230c5c2b8423b9a5e02cc1ae40d58d920352108ca0f0cb9035612f80d4838334bc02c83a081ab0ee406a862f1276008c18882910026005c2ab81d710e22ea44478c89117208ec31c869d0f9e07044e483930d5234bc1378210838324ec69a8ae51172008c46c8bd3062e113c0e08923123a28243548d2f001210146718969070611fc5b1431186220354317893b00461f3c44f89ab187e016469743118bce0b2a148c5530d3a313a0a3c42b0521035653d8243004603540e283170621035631c8d350c5e198c19c82db05e6322406a82f305b617942b880f30f82254454b40d581aa03cc3e08951152d035620d87cf0e3e2a4433d86950f9e2e1c2f2817d03de012455888d913ea090c17f81470e7a292c13f80d510221c3c04e81a7136a2402331cd2f0046113e0e287ec826702c422781328ca325e41fe464b88560df41fe426384c62eec3d442998d3a0a62322ca7506b910a602984288c73097c0f046338d92154c2ee45219a6610b429084268c5f09245d6443785661af421b443d9a6a068435641a383462edc21e8ad50e21188e31184b08c13261431246018d1e1a5c4bc45d1855a220460045c7973608cc4d145739a5e3c044bf87168acb08ac5db45438456268a274c1b709d114d602e88fc84c31a641cd89a081170984045452d882226520c0c41503010e7e02e839e8a471f245654519816e1e546978d310676097c385451586fa305a282c58b1b5e161a27ccd311fae177c7ef891689ef19ec50244f585823e3c21e89a91eea1e4a171c7cb05c5001e20684110fae265400341c78582071a276d0c30c95139e86186628527430c14944cfa182198a254caa50fd511a655290ac88a32a8c3f5444b954642b21acc3591f9d002e1ac800a81af035c7e6441181ae3f3a206c0d7001503b607687a487d703b47e541a383461d320eac1a307d504ae09581d487f725dc69940f3915203ca08ac8c702290106006804087bb005457d41fb83f634d21e7c4b318790f160b58934871b228c4f289c5138104b6133812c870b34c4059840686ff1f5436d437b876a1bba189c44d06250dd6282873e86cb117c35743558ab630321a3c3bb10d90d162a683dc86872b7c37f415b8022056a19bc50d0ac90bae1c5837a85d309141e242959f1e0a545db42e38fae0b8a04ac31d0129001e32d800685c7284c00342358a6208d216acd311fae177c3ec42c185c60faa151cd311fae177c3ba429597622ef4494860885230df43a041f5889607d2144c93712722a5a118c94f152d08be62a822f046231e2015c02b16fe07b2080c1010e6d09ee10b892c84e7028c14f40c3813a030a0d4c4a9111224140d48a888383179c0e085dc84db092448c42538ab627c2064c015001a0324151402198ca1d6a00dc021003508f6697805d051101b6036829e81fb0e2c07e84b684772414481805f187d08d66988d2f01660cec4a589c2842334c419d8a01054d080e572841e8127007c00c83190cba024c1218756840334bc069833b12dd07f622f848883e3225442683a883c31b2434f419b8cf615341248a76832b0ea46528bdb1071060633d88ea82d30a6c01f8ac6825b005400986cb0259056e00a837703a5052e5c985c68253308c3d6411591ea05a414d40f3929e27d429640cf929a201203dc26d1a6501de07082ea80eb0274046880280e70adc698404da2062d2c882404191ea1dc201bc5a10e1500ce02689cb1a620924195803305622932019ca8500823bb40d1804d139a37d44e58fd7006e34c45e583eb01ae3f3c4ca83cf00f6002c3eb8369025201dc86c8d35065600cc4fa88b900e634cc2988d310d3a09241c683b901661adc35f85d11912033c21083ed085e10b4079865500d20cdc59e40339a6200cc03a8d3104921b2c1808b870cf605f4502827f14de027440c85f7128903ee84f8d330ea21fc203ac249155500ce6998d31139e03ec5ec918521de34cc2988d310d3a02cc12491ad0c72194425c8b9501be299c8b3829f022a000c029859f00ea34c4059824914620cec18086910d761b0c09f8523046a00cc42f81f080eb315c03a8aa502964414100866316aa16d4300915702fa15cc01a88bf02b632243b1415b9a66056c54840fb9a621a7405982490676008c153846908ca181c139866680ef34cc69885310d3a0924195844d0dae14d42d4896d17b201dc5484075a30a315c552814b040201d203dca85009a272c0c08d3115222a146998531009a272c124832b147e293427c82b500f603ea0c0ca87173e1abc53d8a911a6a0cac69882490dae02cc34e8d330a62006c69a8d331a62092419586d70cfe1a742d48bd90a6a19d442f85d68037006c1c584c082b7) (q (ReplayFast.packedGroup 6 0xcf463441a5a22e2a2c10c883105aa24b433a8073177a0692104c0f50e6106960e681bc821f2a143f5810f1a621a8c121831702fa2f4c6448a8f10be2a4454684f10cf621f417f8a4b16e2166469a83ed05e62cbc57282471a5e2a8405b89f509a6148c02f8626821f34c41218bd310be0b2c33d869d021e19dc2268860821f34c445c82410fd61aa45e9876510be2a4434e8243062e19ec17f82cb1a6a2b9455081a5222e043c28b41a59a6a2e1c86c8d31230a2a1445c82410fd61aa45e98c890eca217c5488a8f151a13c434e815b062e05f4121867b04fe027452591571dda07547e080d7087226543ab8fc909f20da484491670f9e43bc3e58c25034a274410481bd22ea07345b3841d0ad61194386420983c608240f1804d071d090669887eb1dda07547e080d705c62a144ca865b01f6427c41b87f50f9e22e47c38f750e2205f45e9876510be422427e8a912122139c20d83170cf616841cd850910fa34d45728aa104861fbc17f8a4b222e1c7c1f682410d622c442cd858a8b432f4c33d88b9062e1fac3b28a9110be34c47c38eed1eea1c44542802304860b2c17f85a1222e149434e810f0a2d16860be8d310486292c8b3915707ae22e43b28fd7213e46145458219106209040e680030bae171c69a90d9125a0b522ccc5990b42162a28bcc89117205f422f8c09058e022454b86411611043e0be89f5021e34ba120d15707ae2a2c10c883111721d943a890891a6205f48c28fc122fa145c8bc916b22b613d4120819d0cea3c045de85310676280415247cb867e27d461f8d2f00a6357450082a59a62094434e8a4b0d020a941c58643822e14522e3cfc10e022ef43ea40739f82219c32180730b8d1e4e8ab8d3521b211a4871876b21ee29cc3b88a8b0f2608644d2883122064414433874916aa1f2c1e947f58ea223b222ec24308b9188e52586228fe734bc19d852b038210523f7c39718c6045400983988ae303bc07885708fd734cc542452984a2056c18b89c700ca1b3a271cad9170e2a1c5ba84619a5e1f7c2f040ed9346258c076445d862e328a113cd2f1e0225fc2ea40e39a620cfc4fa8d2f0166038c3488abd158a2e9c3408c59134d07c67e088e70ec6440c882886721ee2d5436290e30cea07c2087cd31016614a44fa833f048603ac18b87eb044e2484340845d08c20df433d8ca30b06138c0874437806e10da3f6c91312011fae697833b01d62bb2304caff0c1115c61cb811485030acc14040ed9dda03b44d1419d9a62177c7eb8fc11dda19d45cd80ed91de03b42b8819d0e0d1f564d18be71735167663588a718b513b607a87308873075427643b386b2265215cc439076500de2ce8036836725e415c81b28ce70df4601443f98220f3a170c67305c1072e3668d31150a072c69943878faa0e1a1ecc21922fa0fa43fe89a514e6456c1ec916b087d072e1a381cb01b21fa41e741cb868e097c19c81ca8fd329fc43847e3811a17f20e5c7bb0396105462e83ce8f0f31ac3c347dd8a6202cc08e4775a30a0fa215ec2bd05710a5e844842b052d0a567eb852d052a1dd23eccaf114b62fc23ebcb8513b22a0a3e9cccf17a62bd443c47d18d162b0a3dbcc6b18e217e436f4793a2ae1eda2e5d1570b95188e2fb8622852f13f414b45cb8f2624c41f487230b960b7a3e5c723086a291a3e3c72305bd0a5e871876b21ee29cc3b88296838f08ac0e3429790522a2c14b47b7a2b6455c3c9893107d21c8c1e985cb8b961eae41887950a12459a3d2d15b0f251e5e427917a87b30f644174795943e20ba3c9ca1f22dd1dc687e91108ed743ec4054763a1f64442206c40d0fb11d5e20687d68e9346b441a4745a35a1d22391d1ad0e451bd600687f6819b29b453280cc8917122c69a469f8d3e34c22a5c7c911890106070804083bf152c0ef43c582ce0f12291cae70a45091e5608d308267091c099408b811634c21bfc94306fd07d61da81f486ab06fc1aa4347801a0d1a234c4690de90fae0d183ea8b2f092433d8a94838f071c5db43e7991222e462d439f8b3e1ff2119c5f704650d8e057839e85ab459c8778363108e165c8ad916b12620fa42e583d30ed60f9c8bc8ad122ea45dc3a283de8017002c16a474d873e34ba366c74d004634c411e89f5133a1b3449c8a968eab28e414d473f868e0f3a15cc2b907d9106e877841a8b571af42d546e78a4a0edc5a8441b90a6106c87d44e7a1de202c3fc90fb09964364215441b899e106c273404d8dce013439f474d9a662a123a2cc3b0b8a173a39fc7b112351cf633d872109611bd684e8d33106e1bd239bc0ab099212e202ac3ed00aa0a7a0f8d093214e07c2390c67b16811bfe1638a9680e73fb40398fea8deb1e343a2842a89eb13d42cb46f39a6a436c2658bde8ddf113424d84b8825331fc63081288db7011c2878381040a1b5e6dc8c02810302044b246d5977a07320cac19521c515967c7856488073f5c2018d308da324ec59043dd9a6a124c395849a802f113400b855907b91b3649b88c110fd1b1e86d878c8d830ea427345e98b322d92245c3810cf22da2047cd350a1e023c2454469906e17a2215d0910855100e56b8402885711a421546bf9a6202cc34e8a148d73011c0248a0a8d6f156c5b744939a6a0e0433c84928d5f2f1c437448b9a6a0e0433c848a8d53008c800469f84be) (ReplayFast.packedGroup 6 0x46147818f870eda229c16480a10e2e19d449690e5021e43641c089f102e109ae7ba84ed0bee1c440ce90d9125a438c087425381ae1d5a087d15722ce1d3c2b08a8b10920f6421a8b430efe043c05441d9804a194c3988d3480eb1b24012cd3100ea18e4012410182020dac14f41c58f1e15120aacd2f00a6055409a4075804a01d43b9414f82fa0e7203ac0250fd601d4128867b03be075c0ec8662820334bc0a78a9a81433c6478b8a5d0e52212c05088f30a0a0df44cd40a194ba281c3428a110e0d01d63f580251a6a04040e28b8715ca229c5e98c8900ea1f0c56d8d31048634d418b83c9067e1d9c2a980a10d9e121c04e8cad04c5091e644882d105620644b9862680eb34c401280751a5d071606a8d30820300942f3817d038a0c5c33d88f70aa602841288a4b020101d6121833b079100966988075049219ec2d38d31048e34bc03a8249004a34d451f8a86848f01d469882490cf6091c2d38d34821f19ec2fb8317021d091e01287eb00ea34c4124867b048e2a1c2958aab08c6156c53a87f2848f01d46988249147d0906075868c844f1534128867b02fa0c5c31141fd896211ac1fd40ed9dda089a071cf871dda3dd438880ec80eb29ec0128d3101c601d469a87eb15e2092433d88a717a632241648a9103fa2e7c3e18a2315c22c3a0fec38104a605c66988d2f0676092434e85310166005c00d868114ea08ea03ac7eb1a62092433d802500ea15341a2846302e22a1c6988d2f067602cc0458a75038221420b8c0751a62092433d81fc80eb1fac01280e3150a2bc44538d3117a633bc6448a8f183e00841648a9102e22a346378bd3170e2bc44e680230f9e0904278838d113a34bc43c833f13ee0cbc660848111be147c22f8a4f0382302442a80750c5d05c61238d31049205c2123ca871a5e34c419d82490cf61a7455080b3129615d455e82a707da305460e8367166210942f8805306161bac62c826b0c85090607987c112a22a5a071cd3102fa038c124834508c60c5c367806518c60452071cd31004a1fac07185f7062e090c52682b70cf6091c33d8317048632246778bd302fa0b5434e824319121b74059833b09c62af412042d59a5e2e7c1de8365151a1404631815b0ab629fc35282c711862a5c176833f0351091e69a810f14f509065988c1481c700943f58af119de2f4c33d8d31151e2a34278824902fa1f3c18b8a4b05fe056c42f82cb09da34d45c38aa1048234c45478bd3151a1a741248a9119de19ec42f8c891812004c16380e3152e189c2e6805f06ce2f72120c51f0abe2cd42e686d9152d082669a8b87039a10d45be8696821f092417f817d14960fb41c08091114a074a012c025021e08243b6867b0fd63f0477684391f923e1c6988fd70bbe09242958fdf08ca057c55d89a306c20792104c67b1f823bb421c8fc91f0e3dd41288711155615646988fd70bbe14ac7ef84651706057c35480ed08ba3c020f2ceed0ae5043e7768fc10872043c3f58025151e30840ee8d350d122a342fc88a71f9234c47eb85df1fbe2e0c80086a9139a13c4612817d062e1f2a0eecb871f823bb421c8fc91a623f5c2ef8fdf170640044e688dd11c60e242338a96821f3e1c7768f750e2200943f58fc108723f245e98d311fae177c7ef8b8302be400435489a301da2fd442f8243062e3e645de8b7b1e022a4419d878903ba1a7432586ea804b009463d80250cf6043c226852b1a61043e6449167004a2a148778fc11dda10e47e481d501ae26543ab810f114e0794012867b08be14ac69841e5a22e436484f91851a6213e434e836901f6137c2cf8bd90f26316c63884fc821f009454290ef1f823bb421c8fc903aa035c4ca8f871eea1c4486c91670cf6427c8c28eed03aa3f0406b87571a6213e434e82490a560da407d84df147e118c2cf8bd90ab6445c3c984fd06a22fd48008bf3021d06f602481ec821f3c040ce40259a6206f401282430625009669887eb021e06f40f282431a6a2b94550839b184217e433d854d0912164439084630cf62a44121817d062e14a408a8a4b004a2f720f2cd3515ca2a844e687cf1a622f4c547885f151a13c457b889d004634bc121833f14020e1411d8436837b1fac77681d51f82035c21c89950eae3f2427c8369150a34c408788a721de46148ab91670eca308484485f91522090426586890486079488b81bd041234c20ded0db037a45d48bb85c3161d09063f58eed03aa3f0406b8439132a1d5c7e484f906d22a140878c2122ce34c469a90d9170e2b94550824121de229c3b2908917a62a346108c6f00422a3c698918522ae1f3c4e684f1184a2bdc1c6869d00460cfc4fb8d2f04861a4411d8735140207340de892108be445a120c2430cf605f447188e1062e09fc04e84e508c2241a104c2430d120c5c13e8b0f09062b820f2c4f30dcd06965bb838b0d0105c62798b6d1912229c46988e311c2230c483833f0ef20794482411b8e521972087c10f1a62090c18b817d18c619ec2a6817110a1043e104810f0fd63bb40ea8fc101ae40041718a85132a196c7c38f750e22461469a90d915ca2a8453d90ef01f6427c41b87f508d21dac8b38d310d06090c7eb8317200205f48ab8fc1211213f40f883d70cf60bfc52581a50d3a0c5c0be8c630bee090c0688c0908be2a4405880ef011213ec08d88c3008a))) (q (ReplayFast.packedGroup 6 0x17ec50b405780ae08ca14bc99903bd04561b08114850f0fe43d3426b90ee0452112c72f0449098e1cd885907da10a414f42578e2622c2118c9510461093612688ba838f071c21c424d845e2692123c571072e2eac18481c3073614941cc406980d234ba114d0ef0996239a113d0ef0de5089641f84330f0908263c1890683fb1df44258802827f29d409f414d9fae3bb478083eb029907ee45a853683ef14c44a5896c83bb1f143e188ca82e334d43968170829f34d41e38783171e28a40a741d99a6a1e0c34e8a26838343bc265832482f71f143e1823c82e3311c3d1414d9fbe25c2096c83b191a34fa08bc77709d503ce4248a4881cb132c2b040e396622ca45ba40d1803234c400f888b1b12302a054c0f314e100960128a84814b090c18b82fb050d0216256872c80cb05d4126879e80a301444f14061863634ca02dc1b7076e016c07880a4804b05c404285f702fa19ec0718d33004a094418b81b7177e318c29c82fb03ee1b3c52580a9053e08a4032806106fa045c2c1814d01ca05ec068812d044a1474161417b950e12e434e8d3082e329ec04285f71a6600940be8251062e06dc5df86cf0c6202740b889cd0bee1ae4698865d1522192a0b8c0251a6629ec698817d0bee0c5c0db863104a21b3c5df867b0ebe1a0c19c81710cba1aec361897909420df445280630151021669a85f7070219ec0be85831a66094418b808514961d4c1dd803f07da125c53d4171855e0c8a0a7c8bd055904be52580bd006a2d344a2410f9a6a113404b84c90919038e69980251a5e14c40718d2f1a66009401783170c32039c054c1b7062e05f42fb8631015103b607380ec81e731645d340e3836e038a076c0e10fd229d2071c67b0bee05f46978023062e094447483610c6209fc03080a9862e05f433d825114fe074c525812f02f61d4c282406f879e00be697834101c20d8a012c025150900ae5d1836511d5009601580250fd60944037815b0bee05f433d8227062e10c4022839b11d611941b288c7152214cc0fc802f084901be012802b0fd6094469785f70cf615340be858b02b60c5c1b086cf0b3216541aa87af00ca0a6a012ca85004a00ac3648c89230a1b2c88b86bb0d86368c33d87eb14f61d448448eed03aa3f0412980d7087226541d58fc9213e1fc405487c302fa17dc18b8bbf04fe095404e80e31a6a43645438b870b3e34c42ef869d1fae13e47ef806f1706057c80080ed13ea0be418088b90166251455e881311f901be844915700dd038e2fb8381114a0212054c0251b4619ec3f58d2f02fa17dc18b815b06c209fc04e80851a6a2e1c05485311a620cec17f80b301c606fc152823b02aa1f7c4a240e38d3a34bc19d829b14ea105411d80888153009453d87eb1a5e0d840428d35170e43646d183170cf605f413f809d0bee3c0c84f875121123bb40ea8fc101ae10e44ca8fc91a623f5c27c85df06760bfc7ef8bb90f1a02a487184fd1706057c80086a901c617543e789cd1e320fc454886b90c960402054d15700560094365911714f6422477681d51f82094c06b899507561fac3a8909f0fe234bc1b0808521b2167c69a874f0ffa29cc56c83170cf6368c0be8a4b0bee1b248c291670ac22a2c10c88310e920b7c39183e922fa0822042c5f70cf60e0433b863a80df139c53990ef213e42245dc916722ae424427e82970836438c8ba9177151643dc61d85c5104a172a034c0e7038100ae542802b0d960092015c0250056043c5928533150e01bc5c38ae504a20c5c2fb817d0c92194c32b863d09da1b0c35d815b18fa31b4034858b0ea602741be829f0152053c02288c703da018426a84ba80df1fac012802b021e03cc8008085114e1b245488b25172e2e942998b8715ca2a1c32486530cae18f403785b307da19f42698c8900be24cc644863d0ca6229c5e985511842164c2fb81fd11be2fbc2c6800319820e0c0fd40f381e61f044a88a96810b00ac3e1810f164a2e945cb8b8715b605c48b3876d150e445c53d90891dda07547e0825301ae26541d587eb0ea2427c3f88f8722ae196c5dc88ed010a1b240124085a30a2a3c6108a8d048e07740f2909109fa139c33a841b14e624b4545882909ea02120b8c5b50f6a27544ef83cc821f34d401286530e610286297825680eb2b841218b0e805734bc03a80a1004a1fac18b85f702fa14c469880b3067600ac0be86490ca6195c31e858b01be2902050c7eb004a01d42fb80a11a6a0e0432989f102e1028669882431a5e0cec05985310c92195c4e789210476055453a8973059e2a5a03ac025152217dc12887eb150a01d469786490ca61c842ba873d07da014c29884d280eb01d4050802517a6322445c82c907ce33bc5788a8f151a19ec329865909e232f40ec8b871a6205f46168731062e29344fd858b06fa09fc30f8a070cba0274001810e83b31cc469a410f84c60ab2050c0250d96009432981d9170e1fac53d87511dda07547e080d708722654800865b211201d4542909f1772009469885df1f923f5c7ef8b8309fa133c3ab83ab08a223b45788251222e46147818d2f1f0e19242ba826b1a5e01d45788251004a19242ba867b222e1fac53d87511dda07547e080d7087226543ab90890756400432d8451150a427c5dc88ed1a62177c7e48fd71fbe2e0c27e84cf03b22e1c6448bd319de) (q (ReplayFast.packedGroup 6 0x259452d8a85213e2dd45cb8ba508ca118c463816d0ea2445c77681d51eea068c208875721de04b48b3897f20023c041a0865b06d203ec0948f751dda07540d1841112fe3c041a087572002196c1b487c3029e34d45c3825f00d61a744b28a5b150a03ec84f816d0ea2445c877812d22ce1e0c86c86350aba1ab48448bb90f1a3f5c0a6835112560f4487b876315160f94414836507a61c8c1c48c91134a110c8818867108e2d54362892d042e06b47c34129a2ae083c0948339061904a67ba90011a6a259452d85f7025211041658a7e82533e1c77681d5034610444bf8f0106821d5c32d83691a6a2e1c54280fb213e2dd45cb8ba5222e459c3c183f5025229ec84441299dda07540d1841112fe3c041a0865b21b234d45dc878d06a229cc12381991156078c4ed89d3079a04a2123c1d5034610441a0865b17721e342da834b105215b41b2892b07a60f4439190f707121d8c510420f8bee34d45c390ef0f0643640c2883f0e3623544a2908913b6274c0bc8bb9079a173c1d441ad86720c320b6cd331509053e3e1806b053104a677681d5034610444bf8f0106821d5c32d836908a228bc539882906ca0f4c391838904322a2c473842b029901ae69a8ccf15ca3dd434e812d22ce097c3c1806b0bee117c69a8ccf15ca1a7412f8783025214940a7845f058e0aea0a7c20f0bee34d4572825f191206140b6883f0e5e053c5c38ba1156a033c1958049035a0bd4123420f928e2e1c5d08a8f07ea1e8c1078b870a4a22ac5588b550656012454984b9097e0bd40588391162d083e15682d306ae2894165820f0d2e03bc0444129950a34ca035c5ed14f62a144a38b870a6634cc1c18a9107ea01ac50781090bee1a5c0948f8706721c12094cd35199e2f4c3c18b87042a2a3c57a868f21de43648008eed034607540038a851a661d4484f87f10a5a196c61a878d06a23f5c53d90890bda2e5c5d2911712fe1c44201892b07a243dc3b18a8b07ca0b4487790d91a661d44844909f20023bb40d18711080624ac1e890f719c634d43c18ccf0f460fd47eb897f02da20fc46a81af019e276c4e981ad0a8e0f34094882922ae188410c8a33071214f41528b5722f2136c493829f0886252c4238f0104f50b46380881b105226946488389054a45e4493838522ae0f7c0fd8847152e24b4191880d042d091e18388bf048d0aee2fb82cb041d091e1ec88c306722402096c12d048e34d414c8a86848f04b469a823f999e2f4c29d8879127e2a5a096c7c30d36097c69a8783025a08fc4eb839f170e2ad456d854d0882107c2bd83f5102a204401482ac847f097c09684190d3634d411f839b06b62e1c542854d12ca096c3348441083e15ec23284b3129214cc46383e9007630c4290866e847f34cc542412d9a6a2b9409684af13ae2a146998aa1047e34cc1cd869b08be12d405b8323152d08fe2f68a97156a203c191412d9a6a333c5728bd30f060f541cd8aa10b222a4409681fb1a6a2b941ea8aa10736333c644823f03f634d45728aa107361a6c22f84b5016e2a3c16a8323053908fe54b86fd150a251c4a18323174a2e5c41182e30706255c05b881f101e00ec6098ce3079224f455a803111fe276c281891f07f104b62a685f704b60f3c15d803f050e08fc1cd859104b60f3c0e1854d06b61a6c12f845f12be091c2b8894109a20c7c0968a8507d108fe53d85ed128e2e843258697172e2a3411f83a70c522bd4519829f197a14f416884db19c62d5a1fcc7b10c590f565428d3286b718541ad412b87aa3f5c69881c7080604ac80086cd1f0d0fae4fa8baf11090d6e19e835a87d334cc301842f084d0f6619f89f511850f26698825f067227e21cfc9d70f690e3e493917906c5089e26589a5124e43bc86d822708d2211c3cb8229103a08641b1c831072e0d8a1b5c6c107a202f4072838e85ff336c17f436386d60d8c16f42a586c60dac1e940bd89960e7a01ac5f70cf605f405e803514960a9414f435f8a720d7a1d4ca2f14e61e341d443c788961b044958a85213d0e3e5398a8b071d0ef6648883106ca0b7c391863507110e7641488e706ca2a2c1ce82de871f08643ca838f07121f1a1d4c82911ce0d9454583d3073b08641c48722836700740c381b2844b1c641124399889e0b042b24397a2fe1dd21c7d17d0e890e268be8774870b45748b5436ba30a1eca1b2d1850e910d8e8c2871485270a4c3b543518b3e1daa1a7c8ed0ff10d1614987fc86830fac3a34335875243920fbc1f71a6104060808d2e850f153c14342b7856e34ba0eec7cf03b909063658240865f22e43c54295852a34c2194c5430ba9004e00986f484b7096c5d5432598de1f5a191c9430a95010600a804086370d842fb86b705350c2e1b088c711250bfe5c68c670f210bee1c086790bee1adc1b083f283231a6c298839b0166252c26040c18322185c0604285862a0cd20bbc25516b205dc142407788b601da079c92d01e50be669a8cdf069d0bce5468d3505c61c0c58f83ee85c72a3c69a8b87152e1de421e42d59a6a337c5718b9884c309841b083ce82a7195c5428b951a65032e698825f06761a6c64d85ad175604542d88a75015a08dc09e8407053e054c0658ca0856f34c419d869b016624bc03482b68587097c19d88c311ae2eac53a84b306510ade51a8414854b0df45e142339172) (ReplayFast.packedGroup 6 0x1a742988d3519be1e0c356894907ea1bec507810901720f44495811b025502e687790f7017243bc87b8763151614c4507826322ce0ef44d2873b0bee2d9a05cc76311f102b60148d2f1a620cec46b825f00da0d8469a85310d3a02cc0568ad90406020c4f340ad805234bc698806d1a6a1e0c12f81dd0676235c0d58b870d5a2dd458f89cf061501b66998a84809b1e943d58365009a0b7a000cd35005234bc6448ae5029e2e1c3f380ad150a2a3c698816d06761b0c35d86490c7a195c32986fb0002273c0a98b05154202cc036836706ba1504070831a815b053c69a8ae5199e00a469787830fce1e8c1fa8a85151e34c40b686c30d76192431e86570ca61bec0008a1d13fa01b2000cd2f1a620cec12f8d3515ca1f9c0c78bd319121e0c67787d300020be4109831b193602b405c8abd01963052036c6570c9234bc698833b04be2b94550894b15222a3450787d300d905b669a8d3106761e0c5728ccf11ae08543e989cf0615053e6998a84805300a4698413f98b62a3c2f1406b8d4220ca026c72307120e5c2849167124d00a66448d3504be01ac36587c3170e1a7402688b104ae00a45738ae311c60f0a014cd35170e1f0c56d878314c20c945428a6f174a20544088a91027e067c014413f9a6a1e0c5308819102220544208843073e229c6998c890dc2076c2f5868b199e335c623851b11be008422b89090f5a2f6419c8abd086619942538b46809b01ac36587c31a6a2a146998a8719120134441814f15ce2b8c176816d067602cc29889cf027e34d40a7816d15ca00ca0b6c06b0d9634d40a78ae315ce0bb452d8ae5009a17dc0c281990b6a220c543869d170e2a14877911714f61aec361825f12fe1e0c0c490d9213e34cc3a8908920023bb40ea8f75034610443ab83db0fe23c041a0865b17721e341a8832b02da2a2c1f2819b152e2564357419ba2ae1e541b282df0e460e2410c819b22cd06260be831709ee0b2c4cb8a7f05fa0bc4058860704ea0a9a0a7c06b0d961f0c69a8a85150e29ec6448a6f1522053c40c8ab5035a0624019414f80d61b2c69a8b870f862a345478a6f172e2e94800804d05a6067c0cc8185150e29ec35d86c30f06053c0d7832b062a2bac55a83a510821c94393853d0d4e0e9c31087a919ae311c5ab82dd18ed06be69a806b0d962a1c87790d9150a427c699875114f642248008eed03aa3dd40d184110eae0f6c3f8897f1e020d0432d8bb90f1a0d4488b804d030a0b4c0a7915714e62a440c48aa10bee06642da86bb0d8605b4545879506ca0b7c39183890432459c1cd825b0b220b2c1e7416d8bee34d4473822f103601140be81ec829f34d454390ef21b22e1c542909f1a661d4453d90891dda07547ba81a308221d5c1ed87f112fe3c041a0865b17721e341a88a91154217dc88b878319be1ab44a4814d0df61a5c4958a0f0a06206c1e8829f0dd2239c87b80ab0cae2a2c4d2893d07ca459c1de404d80d61b2c3e18d35150a34cc543869d21de29ec88b86bb0d86097c6449001009a2b9452d8ae715c60bb40a7833b016614c44e78abd027e00ca0a7d09f1a661d448448eed03aa3dd40d184110eae0f6c3f88d35170e1f0c4bf878321b23c041a0865b17721e341a8814f1a6a1f0c64487831782337c4198a9717da2fec44486af0de2256455a86e1043a066c60d414fa2ae29cc0cd9167029e0cac46a888703c616d41ce414f8bee436469a814f03c608bc2e7883f02f206f4067414f9dda07547ba81a308221d5c1ed87f112fe0d0432d8bb90f1a0d4453988e715160864418836505be1c8c1c4839722ea45dc49385c318722694370810921ee033c1e88049125615b44348f86809b01ac36587c31a6a2a145438a7b191229bc548804d10322ad40d681890065013669a806b0d962e1c3e18a91150a427c699875114f642248008eed03aa3dd40d184110eae0f6c3f88a8721de445c4bf878321b23c041a0865b17721e341a8814f22ae29cc0c4820f00d634d43658a7b150e1f0c5c38a851522053c0c490ef21b2427c69987512112400477681d51eea068c208875707b61fc44bf8f010682196c5dc878d06a2445c8ab8a7314de2e5c5d285f70d761b0c3c1832b13b6274c1e6816d22ce20a41b282df0e460e2410c8a8b11ce078c026822f0b9e20fc39781af0eba05e40de420f91aa221c0f185b511ce2a2c3ca836505be1c8c1c4821902da459a09fcab5108a206440b86fd097a0b3c09f41ad9a6a1f0c5378827170e2a3454787830d421b8c1918032831334cc69a8aa10bee2e1c3c18ccf174218f432b86530f461bec5b380bf0dd2283c1e0416d9a6a2a842fb839b04b6164416583ce829f34d403586cb150e43bc86c87c3170e2a1484f8d330ea229ec84490011dda07547ba81a308221d5c1ed87f112fe3c041a0865b17721e341a88a91154217dc34e91170f062f0466f86a10d5a25241fa8a63029a1bec5b386e1128a24ac507817907a2173c14f90f711ce0f844d280ab09b60f9449e84b922ce195c1de412d8aa237843b4406b80d634d411f8299150d04a65938b2d165615140c486e080d701ac4eb88a70d3a322469a87c30412238c62d8bd917a6137a035c69d04be34d43c187c300d6053c5c389650bee296c231846516ea231c09485e1192a2fcc40c807d128904a63e1814f1a6a2e1c12f806b0d3a)))) (q (q (ReplayFast.packedGroup 6 0x2a441678889116a07ec49f846d07e617dc0bf848b0bae0e045b980a88067004c5cf80010f862bc45118a8f0a7629ec677823f17a634c412f8c89015a294454888b503f624fc23685f7047205fc3728b730ca6019c1ec81a88027004c0008d311a5e02cc12f833b0d3a1bdc2268a851a6614c44e781f7008a014c1ae813501c229d402588c700fa17dc0f9401381d61d443e18001099643bc7c38eed1eea1c4480081d5087214b432d80071a62097c19b844d0d3a1cdc04186cb0d8603bc04f847f016626fc34f81f7006614c41b08a1d22ce0fb45de804500a627bc2018079095204644228151156a048c86d85f3145e03ec5d9809d00262aa207dd117099643bc8448671078e104c11480fa813f03bc041800101d625fc7ba90011e02053404f8a7a81f7427c545892b07ca0f4487b89a500db0ef4036409f9dda075421c80070a5a196c25486cb222e1b0c2268d310d3a1cdc19b825f0ea225fc26590ef1eea3e1c7eb908908960f1c1a7822915160f94404868700b6459c2ad803f016212e42628125042e0eb404f9157009a269487b8335125a2a1204fd117077a269487b80fb066900fe2fb83811552231c259803f114a192c2eb842d085e0fb45f4809f05b21bb207dc92d150903be53d80eb0002020c32985f701de17dc1c081f51a621a7412f82c7064603c44638697016e05bc37740ef952e22d40fd893f09c211b2041c001089a34c444c8001089a34c4075869d0e6e097c077833b0bc2235c05989cf0d3e07dc50e80b9024e0464463808307da011403c8aad0cda079c53d847b08ea0fda077ca7b1a62097c000831322ce1a74226886301de445c8008eed03aa10e4003852d0cb62a1407d80eb0ea243bc265909f12fe3dd40a68837069e3c0439b8f871fae42241e3892b04522a2c1f280f1021207ec54b4109a2ae086408485f7070234c434e844d066e097c5728a9715222a8445a893f08da19c40bf8a7117c216e42df8331067a187441d4109a1b60f4487b89a5044e249c4968363042e1b548bc40f180b617dc1c08d310d3a113419b825f058e0c8c1e788c70d2e02dc01f88a50dde12e404f842d085e131c41d870a81df34c434e8001089a03ac12f86e701e203bc43040eb9a662a12056cd2f107a0712040c3ad032901b68ab804c80b71564231837a80ab153406085aa805f00bc29883611a620f8c45686f7047a1a74059888f13ce322461385f080930d1459d82928053097c19c86cb076e06dc02d85f7118622bc5e8808101de0c7c0f5860110e60ff2000c06d015a000453d80291a6203ac69a8b8717aa2f5c38182570bc60b1c6218a91116201243c18a6115b2055c5c98b9d0a662f64697833b150a34cc19289d7114e32242fb88db11a2192c0848cd702a60b4c4418055185e1e6c3d689530866058c0d38b1d137901566978d350f0605c4305820d097a24140dd805482a734d45c38a91116201242fb864b11a234bc1b089d70f062354530833b1b462b64238808b0f5205e40b9838305361a5c0d3829f014e2acc0dd8a5700be102c481836d0c8e2af2084cd35170e2b644a48c7281d734d40008c89151a229c62d80291a5e34c419d8a851a66275c47188d304121f143818889015f34bc059874d0f420e82056c251015a01b469a8ad9170e34c40578bd917ae2f5438181d916e902be6988d350002229c64480af18b5022e0458d34815f2e1c0ee88e3116102b60148d2f01d61784698408b88e611c44d8406d815a368c0148109005234bc69880b306763f5c00080ad14f64224365911700da1e1c8ab8d35170e43bc4eb878321b2400477681d5058e1f24573897311aa0e8c699909f0ea201a40aa83cf10361c0415f83e3011610347c389a922ce0f6c1ac82950fe2196c5178bb9015d04266978d31067602cc5428a971a660b3c4e7806914ea10541e7816d0c6d02be539878d073902b601480011a5e01b4698825f06761a740598965054e118c232826f1576003c0e4406d8f0e34d45c38783199e12bc5728a7b128e2a3c1fa8a8d152e0e9c57a87030db228cc50683530f3900062fb8d35005234bc000806d170e0d8408480ad02a602bc19d8d30815f02bc69a8ad90f060b3c2ad817302ae2c7c4d88ac2815f10541e780e1015e1e640b641539a6a2b643c181531186235c3e280eb14fe2dd452a8b1f0fa105b6698869d04ea0a9a0abc6cb0b7a29ba0a9c33b1a6104261328267079d02b603680291a5e02b40008eed1eea068c80081d51a6214b400381ab0cb605b42fb8d2f0a6234c419d80b30d3a097c4a58153029e459c35d86c3222e43bc8ab8f751e064364542909f01f628bc5398109211229ea084c75117721e3487787511dda239c5458219009a1eac4d2836521ee0b7c1e8872312560e248ba91770b761b4c2e08c3902ae0424095416d9a6200a4697806d139e0cec46b830a82a744148818be30e7613641ae804505cd053e69880b3067628d4130411ba1ee1d8c54585f7049a0ef205cc9cf17e502b6698825f1a6a337c03680291a5e32243c186f7111e02b45618b45056e28b2056c0011a62097c0148d2f06761a7405982a7129601b42988d35035602b45428a91151e29ec88b8b871e0640044e780b915d2068404d80df059e191414f40b9a1b21d448448eed1eea068c0ea852d0cb6427c5dc878d000e114487783511a62) (q (ReplayFast.packedGroup 6 0x1ffc444895b094501462fb87c3173e0e045ec8bd7084600cc0f486d701f501363c380419a62004c02680830026012c000804d00820142041c1b70672020a04bcbc1191222245298bed174d020e250815b01d901461b08d31036a17dc0db825f0672016c059824b0a62025c53a857900a101066988029002606d4000804b009a0d842fb8679070200fc365804100dd01de69880a714fa29a2026c04d22ae00046988029007e1b2c697804b070219e42fb80410106459c84490011dda07547ba81a30a5a196c54390db002608ac1e5840308961f0c5cf800708a2445c3a880ad150a427c495836b021e10d2026c0011a6200a401f86cb1a5e012c1c086790bee010400986cb1a5e020c5e080dd150e1f0c5cf83810d761b0c12f844d049604a42bc856f14462a44249825d07ba131c0d94041950e1f0c5cf8af10cae194c5478a2315222a3457a8b210dbd00fe0098d3106720c32014ca7b20023bb40ea8013007e0134067897f0002010478081c70a5a196c698817b0ea2275c8448a85213e2ee405180771912229c01480cb222e316c54588e30452082436340778146400477681d5002600fc02680cf12fe00040208f01038e001c844852d0cb611443a890ef099634c4542909f17720d3c226869d0e6e0e0401480cb0bee202488b91670ec232242ce9157152208645b38831039a01da051c013000200fc02680cf070217dc5e98c21151e31bc63280bc809b34cc542403f8026028c3a8804d222e400477681d51eea068c296865b0456422400080cf12fe0104780812b007e2a2c1e38228807f400477681d51eea068c00390890a5a196c22880a30ea243bc00084cb002608ac067897f00823c04095844b069e013488b80eb0ec21134698869d0e6e0cdc12f8751222e422426590ef06722a1484f892b00b625940da88090d86459c01f806d0162111c4d284b9030e43dc24d83d10e5611e486d4041866e34c434e844d04be06dc4e783e306c2039450e8a7501720a6c02284310986131c14286c3008234fc23e84770f7903ae00084cb009a445c87790890026028c0678a85213e3bb4115897f1eea3c04095892b0ea203ac86d83d121ee269480081d50346001c296865b08a22ee41a78761089a34c434e8737036e0ce41c081b50bee03c402a916719222a4454b8b6703f607348ab838e81d7033c2268d310d3a1cdc5928961044606dc2fb88ba819f34c4697823d139e0f8c53a40a39a662a1203bc36507121c8c16f404d9a6213a4009ca7b000234c406580128073028c62c40138002004c0758039114e2a146978d3319122a4416483610bae025a01ccd310002032c02683b10ea21f0c07590011dda075421c80070a5a196c84484510002004c3c383810cf234c412f915713ae229c3b68c891f0e316c01082c9150a2a4484f8bb9007231bc3e18b9f13ae229c64484ff10ae288c3a588ab0fb222242f78ba7119e242c61980cf0666087a01cc4010e3a00e4216822504121c0486d80ef222e042436186bb01e6459c1b5892b0806079403b815b063504262d38d3081f717dc43281e9084500ce27f803281e734c412f869b0bd22d9435e85af066206c2077ca9116be115459140eb8002004c1c0804d0cf234c412f89d7114e32245e984af150a33bc5788a8f18b600841648a971a662a445468c6f0a761ddc3e4894306461f4c69780ff197a02dc19d8cc301d614cc4868b9d0902182c1068801027503ae511840100722b84075864f0d0103ae3db848b0c9a1a7c1f6404d8026229c6448d310002013463880cb18b502f63e18a8d1522275c25784dd15ea2a5c3bb80ff1086210405e404d800217dc5488a851a66175c075908920023bb40ea84390a5a196c00988a7000234c405480cb150a427c5dc8c891a66316c4698381000e11443b68f870bde01344448403152e0794163836103a501363e180a90bee0e048ab84cb21de275c4538c89151e2a1462d802115222a34699909f18de238c4698751125608241a786c121b608a41e883d7038243dc2f78889053a1ddc08b80ff10f62e045af8b5d222e26940268af5017903ae69780e59a62097c226869d03ed032e5ec8bd304be092a05ec5db0a220d32054cc8917821672009ca7b002500ce42b874a80272a440198d2f0096000400983610bee175c04b409f84be2fc422c845b0229012e6998a84802700cc697800100262a14699809f05f6012c1b08a8f19de2f4c33c85f7070232245488a8d0bae1f4c05486530e6102a635b8d310676097c46b8bf314fe0dcc1ca80bf053e30540538a7d0555027e59081fb12862a5a025cd311a5e2a1469980010cf217dc1c083370586153422c811513c21b0c16380cb03f62a5a019ca7b15220004019804b076217dc1b085d7012f34c412f844d0d3a02cc298894b1552006c0708272806334c412f86f70a620e6c0c885a50061012e0198013173e1f0c4bf8d311eea400477681d5087214b432d80070002053405684a9009602a47808f871fae34c47768217177a0d2c3628005012e0c5c04f40a994f62a1c86d911707624224215808322ce0eb40ca80bd01ca2a2c1f28a8721b6445c54280f300d9027e0be85968107097c5f887d908b2096c22d866b0966215c135404b800200cc2248d308067004c1d88b9f0f8632240008bd3047e29ec578853b151e288c019836114a2) (ReplayFast.packedGroup 6 0x7540008fc101ae0a8c800865b1a62177c7eb801b06720c3402688c9170610ac18b8249036e0c3c3e284e9222e08ac12983ab08a234d46978039150e2a1433a90ef1a660204496869d06a21d4487b884701a200d43b1881d07ca00a402a9166805334c400d83391a661b0c35d800104921a740688029036e0c5c036871f0c7a2a445a387430bee05f41c586310cb900e600080251dda00e41e5404d8002009477681a3007302a47ba4033876e006c6988001004a2f0463583390a7e27a2018cd31049228fa00dca7b00021fac0188033004a2a445e0885f0bae00e40268a8d150a006a026cd3104921a7405985310676069201cc0391a6200c401987eb1a5e00040128bc110be2a4402682490d3a0144226869d000200945488bc1151a2a3c42f87cf0cfe09243298af703ea0cac18186c30d7601d4587813302ee36b44b088a5180e288a028c5a90ade0baa026c67f04922c3a025cb9d026d00e66988033000200943c380f50f9900d684f90ef211234c42ef8fd71706174c01c4033800200c40128033100e1f3c01a8031006634d40008025151e2a340388b8715b222e469882c500d6025c50140359a6a0fbc5c38ad9191200040128bc101c60bcc58f8b33111204c2019cd31049200c43f58035000219ec01288b9152234d45c38bc110be2a143c3869d049200cc0008025100e2fdc5e0885f0f0e1a7469a8b6b0596012a019c033155625942bb8a5b16ce10140358aa1141e030a01ac001004a201c5fe817d1a6a2e1c5e08a8f062e0c043678589013a282c35089b3078a0682019c001004a201c6338d35170e2f0445c8207151a2a3c3e7823115ca332c56685ed19c633ac119826905c617645fc83c48063000401287871522000469882430fd60c5c0268a7b150a2a342fb817d00661a2413e85d7161e0a04048807508de00c2019c00102fa0c5c2fb896704861fac0128bc11a6a2e1c56c8a4d0cf61b3c15982b1013a0fb403588bf116a0bb401a82910e060b1c06e829f025e29fc1be8d2f080a16146264031870200040be83170bee259c64487eb004a2f0407a8bc30b1e0dc45d3829b111e0d5200dcd3100022d4c18b87eb048619fc0cb8337067632240128bc10dee02cc29880310d3a223c00d82a7184e1c2458780530bf2168c2f98421084a294c197815d093e1c0c019854915fd0136000817d0bee0c5c5488d3104861fac02683810d122d4c13e8aaf032e29ec12e8b0f0a1a141c237847705d60e2c2db80a115fd01365488a85009a0004698802514f634d40be83170bee259c3f58b6b051e1a74665804a809b445c0008fd720023e1c7768f750e2234d486c8a7b21de1fac3a890891a62177c7e0843911922e0c84f892b07a243dc01c81d501ae0a8c48b825306d212a4215835103e22a2c3b0831704862934367805100c634d453d87eb0099018e0a7806680a3000418b8d3104861b3c52690ef0bbe3bb40ea8fc101ae0a8c7eb84391192245c129836920022e0c2548a7b211210ac1a88f871eea1c4484f81f115161d843f5875112560f4487b817d0bee259c780819d125a211c221804d00da459c12d8180807343bc01c404d970e17dc000802515ca332c55084870d2e00ec108404b8a4a2e1c18b8243149a1b2c22f86cf18120ac424380630d2e022201cc9a5088601cc52c4001800222e40008039126e24e454b40399a6201dc02680010046012c53d825f00d217dc644899d1a5e0d84028838105f6020c5eb83c5111205fc548842316e629c42eb8038810701a40258001133a34bc026805105f619e41c083611396309419f80230f9e29ec2fb806f017e2a4454b80a3058e1ddc36f831b01fe00cc1b98533020101460258001133a34bc1b089cb184a27944fb8c89067e013401187cf14f617dc69a8783170e2b6446a814b1522028c169817908e6022c6238bd90a9a01bc028875a80ef00046988077126e24e454b4077809a00045428d3300ee00043e789cb131901de69782411a6a22cc14c406f8dfe29fa034c00111720004034893712722a5a034c001150a34cc02689cb1a62097c03486d1184a01bc03b809f0105028e2fb87cf13961e0c5c38ab50d720fc4325810081072f0400087cf009a272c644852707ce2a3c51e8a9717fa2fb45fb877711e211145d380b7153101de00089cb05fe2f043e7804d1a6a1e0c5c38ad9156a337c1f786a10f4608345ce875b0e5901be034804d150a34cc1208d350f062e1c56c806a80d3000407b8d2e808b10c4022815880cf459c036403994fe00e45d3405184e222245d3404d800201345c380010d9a34c434e87cf1396097c45c8c8915222a145478a8d1a662ebc011899d184a34bc19f8c3f0a6202cc4a5823b02722af411b805f053e07f4481800501fa283c06f890b14b600ea026cd351a6222e44e58a85151e2a346998baf004626746128d2f067e14c411d80e480830f94036403f94fe12cc1f9837880270cec034400194f60104025801300020132014cd3107da061c15e82a8800300042268001002600a4025803f0d9601045428a870cf20e04698825f0d3a1bdc059894b0a62006c03b821b053e2a44492404d9a620ce41f1806900dd0106000802900960104697804d00a201342fb8013036e34bc014803f0d962a1c3e18b9f0082275c698833900020c844718a9109421cc403388570066))) (q (q (ReplayFast.packedGroup 6 0x34c45428d3314f634bc19d8023000a1a6c16387b9008901460038a45152e001c6988d2f067634d401b8a851a66080401180050d36097c16387b9016e146439c813d0d3e0a84259814300c1011625980b7028e04f434f8452806f00140038037151e014460885f7008901463ed83eb151900de0028d3104be34bc19d80b3004200dc6988051000e015c6998a8480432a140108d3280a30014698825f0d92121420c846513322a140ef8d32800b001c45c80051a5e27d45468a8f175e21fa025c25f06021dba002cd35000a2a1c6988007150a34cc100833b0046097c34e85310476252c53d829f008317dc0a38a90800b34c419d8007000a2a146998023191222e412f869d0a6202cc55e802113ea12f40a08a91008100866088012800b001c45c8d35064a0144011800517b22a7c2a9885f151e00845488a8d0fc22a5c1f581a10ab601bc5d787b9037234bc009803d00b2227c1c6804b018a2c4c299828719ae1cca002c0071392018c02a800700a234c4002805680c734bc3ed898d126e24e454b4005800e072c698825f13920144011833b1a6a014c10088b900c626ec4db804b064a322434e85310166252c4b5823b157a0a9c0a4829f00be02bc0028551121e244404282ad13261e041a18b39166e04fc6218c1480c7322445c869d016625ac55e84bc80af1e1c4e480570fb6263414440578676008c29880b3023a1a7412f894b0dee0804009829f00fa03f4369867b0b0d0156028800701aa34c2029c7db131a262c49b8a8f14a101466998a8480830cec29880b312962af408e84bd135900fe28985f50d760b8201dc1bf0075001e0038a7b040a2a4200bc983152100362fb8047063a304433c83810a1e113400b808f118e12cc44d80bb00ad001e69a800d150e001c69a800d0ee634bc069831d1a620cec24e88bf15b2337c4198bfb1485006e0698062801b34d40038cdf150a34cc00687730f0e001a006cd311822019c35d86c300b617dc023831d0d3a097c5e08a7b001a070c03482f1118e298c54884150bfa2f940588bfb013a0a9c25c86f1016a13541f681ed0b021d02006cc1100ce1aec361805b0d6a17dc023831d04be07bc05d830f0b0215fc2bc833112fa0eec08f88a50ca2103c20583ed0156135c25b40079a6a001c543831d1a621a7412f8d2f01a60cec4a5849d037e070c0068d2f01660cec069804700b6080409e8a7b0bfa0fb422981050ce500366998a84800f34c40298319039601445428d3300b6001c06c806a800f32240e587731a6a34c4028804120022a14699803f1e023e1c22790d921de1b0c35d909f0ea20b0400387f10036265432d8a7b22ae445c8448bb90f1a0d44539805b00aa239c5458a91114e097c036825b030200340e1811f0d5625d402f833f0fd901b64eb87c3114e459c096821910620d9416f8723071245d48bb8c390dc2198447188d118b630142f7405398220c742fb8a851a66016c34a82cb00a5019e34e825f12ca118c0334055845e0152020c3191a621a7412f896508c611940e5804100d7017435a403f9a621a7412f833b0166252c2988049054e0474232803e80d334c412f82f1088e231a033c6b50081018e19d87dc80bb229c02385f7118e05cc1aa81f9111e322448985ee80ab25d40df81c300a71f8c4634051807234cc54240399a621a7412f8d2f129602cc19d86f701a614c401c813d0026114c2ad807f00fa1b4c3068504802734bc698869d04be004c20a8038809b119442e404981a60cec4e786aa808b094416581808083097c34e83af08ca259201fc0df059900ee1aa8173111e07e44898904807334bc06982351a5d00d612f8639192e092a018caf513d900be697801301a60cec52f89cf092a263c08185fc80532664184402580021b240008553004a34d43e68d30804b09445428d331a6200042a9867b0a0211941dc8bad15ca2e1c02d899901d22e8401287590b02121c18b827e80370e641ac4001800200943c3802f0052000433f801b1a6206d40be85f70cee0294165843b007d00be6998a84805329ec017801b1a6209242e486bf0d3a00a45428031152100ce54580408063000400d88a11a6634c41a4889707da14c402e8025178228ec0ff8c890c0a186c10586eb09de09e4022402fa1b234d40148a851a661d44844909f00023f047eb804d119234c42ef8eed007234bc4bf8f010652057c49583d103aa035c151891717721e340178a8721de43dc3b8825307561144024911715160f940188d310672006a018cd310002092400d8a8721de445c5428d33004a008c0db82e50d761b0c018800100362a1469980231a620b94124869d01a2225c1f68a870f9e2e1c0128bc115ca332c13b8231164a2a44329865715421a3c5cb807b12ba0ba40198ceb044100ce0b4803b090e18da018c787023600c48b383bb076a06343aa40319a620b9436186bb036e092444b869d01a234cc08d9167031a27e451c835f018205a4252829f0ac60dba017c6cb1a6a00a40008d3104921a7422f8025005e2a3c546807112c900be22f8d311a6a0004012869d00522a14699801b04922a440188ae5006600bc6988339003500be4f4803b0aee1c32014cd3100360ce41248d3509d20c5c0db830f005203840738a851a6634c400082490036009434e83e3016614c40178a8713cd00a686c90891dda) (ReplayFast.packedGroup 6 0x3f04464891700160da484484510ea200c488b800322ce00b4225834f14e62a44542909f12561b04473801d1516269410c90f7002a0f440e690d900860e0428783fe801f009400040099a620cec1288a851a66000434e80b300361a040134005805e34c40008347006a29fc00240079a6200040548a7b00190016438873e8007000418c8a91150a000c69780010066016c33d854d0d32003c232802b14b62a84003801f0736109402c8005021a042c4468a7a800700a4000803300b619ec2a68699001e1194004802b0006296c5508007003e00fc128839b00262a4453d84d30caa0fa402f8c890046010c027888d021a0012011c6bd1a6229ac28a803709321822003c2510d861a4c003401f807e19ec12a801f04b2008a019cd33150900be6998a84805b34c47eb8534805700a40008d3504a20c9a012c025004f2a1453d80411a65009601483190492199a010c3170075001600280208007000c5bc4023800a2a0200fc0050f7d005641480150712007c16f4005800a009200fc0030e4500760018032802b000c1b24013800600aa008c0030ee5003e00187ae800f19a4001c0290006001c0008d3504a20c9a001c003000e00040078a8517a634cc53d8a910022051c64482c88023001c0148d2f00022a14699853101a6004433d8007000209b4698401188a6293c698400f80020c6400440039a62008c00380290002000c18c8a7b0012024c33d826d04a20fb40078a91000e00040148a7b0cf60944008817502220052008c00714f60004014867b06320024049826d07da004435a801d007a009c4c380130bf2307a009c007000629ec54280010052024c33d826d07da00fc0a3829f1476142c0868107150201e415782b5028a004a00ec007000229ec01483190012024c33d826d07da004401a829a801f003c0038001011a007c540400f805a35545488011005e0c6433d800f0ab600740328021051603e43dd402f946e0a6c0278a6b028e17e460f402d802a2a42011cd331509007e00380010632036432f849d051a216a00ac0070052000418c8009012619ec13683ed04a222340218bd3191229ac1648146802728ac41d86c309550046003800106ee18443a0400d86321a546088039001a17dc0e184b3005d002600088bf114e1a52001c0070002000c5428d331a62016c1a380350622073c53f818b00c9000e0038011150a34cc4fa8029000222e418c87db15ca19ec698824904da024c1f68bd30012217c5478c1f15222a340a3874109e208b41c1838106ee000c021888d17120dd45cb803500262fac1c6818311bd004644880079a62009436480070ace15a435a80351332007c0168aa6800f001c0118d35008a1b2400a801108c6184a022c0350d92011c00f40238d921f32003c023000e036406d86c908c6184a003c0d30632094436481d1000d00d606c804c805300140124007800e00a2017c67b000a0114049826d193d001e01a800701b200bc1dc86c901b6036435982ef04a200b40038ab9000a179433d81750f7e18cc03282d7018e02d40b08192806b2a1469940078bca0ee406d80d90d660bbc36485dd14f6001a016c025150a34cc1dc80471a6a19fc16d82f704a200141968b3f0a1e026414180c7089a00d42aa80cd092210c4089802d147605842ff40478062011c55f8d32808f035469840298aae0c140eb86b4803f0c64014401d848a18aa00cc019003a007c1164045863215f42c08377049e105c14d4039801a056c0094037899a0df415c40359a6a19fc226848e806300946288d331509008612789ff0535004e18c88c70d29003633d80c8800b00146288d3315090016002800d006a34d44598013159e0082009c00d000a00dc01a8d351a6222cc01883931a5e004c2ad8056806f003469880d5006100d60068031000a00d444886da806b34c401880d5001900c66998a84805f1b2414b400d800a072c5e9800d152229ec5428a8f151a08146998af51a6a333c57287d3197a00e431f8031001a2a146998a8d151e001453d8a91040a34d43e9805b15ea2b945e98ccf197a18fc01c8d3104a217dc023831d0396322445384af152e0b1c3bd837f070e231c14380b7005e2d3c25c865700ba2772018c03105da0b1c3bd8387016e00da018cd31150a34cc02d8c110d6a00c453d8a91040a34d45728bd3197a18fc2fb814704a2011c6448c1f006a0b1c2328087016218dc54b84b9013a222423682870bde05fc5aa870f0c1d00d602d8c110d6a34c42fb831d087e231c3558be912aa013c32f833f053e017c04d80ab0c4900c63648094805f242c3b385ef067e1be2006c005199a07ec01a802f00622a4453d8a8f152e13741638d310d3a0124697800d0ef60e1c05b8037887e070c023831d0bee1b6c21f814701760a1c06d8955009e197c14f84db0971003601a802f001900c600281fb1642250c54b402f806a072c00281fb199a32245e988a70f0e21d463586c9152e2a3c546825115fa250c01889eb1a6218fc017812d06fe078469a83870ba202dc4878c37163617ba01acd33150900360068d34800f17941dc8377000e10243a0400788c60ddc1df4005800e00146988121006a1b6a002c0071a6a00dc00289cb00a5001600380051a620c74022816502ce05ac167893711122f5c3f2854d009621aa022ca9700a217dc6088d35000e)) (q (ReplayFast.packedGroup 2 0x229c006400394f634c4000867b04da09240048d2f063200641f68005191200ac006812d000600246978031150e00aa001d0ef006a173c001900113ea003c02180071a6219ec124800102fa0442003c88d002e12cc6d780208007001c8ab8a7b1a62000433d826d07da177c0028f8700123c0422783b31fae) (ReplayFast.packedGroup 0 0x11005200046998a84800334c40008a7b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000800004080002000000000080020008020000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000800004080002000000000080020008020000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000800004080002000000000080020008020000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 77, 87, 101, 115, 157, 175, 182, 203, 219, 231, 235, 250] 0x400088008000800004080002000000000080020008020000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

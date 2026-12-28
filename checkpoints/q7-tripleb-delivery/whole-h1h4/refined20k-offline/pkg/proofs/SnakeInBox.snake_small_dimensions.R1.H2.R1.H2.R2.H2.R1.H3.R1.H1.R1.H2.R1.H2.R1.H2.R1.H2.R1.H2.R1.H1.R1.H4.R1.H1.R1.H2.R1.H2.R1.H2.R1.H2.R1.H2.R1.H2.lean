import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c69893)) (.fork (leaf 0x10216d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2744a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f636c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x144858))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe25bd24e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd65a5348)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2b44888d) (leaf 0x139842))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11b806)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4e899) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xee5d5254)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1121ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xcf597242)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10e1dd)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xe75c7250)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b859) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2d459833) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdcdb2362)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x79072)) (.fork (leaf 0x1822844e821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf5de4258)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcb58f240)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe45c1380)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c456831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10c15f) (leaf 0x12581a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xbc5712e0)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x5702e)) (.fork (leaf 0x1822844f891) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf1ddc256)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x10f1ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13225c4a889) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd2d9e33a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12e25449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc3d802fe)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12e8ac)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xde13c1780f)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x120890)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2022043c861) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2544681d) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe35bf37c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c63897)) (.fork (leaf 0x102175) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822c4568a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd85a9248)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xb956b236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x87)) (.fork (leaf 0x14227c4e821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd159b244)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb155b2b4)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10d1fb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134838))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3345688d)) (.fork (leaf 0x1762d459833) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12689c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf85e925a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c436831) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2644b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xcd593242)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1be35c678c7)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5250)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb035e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da394718a5)) (.fork (leaf 0x11218f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11d80a)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x6a054)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf3de0258)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45288d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422644a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd4da2246)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5563234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12a8a4)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb212422809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62dc59833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2744d88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe0dba24c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11f88e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d452825) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x16a25449815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc8589310)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3945a8a5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744681d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe2dbe37a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ea1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x124898)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744680d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8569236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x85)) (.fork (leaf 0x1822844f89d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec39833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x122894)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe7dc8250)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdd5b3364)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea39462865)) (.fork (leaf 0x16224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x14e29451883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf75e725a)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3945686d)) (.fork (leaf 0x10e195) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x121812)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba354668c5)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1288a0)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda1ac32863)) (.fork (leaf 0x1622b448831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762744d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xdb5af24a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d2394718a5)) (.fork (leaf 0x10d18f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbd5732e4)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x5b036)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x102169) (leaf 0x12c828)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722644b889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x123896)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x107151) (leaf 0xb4561234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe05b924c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc4d82302)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef25c)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba35469895)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a2540e815)) (.fork (leaf 0x10d1a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xca58d240)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe3dc037e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b454831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd95ab248)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x19e27c4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x108153) (leaf 0xba56d236)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f899) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023c4748d1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10f1fb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x109147) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x143856))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f23c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10d1ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xce595242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc6250)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d459893) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdc5b1360)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea394718c5)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbf57723a)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x73066)) (.fork (leaf 0x1422744c821) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf4de2258)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd5da4246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb6565234)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f478881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x102a03) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e895) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12781e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xc6d8623e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3d877) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe2dbe24e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x124818)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb7d68236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x14227c4e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10213d) (leaf 0x1422741081d)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1181ef)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x122814)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1121dd)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8d3)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17e2844f81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe75c738c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdd5b324a)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca38c52865)) (.fork (leaf 0x14224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12d82a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1171a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3946686d)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23746689d)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x128820)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x133836))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x20238440861)) (.fork (leaf 0x1e22c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12589a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xbcd722e2)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x5a034)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b45588d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63d479873)) (.fork (leaf 0x1422644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x123816)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x11a804)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2744d895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdfdb836e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4581300)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfadee25c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc9d8c240)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x20220430841) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe3dc024e)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd8daa248)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e639471863)) (.fork (leaf 0x19e2444788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x101153) (leaf 0xb9d6c236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x4e01c)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd1d9c244)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x107147) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdedb624c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15629c51883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x16e27c4c897) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xcdd94242)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1a233c668cb)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5388)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdc5b124a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39471865)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11d88a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x72064)) (.fork (leaf 0x1c22844e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xf45e1258)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd55a3246)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb5d64234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xecdd2254)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2744d81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe0dba372)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc658523e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c69853)) (.fork (leaf 0xe21bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120810)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17a2ec568ab)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe35bf24e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae34c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd7da8248)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb8d6a236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7)) (.fork (leaf 0x1c22844f89d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12b826)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3544a855)) (.fork (leaf 0xe618c29833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xda19416825)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd0d9a244)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x13e26c4781f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12681c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2402803004003004)) (.fork (leaf 0x15629451883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf7de825a)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x108a0f) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x121892)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ba3546689d)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da394668c5)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1458da))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe5dc4250)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c456831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdbdb024a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239471865)) (.fork (leaf 0x11018f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbdd742e6)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5d03a)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x10c169) (leaf 0x12c8a8)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 5 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd45a1246)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4d62234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12a824)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe05b9370)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11f80e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfb5ef3dc)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea354698c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1101a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xcad8e240)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2ec5b8b3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe45c124e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd9dac248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1111e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0xb215429845) (leaf 0xbbd702de)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x5602c)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf15db256)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3d479873)) (.fork (leaf 0x111197) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd259d338)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb2d5e2ba)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4781f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f2fc)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11620c05803)) (.fork (leaf 0x1c62ac51883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12e82c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462855)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1101ef)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xced96242)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1be36c6b8d3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4d88f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc638a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x108177) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdcdb224a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbfd782ee)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7506a)) (.fork (leaf 0x14227448821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf55e3258)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c69897)) (.fork (leaf 0xea1cc32855) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd5da4346)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2744888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6d66234)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e478881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xeddd4254)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021f43683d) (leaf 0x13583a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12789e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2744a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xc758723e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152c44e8590862f1d3c3d44315911a15642c8431386b60f92187c1c905b61d9c3e84085810a14444ec405b93b60e5c1cf805b077206fa186c9d102b61034123416190960584428430b930e1a92184c1db0cd617d42f8430782b60ea2182c19913a10c0e4ca8963122e26d217ec6c105b50b7e4b4896d05c50b764aa8aa312a10b6e3ed87d503910b564eb8471038a080a169c4c10fb61eb2165c85b05950b3615f88330597217c0e442c9821e04440df42c38fda1fc40cb42c186ce232c4ed42bf93b220bc0b38832856f0aec15b819284af0a1412b42b585820afc0c942b39ce63a0a128c25119990ac61288cca855f094466442ad84a2331a155c251198907ae0f58be0855307ac5ef42a783d62f72152c1eb17b50a860f58bd883df07bc5e9429f83de2f4214dc1ef179d0a660f78bcc852f07bc5e541f183e22ed214ac1f117650a1e0f88bb0850707c45d7427f83e22eb213ec00b174909ee1248b4c84f309245a5427784922d2213ac249168d09ce0528b2a846308c458d427184622c62122c245161909361228b0a83e72bf412681f315dd09be1268aea84db27143b042679392182a132c9c704cd014e4e3805284c725a4286868e84af0cbc18f42558ba2174c4f64253820e2732128ccc10002330a125cbb70c062ee2123c19513a1087e03f8078843b2c8c59281fb8a1e274a0f8cba903b62eaa0f7cbc7179205764e8815d13b907b65db8a29177107ae5ea81e117ad03362ad80cd13ad03ae5ca8b9316ce288a053cb7d01d62dfa005c00b171e2df45bf80f30016086c1248b8f014e2cf45a68b5f001609240528b8f014e2e445ba8b7716ce2d6c5a58251167503ce5a88a1f16a5029e5bf8b7d1666284459a400b84a6029c1248b4f04362d041238b3104622c8407981ed03de07c40fd81eb00163a0473f8ab08017002c55f41eb83d62b320fdc21d15ad07c60fd8ae483df07c457a41ed83da2c12079c21f1625029e124821b014a08c41228b6316ca2d445a98b4d167a2cfc5998b35165a2c6c58680f303e607bc5768aef15d22b740538ada81e72bf457b8af901e6092a129c249043602945bc8b7b16ce093c5af8b4d167e09465958b23141a2c92127cb6716a228645a9424d849a2b640e68ada849b07bc56e424b8b4a2732124cb4303be2d1210dc0a5048e2cba052c2490496086c0f981ef15fe2c0457c8aed15de2ba456e80a515b5092e1228b0e849308c458e4247848e091410f8b10848f08c458f4245960e000c5844231962a076458b421f83da086c58141ed83e207b457941f183f607c457141fb843a07ec56a421d843a087c73f8e7d155d087e0058abc843b07ac565421b83da07cc57841ed83e207b457041f183f607c456941fb83f6086c73e8e7b1559086e0058aba83f707ac56441f383da07bc56f41ed83e207b456841f183e207cc73d8e79155507ce0058ab883e307ac56341ef83da2b3c0f781f11cee39d455341f180162ad20f7c1eb158507b60f681ef1cf239dc55441ef80162ada0f6cac503d7271c560400b93862aca004c00914c6002a0f4c00914c2002a0f3c00914be002a0f2c00914ba002a0f1c00914a6002a003c0091476002a002c00513fa001a0f0c00513f6001a0efc00513f2001a001c00513ee001a000c00113ea000a0edc00113e6000a0ecc00113e2000a0e6c00113de000a0e4c9c9138a27a20dfc9c71386279a0cbc9c5139227920c9c9c3138e278a0c7c00b137a00220c6c9b90015062e4db800a831326c400541879252002a0c0c925001505fe460800a82fb22f400541798f02001a0b8c77f000d05ae3be800682d31dec00341678ef2001a0b2c777000d058e3ba800682c31dcc003415f8ee2001a0a8c76f000d05363a2800282971d0400141498e7e000a0a3c73d0015050e39c800a8283189c003413b8c4a001a09bc623000d04d631080068267187c00341318c3a001a097c619000d04b630b80068257185400341298bda000a093c5eb000504962f48002823b1794001411b8a86001a082c541000d03fe29f800681fb14f400340f98a76001a07bc539000d03d629b800681e314d400340e58a66001a071c531000d038627c800281bf13b400340dd89d6001a06dc4e9000d0366273800681ab139400340d389c6001a063c4e1000d030e26f80068183137400340af89b6001a055c4ad000502a62558002814f129c00140a5894a000a051c00709460012050c0070942001204fc007093e001204ec007093a001204dc0070936001204cc0070932001204bc003092e000204ac003092a0002049c00309260002046c00309220002044c003091a0002043c4850011020623f800880f71194004407788c6002203ac461001101ce20c800880e30d5c004406f86a60022036c27f000901ae13b800480d30954000406784a60002032c2510001018e127800080c3092c004405f848e002202ec16b0009016e0b3800480b30594002405782c20012024c135000101060998000807f02a4002403d814a001201dc09b000900e603680008057018c002402980c20012013c05f0009009602d80048047009c0004021804a000200fc023000100760028021000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x51c0bf89ec84bf111412f88e50731081e1fb89de83af277c1f38a4707c103ee08681c9000a0b22019c6530c9e27b2013c6510cae27b200fc9d70c5619ec37e400f93be007c007847713ae1c5401940239c82390c20f896b13b1008616d81c90e961eba00fc021003e009c01181d70215008e00789df08ee008c4eb87150a96003c4d1803193ae1cac339870080470734010801f0046009c00780fb0062246410389d0846f277420583e4840f273408689df0202090c4eb86730e2a268c38189870c560e84237894d0582277420683e4840b1c5437e414990da21a40e44031801e00c438a841113ad00c6018800f006610444eb40359456066a019c54b13461cac33984110e0100c60e68021003e000c01a8027006600c400780fb13a2273408684910202090c4eb8715134619cc3808703130e154431584a706960e840cb831b0f0a1da40a4851f05b61eb2017c2db0f5500a660e8c32801f008c007835513b9003e0148031004e008400f803503ae003c19c8493021600bc2938206805f00d40108023005e003c1b58029004e007c0eb849302160c541be83a70e661c8c4eb82050cf20dd2103c9d1040e04b421c89dd073608dc0cf42078e2a1c8c4eb820704661ccc23044938926277219cc021003e009c0eb800f0216008c0178033005200d400184c506721c5439189d7040a081c33c873306e9134e28d86aa88c315f42b98461098f29ac2de43758042007c01381d7001e042c0018023039a149c1ba433986d60df419c84850a4e261c45a8850898b124c4ee44b793a614344ec44b190aa29d4427410b82162732257c9df06da12b6205849e895720dc4ec44a993be0db4252c40d093d126642a8a7710a50d9e19c83670b1d05263a581490392147c42543d792fe0f5a20ec0ff01f2163a1bfc20513ad003e011800f06aa2772007c499005200c40138021003e00d40eb89d10006073400789d706fe04020cfc9d1033e28b418243ad881a277a1bfc37f0e36274a1bfc527130e27441bf812d08720e6c35482370cf20cda1bfc8bb0a4e107439983ad06360e8408ec12702390c6e4c3816110a2212c0e4876902360edc3554101939a08cc086400f893219cc0188715005200d4001801f039a261c00788bb0a961cac29384a70d4a05740cf81010b7217040e4816106fe0e82007c49913a2075c013801f00422734086824313be003c20689dc801f00d401887150ce6261c25389df13a200cc01480030046007c0e6800f03360f7c250815d0582276c18d851f0a4a0b6c0e48757094a1eb2253c12d08721ab2252c785032e128e31585f70be1128625089de892b1f8c24a44a187be29541f1449f87be277a0f2ce2b03ca38b224ec99d1375126e519820486ab0d544ef4499803e00a424989dc892f275c11683a2892b171c462441d883a277a249c9d102b6066c20689de8923273411d810c891f04344e6448d83921d5441b4107939a283c083448b92a22a4c4ab44898642293418e438d871a277a241cd531ad10dd6244837488ff37040f18dc2886b39342414417939a08cc08341d793be105c01480270042007c07d847f03ad105e010801f0052009c07d81d7082e274411b89d1033e0c1451689dc882f105c01080fb003e00a401388b503ad105e21a89de84d7105c1354435839a000c010801f004600a401380fb03ae27442948375083a08b421a41d793a22734083852b0466090c4eb89df13a2075c0cd840d13b91226185898711562a64355831d064204bc4038a4d109e0b2c4ec437586ea12163ff880706390f561ea8e5689070f5472a42e985d2276211bc731046e275a23fc477086911962a6859288ab097c22a44638f7e1ee43d544618ae615f42dc44578c560ff222ac75f13b5110631f81310c7903ee07d89de867303f419c4439826e04cc31d40fb81f6007c014843886730ce40e44439839a22ec4e88529083a10d41168237075a05740cd840d13b90eb61d68675061510d6294841d13a2275c39881d7033610344ee44338a8e13ea218c13b026a18ea217c89d111a0c7a19cc35302d61e9a07dc9cd01f600a400f89d1060a0ce44ef42e985ce28fc174435381fa0d4a216c1c905b61e143a587ac884f27442098304884737ec1de8dfc883f39042228e42883b2744182840d13b9106e3da87bd0f5510663d48a9b0f4d0f5672881e71ca50dd64c3837510a205841ea43d987b227321d6c3a1130e0eb2096c12b025a18ea208c47713bd100e33e867b032d0e8640283a087fb1bfc549870487bb1f6448587aa87b316cc53c85b487af26144f643d5876e0c2c355812f07a7046c0e443b78cee19d40cb43ad8d4a212c33b86750ed2065a0ebc15d03ae0c6a1d3c7150a9616421d1c9d7037a0cda1bfc62b023b047431e431586d60dfc38a83148743200c0cb419f833e27421cdc6af15221a9a1c6c9111232276c1b083e0871703fc09981c887131f5c3ec89ec86ff275c10382530e460df62c88a790b1d0dd63b4884a86d72274446832086d304140e44367820a0b6c0e481670f4d0d5e1cd8a3f07390d5648c831314b20f821a9c16703910d464298aa110990d3e3e58a9b0f910c4e48889190626276a1a6c63b0f5604dc16d43418eb62594474433b840e275a19cc40d13b90b3616689d8866f080c4eb431b8ce60c2a105c20b13ad0c5618a82530642) (ReplayFast.packedGroup 6 0xa5c5dd8b9704fd16ee5f18be489eb2e04279cb5516d50666574819885672b9c0cc427b856609ec2798e6884f709ec73842b3856613d42798e6689eb09ec73741e583ca38a427a8e1e83cb079471945098a12389c27a8e1c8a13079471842b18562389427a8e1a8563079471742af855e13dc6df42af88fe372a156c2ad09ee36f2156c47f1b910a9e15384f71b710a9e23f8dc4854b0a9415384f119d50a9e2828cf8854b13e4683429b85360a942788ce8854b141467b429b89f2341214cc299053613c4673429b8a0a33d214cc4f91a050a0e141829909e2339214cc50519e50a0e27c8d0084a3094414184e319610a0e0038cbe84eb0ac413a84e3195d09d60038cbc84e30abc13884e3195909c60038cba84df0ab413784e3195509be0038cb8849b093415380b7177e0a6a126cbe317d1087610e82a505320a0c5de421d97c62f9a0ccc27503320874138824d04de14221b9c37313b916e6710840f1c450d2e46485f90cd615b207dc527139a14ac28f80fa8273076c0aa8138863716e41a5831a8b7321c419145b783b6055c09c449d80121272139c1d90865043613989de805727340158025021916d62c98a6f0b3116ce4e9868d14e21a2a083c10702150d5e1ab89da87fb0ff44eb40ad83be02b21d4c3a913b916c634489d28b571a1c4e942e385c627622d4c0010e91169647589da8b4700143c1448183d212022cfc70113ad167637e89d68b2f20c44ec426782ba099a2c1c83313b113be00184ee8afb078c4624397872e276a2bcc1db02710b8617089d885cb0b944ec42e785ce2762175c2eb13b10d660f183588ae70784314456f83b201e2016c1cd0059066e0cd89d0873f0e7c4ed43998732276a1cec39d13b50eae1d589dc87670ecc4ee43b1876227721d7c3af13b90f9e1f389de87c30f844ef43e587ca277a1f1c3e313bd15b60ed85f087d30fa44ef456391de276a2adc8f113b515260f489b48a8f1c0c4eb45458d0a274a2a1c8e713b5040e08189cc841308244eb45418b72273227dc1d909f514fe2de89cc8a7b16cc4e645318b762732243c5b513990f1638289d6877f16dc4e642878dfe275a13bc6fb13ad0916004848681e70efc1e289ea816f0a1c05b8b9d01d62e4c5ca8b9f0b9227345bf8b8316da09145a880cd16a502de298827716fe2df4079827716fa14c405b824516de2d5413a8199043a09c4126850904de2b9c5018ae881e72d9c5b680f3048902de5a880b716a514ee6c081491b05007e4eb8715003d0a3e4e9850d12d2180c342428985120a3c0c94539819203140c943418682276a29bc3650325042608489cc8a6b277c1f38a4907c914262848afa84ef09dc5c340238046391a299c0231c8914c613b8b88843b0874593419983322cda297c9d30a1614b64e986b70d1114a663486bb18d5145e4ef83f5081e0d6c1f3451593a61ad42fd868c8a27274c35a868d02561ab2288cd8110c2360a287c005037d138e65382391949134663b8c6918d628e2259cd310fba34ca207c40f13b90f7e0ad83b080a3014426889cc87af103413942a38fa21db41d7429d85b6138c0e4427d819611cc106419d833a274213cc3d713da25744a9427387ce290c1ef424f90ba21644f642438a4e0c2a11cc239049e090c4e8424f8e62273211cc9d704721ccc4e6424993ae084c1bf421b838e07140c941f18a4e16ca0f7c2f510c227620f6c9db06c20fcc1cb41eb839a12ca074c2a3053a0c72053c9d30d1a2a1434440a593a6259c2fc8684801707b428781eb03de08c45e281f104f209cc00580a5043609245d28b93174e2d4412780a716a62e54592856e814f2cac59f80a716a62d445ca8b9316662cd4074859d1399029e5a68b3b16962d845ba80a7171509ce1398b5b04fa03ac5b8427984fa03ac13c8b75171a002c5d3450f97c62fb20f6cc0117fe143c5f781ec8a1f08c45e0829f05520a565f18bea84630a542878277171a08c413c8b768a1f2e8c13b8b8716fa2dfc5d08b95144a2e4a13bc23116e62dc4127824583e62d5a118c1f304e62d720f9c2770a1e144411882450a1207ca288c21d1651143e0cc8b388a1314244e68af709a22be2284caf700a22be2003ccb3000e32d2282cced000a33ba27cccfb0f1633f227bc4f7139a36d41a58db689ef36d445d8db689eb13d44ed8e191226385a27ace17040e3862011c0231c860fdc720402393b6008a279ce6303d2399213dce6b001239b213cc27316c209ec0cc821b167909ce13c84f3043a09ca279c199167513c666f876d19c1016e4ed835b00b513b64e9896709d7180434244e982a6068c0ce44e793a2069c022830483332ccc2958b34832b2e4c5ca85df0bba072202bc9d1032a015c0cc44e58986223420c44e38eaa1ec2270c895112227b226fc6b70d6a0b6a26ec25905c5136e4e9860113a6259c38f868a89b3141c34744d78d16274a26ac6010d1513162a38549032d0f0e6fd83c31bf9124e4e980df039204c409b868689231044361838888c320b44ec441f8d06274a208c6c50d920b6a1fbc97913a50e9e4e685b7062a0e6e2e181c886f7032c1a383208407275c0dc8477045e080a1bcc0b51399014602889d086eb0e641b5c3b9077606fa1aac37b06f2064a19cc3ef07f227aa18dc8bb13990c564e685b701ca16ca160c82f13b105fe47489da828f))) (q (ReplayFast.packedGroup 6 0x6ec31486db13b901d64eb89df01f61cec4c389d713be02fc3af89cd04660cec4e982190d6a25a41fb89670a26277435689d913b60214206815d0ab60ccc16f82e70a6a0d241a1838307da0ec403a87608e77274c3b7840f0ee903ee4c389d7017e1e043bb89cd0466274c3b28323116e1cec365840f0a3e0c3c028805701f51e064eb875f139a08cc19d877f93a61ad43a2477d9ab235823bdc9dd1bda108c3108df31c061c0a391c2df0e460eba3bccccf08aa334222dc45b13b91dde29388b502c221441e986aa8eeb261c05f896913b2156c45b86cb0a3e149c18789cd00a208cc02b80fa8edf261c4b4876e8ee7333c3ae8cd08ee3147c428811b0d551dbe4ec873b116e156a3b5c85501ea212a3b2c333067e0b323b1c75b11e51b1e63486c718d51d8610b821113d51d7e4c38527048604bc355473b8d96147c38e46b38d661cea3a6c1c9053a1d543a4ca690f5d1d1e10c84d513a51d164e9821909ae17ea3a1c56d032d04d609a84d68e7b1cf44e6474183920b2c39fc76710ad1cf611981028e771ae44f647399af2363a39bcd8f1b411cd64ef828b0d791cce4eb8233066d1cc602686508e53034c05784868e47020c1b547218ece21540b587d28e331c641658850874708bc1d1471d85b607243b387d28e3329dc28f86ce8e2f0ccc18f47138eae1eb206ac63d01aa190a385c9d905c60bac041870583de06fa381c50909ee0f542f18295086a0aa206ec0c701ba121a0bcc1790a851c0635b81c8876b0ed44ee4235846a27aa37fc323148a0c7a37ecc4718b91bc632a863a8dd71eac54a87ac8dbb140c27d46db93be103424f46d582f2214a1b4c9cd0a4e21440b083690a811b2e36586d38d6e1aaa203c5fb0a890ed61da840707611b4635b851f0d551b3e16581c90ece2152366c4ff09f5156e05f8333064512360bf81350ab503663ad87a901b21ec2166c9d9059a0b2c285848c83af277c1fa81d68d97058435586b503911b264e685c10a3a1502362c9d90eb625dc16046bd8d7a277a361c4c312221ea2360c52309f51afe44b84c30a1a1c6c2c846bd8826127a1fbc97b07ee27620e8c54501f2135a0e7c1cf03a2091a05dc0bb017a064a351c70d0d0a1c1a350c0db0c751a5e0e181c10c511a362ff89030a851a2e13b8a870b3d1a2625c81ea8d0f12a44e846858c5a18ac0cb4683897607aa33fc1570af119f64ed855b0ac61d5c2ff81c882d3158c0b4817e8cf717fc2d5467993b2142c2d8811b0b0519de1f983e0888b02fc2224675837204e2334c37306b60db44ed8967129d14de11c822d0b3d00d64e88035060908f61b18536845308a411e89ea8ca300dc05e802c8c6f070c0e0819282ab05542bc41a38346069c0df4631887e10da222c22d042608321fbc3f7088a276a317c55d09f50cfe19f889913b118a614882930325189e46388c9032d184632f89d28c1f231c181c7690b5107a644581e90e3a0c0a140c3f305020f922f0cddd1bdd0a9e6e88dad054d17766c38d988bb735746bb45d99aba35c22ebcd371a9517566868d2089e3343469342ab855613c22e9cc6f190917466378c8a8b9f0ad462c45bd988631622ddcc4318bd0a861508c3284ff09fc607450597ea303a27cc27f1811138e5fa8c08892b12542f08d88892b0a0c2ee8d7285070a0c2ed8d5e850709bc2ec8d4c84df001c2828d38800f001c27c8d22800f12541378283000e335a24ac4e31a1d09be24a826f0bae327224ac4950baa321a24ac3130ba631c2189c2b50ba2316a15ac2b50b9e311215ac2a10b7a30d2150c2a10b76307a150c27f0542302a10fc1d900220ad410f427f83ca09fc5fb41e39126078c24a40b98626277a03cc1d9017201fc0dd80788867201427f81d90cda148c21944a383b6232433d84a28bd31c740f48895122e25d44da44f5931e1842279c9af123d11f64d7860e889326ac3b1440188fa112214bc47d0801088e23e822283e707cc2f4421d83e62e0c10e84f5173507960f9829709e62e12011c1e5004517960f285e48a1314242f246259bee3822311cdf91c0d18866fb8e068c3f375c6f4461d9bae379a30dcda5055d18666bf8d948c2f35f46ca46159afe364a309cd7d1b2518366a98d6a8c1734b46a046099a5e3502303cd2f1a8518161528d1884a3324412845fd992609422f9cc6718f517c66328c7a8bdf319c63e45ed9876313a005c00b185517ae0058c288bd32e0c14b41f38bd207cc5ac45e996aa2dba13dce5b04f50aa672c827a853f396c72f42959cb2397a05bc0b71825093605b8c10801702dc0058c14846309345fc40b78bd20a54154829f016e08c45e145e9849a2ff22f3c24d17f509ee72e827a87ab393c1ea40239c7e008a2f2ce3d004514ce71d85328bc738e429941e59c2a0792284ce1303c913de70785088563383415842af9b660aba156cdb1055911fe6d7847f09ee36ea23fc47f1b8d17866b785dd9ab6176e6a485d99a6a141668f84f989c6342a152ccdd05490a6e66d829a8533336414c44f199aa0a0a271c00709c613e466984f119c513e62828cf089c713e467f42519946094213acca104e909c664f82708557326c13740078bae0aac0038c9909c632a2003c007196d175e64185d598da174e62b85d19882173e61885bd983616ee60382a184fe2fca14bcb99043909fe27a85bb0542) (q (ReplayFast.packedGroup 6 0x11c08348378e1e14342c848358e1a1a142ce483392d21512418c9d1033628140ce482f93a2066c0ce8a0513991e064ed81970c4e1e02410c82113a520b611d82469043199c276403b84a600ec081481d896634ea37fc333057a1bfa22dc45b0ffe254a385c9d708ee02fc385439b8b820e6a40dc9cd077e29cc2984819822604544f5414f829e15e23cec2b70e2d1dee2af862d099e1a0a02fc06100be0c122cbc4090f4616a2255c9d90956165a3bcc54b078916e62dc877a8e0716e4381461b8f3a186a153c7790f3a0a9a158c5b9056111fe3ce847e8bcf092c2f342ab8ee60aaa14cc77305310a6e3b9829a8c0b1dcc302424d84960932118c24b046109fe0cc824b04fd02de12580b6850706643b9824b050635c2003c24b0ee6066400345cf849606642e7431384960664189426f8332092c3b9826f1a9513e60cc824b09f10a86125819905410796125819903c903ae125819901d50ad61258199056a317a2f6c00b0bd914262dc8508804716e401145e58b72179227bc5b909ed187e3bc861e8c3b1de430e42ad8f3a0ab2157c79d1b4e0aba40bc7791ba520563bc8dd48ebb15442aa819688ab226c2a444098eba11544ec423f88b210241a4823f08da09120acc1590af1096e4ed81bf06d6096c1cc420b93ae0824510820a902327640cb87f90e9e0b02407c9d30cb21fee35b80a68b07165c54a85828ff31fe43fd8196901b10340ab82469017273405a8108901319cc4c3894c8fef261c3f5c51f109d1fa64ec833305d117265ca85c917251f9e5a88b530a9d1f9623b82568df7275c33989d700621cac54386fa8fc7275c3e7c22d04111f367028ded1be11f2e38d863c8f8b37ec3c68dfc8f8706641258c0505411efe1f08a5907c51ef645588848f73274411687b382b606723cdc3d50bc610d43cd47a58d4e2a2435247a38f0a1e240cb46618cc2274a3d0c6b70a361aa22f5c3cd13b90ace38689d28017092c2f587a118061e7c159800a8f430934005479f88922fba3bcc9df1b9a0dcc6e7424b8496274a2dcc5b913bd1dce3b9877913b11e766d58da911391e6e730827a856708c405b408593ae02cc11980848433086415985448f2b057c0b588528f1f059c0a888528f1b240c48081c88f07274c35b852d01c61aaa346c68d13b51e063a8817e8eef05ac0af884c806f00dc01647758186036c24346d58a82030429e416382c61b52369c51b0da51dbe2e285c713d912ae53784aa8ecb1d24536867a874f27340e484cd074d010e4e685c10a361502007c00f008600b23a6c9db13a6026c04f85ff0cfa050426b4521881a0faa139c52104e519ee4e986b50cf51d264e986b50bfe135a389c913040f081c4ed41658f5605943d4404d93a201344e8841502b6091a099c545026616c2203c9d30e36101a2e6c9cd099a0f62036c06d05f206fa1ecc9cd0a4e0f622e5c5cd0b9627b2385c9d704260cea297c9df07ea0f82289c2db0e26072207cc2db0e99037616d81c90eae1ec201cc0dd13ae02fc01c80ff13a103764eb80dd0ab6276407c896913a503e64c389d7017e037419189df063a0a1419f828b0ab6276401c870b04321dfc29780f905b60e044e889df0e66273429a88b5099a144a385c9d7017e0dfa365c7490f61144e20787cc81bb275c05f803901ba03fc4e843818fb6144a185c453086d01e6048807885f70fb44f540ff93ae08b419b40dd807227444c388b713be275c05f824906fe1ccc10c89cd13a6149c36588510006037439a84cd01fe27743e682b30db610344ed82fb050a0f9c18583810706144c1dd870a81ff1ca44e689df099a2774243840d01b60f9c48c863a81e303c407f84868e43212c390885501ea07223aac9870a4e212a39dce031c0a108c6f58df08d7b03dc07184868b5737c46ff41b5982e06d460c44d393a61adc285821c899335d46c5421d93a616ac54085b083e70b6c26f84d281d707cc075821c856718044e94199856613240cc44f59a223492279cc170c9a306223ecdfb120637f2224cc1703563062185c9870616212c0ae87c30f660a8a136c9d304321d142fd81370c85099e2fd864d0c85097e42f851d10a1063e6ef8df083170a5415440f993b20b2c25587550392147c07c86aa831330fc623411b84660cea07cc11b01f2160a07dc6ab025e1a9203ac74f0b5100e601c89df05161af44e8403993ae02fc01c8335063e0a144ef403993ae02fc03a87db007206e40dd89df0c520c7c19989d90a260f8201cc03913a1035e0dc81bb032502763e68a990f9d00e603a89df01ae103c04e849f0a6a274c001896912ce27644ed8333040e0b4c22a82df0072020c314804104be0dac4ee40d793a6275c3ed80bf01f622dc45a8a99064627343e7823300a2035c19d40fb93ae277c3ed80bf0f9a1f4c05780c3099613340288769139a277411986db081a021419d824705220a4c29a82190092064c48c863b03b203ea094c4cd0f9902764eb89df130e1f6c04e80bf081e127c29a82910526086c4a98951031606240c589df081e026c121812904ce11f427a89ad124226940c7891a8313273411980850676086426089190a261eac3d689d9031211540a589a5135a26a4279844904da237c31d86531235144e26089190dd5035e06b841681f717d40cb408593ae084c19d407593a2277c4eb80750372) (ReplayFast.packedGroup 6 0xad64cc80cd056917b64cc85ec801726640058c3b18a10f564d183d4886b268c21a49b58fe6353a4d9c999187126c64cc8c36935f1fcc6a846c5912e1b124d6c9cd0e560e6c263c4c70a8112463ae86cc85fb124417e83889357152c1cd859a864f0c7c50e832693530d1c065831c8e031ad4380413f827e15e2137c9cd0a9622d436483a6800f26643f980cd000e175c445826e8f37268c2f2879a888b035c222478d924e077c3c649a793a20144406461f8bf2187a2e8c5d104e1244e4a98aa5122526961c7839305c5222e4458d1c934739244c68e4a8fe735144d18d450fe6351a4d1c9d9057a351a268cc6309a10e2e4e987d50fb60b6c283838b0281267e11c81f90b3d05062ca8a670b3104d60a08134871715141c585b0933330b43308c2e9327277c1fd83e084bb1c446f941ed93b609740f649918ba60aaa3f3c9d708ee1f9a192c32514920c8a4c7c9d708ee24924c5c347016a0c824c4c347016a0c924c2c71307c526064ef836108de0f7a3f3c9d7019603fa0f2c1e5019b2d445a987e7019a27324bfc8171a5125ee4ec88970a1a11824bcc333016a0c8a332c6630cca065a0f2c1e501d617245bf496b87f60f8a4abc27118e63222476c957129900f6171803d05d511fe4ec850d12d509d6483847f04961dcc0cc84951b3d09c6483827084a3241c2f78c6304a231dc3028c8d0c1609d424188170c2634a40588d3d0c42354447687028557241c1554975920e09d22fec9070bf925c64838250800f241c003426f920e09ba4b7c9db087e0d741cf496d930e197c4a6496b93b225a41604957951a255a4adc95b0edd23be4e9850d11dd25864eb822d066d00b6064804b005925264ef835b07ea0f924a0c9690fde254249dc28b082612820c4cc7709a214a40c4492d93a6137c2d9492b8ce626744c2895292530b6c14e84c10dd5249e1e585eb037d0dce1b989de924b275c3f18a1501fd248e60b86551831216e3b3885b09311f8669887e11a6504ee06a813b0c8524863228a690c85180e30189d28a07274c281866d0a89247e00281c8923b1c7c11c82088957276442d84aa914727740ad8860811f023c451491b82ba1d0a48cc66b0cda065a489c8071299243e4e8822d0619241e64b871f192902de05b8c05181924164e989670a8923f62aa86888e87189c3a148fb88de23de15c871691eb152c4e645a58a4e1b52183c9dd08a60c1a2b1c9db0b4a2a5c2b145018aba157c0cb41a5835206944f544fb8a0213ea479c84b153a2132440c8810f160c7a478c477041923be4e989690e3619ac46048ed9aca23ae7018d791be6363c45d871091d3275c05f82130937275c24d833a87470e8c4eb48e78e56152c2a048e5847208b435548e38a961c1a255c75909551b0e3a886c2902b0dbc1b888ac8e6b273445a83d88be7277c23b87348bdf17cc2f78c6918d6318451c8c528c3f276c4b3817e8c3b274c4b381d081ef164c07b8590855f0abc30f4299855e1872138c271053109361268c24816f02dc613461f902a187a46fc8151bc90a9623f8d871b3d0a6e14d8773054a346a465c29b1a2d205e14d8d1488ff11fc40b42ad9b460ab2456c0cf1159153e066854f1399159e066856713991c7e38f89d28acb03342b289cc8dbb024c36e426d842609b233cc67913a51d9644b88ca85030a044ef445b88a6116a33bc76513a517162a587270b8a0efa317c4a513bd183e401860e888f1994281862e87bf277c1428676843f277422983de801b003410f43c987ee111a01bc04b006d0f0e6fd8dfd07860f22438c87113ad19fe1b8867e8b07160c4ec45198cba13f428c84fa8d171a2c4eb456d8cc617d4315856c8a0b179c28248dd92a611ec4ef48db916e22d445589cd01960c8a46ac96912a523464c38952919f0dbc1b88192919b199c4a748cb8a1a230a462c4bf0f5d230e3ad8977107123062fa8544917f0dbc4ee48bd93a6143438d84ec9177368415648b98fde261c42848ad81a2064a452c2390675210e0de830a8c37197c421441f93a6107c2a2421993a61c7c300841f04310ca61a3832882171d6c3614109939a0424502810a8163186c30e4037816200da44ac8950a222762451c9cd0212281c24748a19b16227e40b8d9d08fd226e60b8027183106de60b81b71831105e4e6804f082d226620689dc8cdf19c43378196827704ec0e448959b020be46c14119972a2e4c08c85c913991f363e684f691231cac4e64287850e2a3c2ce47379af21cdc156488f88462772445cd31149634ca2eec5dd054d09de4eb827714f6151a1fbc3f713a51b3632e85250d99221e4e6822f0211044e2a984ff0cba044a36ec2c30db9107e544841e80db36040368d82910b314c294887d98ba31ca3e5c4c30f9521ee067862890f3277c4e889dd081a189c4ed837307ea14d2274c4e913a101ae1d4806b076121ce4e9871b0a29200636a80fb06d104563fe8801032d044e400852509f503ce089811501e60b2217dc3f105f5134663c84d118a63172438c209142a0cda1e4c3c913d50f4e07d86ab07a6213a388c8151bc51526388890d0a9121be51e82e68503104c140486193ba10341d4485d93ba10341d843cb8796277242cc9d70ad620d242bc6731087261c4ac484193b20bac50582e4840b275c3428204906b0234044883513ad20fe39586a4808f)))) (q (q (ReplayFast.packedGroup 6 0x1c54342875d024a18f23d4c14d0f5128fe530846f12751cf639e8a3e94cb099c18246798bf60aa213ec23304f9105e4e6804f082e19e41294a6382c21c0251ac239146929864ed89d30cce22f2471c72b0ce6238a122c4830c25090612082448dab1b541b44a5f889e206252ec0bb063d08d6279892303910896112823494b308c44e78c051819295e4ee8a5706e60d6c4ed8911068218044e94a5785160f3c209849e859b25a4166410b912e042a529c71307d119be337883e8c871d8410645b393a617ec32181370b65282e2fd8a0a89d714342754a4f88ee0f8a243c53114fa121a526c89709861062471c71511c5292e4ed89110bee23241a048d18ce62342523c9dd02b62172522c47707d5290e0d781be948308e41168a3c91ab199c46a41ad835a27aa51fc679020528f638a854b07f9230611d830c8b5727746f684230b55198e33188c094771c4c1f445238586148a51cc71307c928d60ae8246873b180c1ce4a2d9c1613da353c15310b90d1635386a9151d0c861a2832090fb0144027853c8ca7311c43e89ba83e31cac0f842c9939a015c164410f8eda212a047c9cd021e023a270c413093d037e329803301b6037c12784e09457199c3868a298b3a29f42a34a2798e625d21e7c47913bd047e5ca8b93023e04641e785d29407205c5014a25813617fc15449b78aaa26da511c5270d55010e4e6872b0085103e20789de92f72a744bd424985260922510cd3d0c1926e64dc8a1f932214a44e943b7876e049c1214a1d93a6173c294899083af0d840eb4a1b9a3a12cc2ea4335866a0c9a196c32d06860c8a442cc4711092146293885088ff197c4a0429f912e11fa13dc29f04f528664288a99109d285e29581088427086c10942498522092250ac2910632086c47840ad810602b2099c13313a5284e0ed86288493275c10d82488ba7174c5ca45d18ba214a22c1c70f014d142e28585829423362c15642138166084a4c9c28513250ca605a8328941f232c6944a0d9b1a0ab2099c50d0e1e04ca357ca770d5d282e32c87010b650aa632c87010d1d0a5614a82a8941308e41374a07910a26ea4dbc897097220da338ca990ce1084e10989b6940b03ac2714a039a52280669e89b093ff35b42ec49fd85720cbc19345e19bc237c470284f700460a542f082a88f9f1f3c4eb427d843609f22f0c9c3056237fc70084231bb217824eacd0909e126be6bd8d8e89c313842be44f189e212cc4e544359bfe10d227dc55109f517f62ff85728a37146c4e6429b8bfa0a6a4b8c971053518162fe860487ab25c4302429f87aa0a7a14ac3d5052918364d7860c936726bc6b349b1935e3592126c24d136502de05b89b292eb323c4ba47ed984626c23efc9d513ad16563ef89d886071fb418145678ace165249dc93b13bd239e47389cc8dbb022436e4597812a025c2cb49fb86b60fd429042218e3e08824f4c9e913ad09ce27f82728d8b1b144ec499f8aca267a3bdc7890ef5203640689d08b8b17144e6405380a2014a132c76d04c9202e40c8343101527e615c8978808f27340888046907f149c41f42c98592094a4fbc72b0da90f464e6872b04dd0f3e1e883cf037d27d663f89ba93e731cc2e8427198ea09c24f8cd6d1ae927be0558196805300a42dd427589ee0ac413a44c989920ab24f4c54b0e56275233cc2390a8d16e638885b8892b14a463942bf93a60afc24a81330cf1279e4e88c050892001a4f2cddf09ee37c40118dff03170f540c54533972a047c5c9443580460ac41ea8533053e10d413d439f93b60e7c5138398936f08cc106407b80f60e622e9cb93024226da155c5d3055526d646f8df28fc3083c10645d38a7e174a153cd311a661f84153481b899a206a069c0d30b21207640e89b48493275c05f824893c734944e549e1991a25d2493cdfb124e37f24eac6590e1e167a4e7cc211361272e69d89b48cdb225c3364271991209c468849c983d627324e3c029189114fe01485bc8a37146c29f418b8316271615889c38a6610d24e0cd75137f34ec4da8d608fbf25943ef49bd800a06524ddcc8904e126e65b389cd16fa17242e749b7824627aa4d1c8ad041919b616d866c882312fc3d541eb8a02065c26781ea85fb104417e465d8bf616ca2ebc70d13a5148e0cb84478a46111a2eac5d50bad196e32d865d032d160e42f8582919b25a446644eb93a625dc27546bb98d21aec63546798cf207224ccc9cd116a149c2a0422f845e032c19b44bd897a170c2da47eb93ae032c399467190be1faa27dc67109f5241e11c88708fe7274c4bb87538c02107a1d1c0cb074516562ac854d07462732069c0d30b2913ee29284fa86071d4c18146c58a1a1b121d3c8970eb61ea213ac0230a6609d2021c043074d1f7e3ad82c084131c7c10447738ea6183a29fc0a1013e0e6c29f8a6b008519b637584bf053919ae0ef81c88bc7225c40844958cd619b440842738cba09ca153c7df039109d61ea84350315092e2f18434819b1fcc4cc80cd04e906663f980cd1332241c15387730332092c24a8d9884a31fcc4d182508f87266406687c28b73268c2dc470393461c0a2ebc7f30bad18363f9860c89071fcc241427f819a09fa141c7f3019a266448382828b9f03344cc85ce862703344cc831289f3033427c42a1819a266415040eb819a03aa014c9990051) (q (ReplayFast.packedGroup 6 0x8044e886db13b90f063158ab6826f130c31e412f8cc6274a079c0f307820f1c40c412b825604ba098c131026e1a3a486ca970f5504be09784d6920f1804514488788de2892442c66913b921fe52b89d690c30d6c29a4783950e18ea11bc373046d012e4e8804b11811c0e4e688b503e118c615c86308ddf1afc38d850d14f228fa36cca85120e1e92335c4f30cd606d230dc21b086d06f60de856f93a630f44424481842e12022b3c76711e5100629d80030e090f264e989690a1a16c2195c6290f390c764e980a705fa25cc4868454841f189c4b386ae81171b4438e406b93ba01ac1fa847714d101f603e808b0add02461fb843f11a101ae048806b13b61b144e9415f842600de149803681c30a14522409180d627643f7406b93b6024443f820f130e11dc15e89dd126e15943f28269042a1554070806b02bd083e4c3820f12ce274a0afc6ef0db21b9c3a4878305b6057a134c78b0951057e4e988cd0ea21d5c0cb81c90bf212fc0af841e842b1c4c53d420f8dde1be44aa880311921d7209fca970f5d02462a8855513b61be431389d312ce186a035c9dd0dde1be403581ff037a06e40dd89d30c5227ec4ed8967094a06f437786f901c21554313870280ef276c038c3f514d101ae23b806b0dde1be44e985550aa201c44ee83f514d101c64ed89670c4e1aba035c9dd0dde1b64238836d13a601ac15c82c513b214344b485450c0604e43148a2b156501ae4ee856508e2152c4e68567047e08b4106820f042a10341b6815b08a601ac10f88611352210c03b83c9068601c418e832501220a44149832b04ca04fc13443c9867229ea134c3c9080209a2038c9cd06860c94038888694630d0c195832494570b1c15c86c4901f274c283880e83270a4c13e413f832608f409f470393a6259c35741298fb604a203ac7a300e916d66b08d7b0c3202c431085b50e0514f64e682390a4e14f239ac33704721cd24ffc89f124b27fc6c6485f93ae035c49246838c5a1a0a338c51f10be261c3f7867111711a960ae815b0d4928a6342863c944b277c206836d07cd28564ef8371093d0ca615c83288f67274420687b2919b2ad43d847f98ff223324fec59f13a208e402782468d131e2434440f5820a03d4243464f865e2a3a126c24d182e02dc1188bef1462306222ec98708b90ffe38983fe81bf193c06f45d18ba2274a15ac29314290a8615082b480bb01744e849bb854226ea270c4e113bd20860518a2486f322ac1bc42b385662082460c8c113a1023e04789cc90a321444ee4949881a25224c9ca4f13bd25ae51589d683e307c44e6494f947a275a398c96b13bd142e28589d8853f0a7c4ec43779326277a0acc37703820562357c9551542253a356c6af0d59040e11c8102890f121c4e64287850e275a146c28d0e611fc651489d689f71fc427d44478fe2111a18dc89d06351c163828d808ddb11bc14289fc802b006400a81b48753007400d81b481e30c5407886d70dda16c2034c06500d20ea22dcc9db1bb616e2560c9d701ae03fa55fc2ad1b163634517c5111ab21762256c9df129e27741b984ac894b277c4a789dd06e612924afc1e10a75256e4af895a90c72a944a645938f16164a0f1c8631152078a1d9c9dd076628bc1d748e993ae11dc4744abd8c5223ea4c4c28b131127be3ed84ee824f049c4f746558caa18fa547c70d113a0ccc55b84c30eba2a3c3d5433186620cac0d24379916e22d41bc83248e0b360c44a8704957727341cd81c90a3a14c255cc9d312ce19da296c52d13a5057e2ba87aa82a305440af87ac956f17d43e549a988ee26a201dc9cd068e013c01d4177814a0e82016c9d1032600b40258177033d26a614589a8956b299c3d64ab393f6276a558c1ab106114b6283852c955f0674012824693130ccc4c44aad93b618044b38168955726843ff8aa991a22a944044aa78cce2a7e4b38950953b0d841f0491593a6199c4e986010e1a1872410c1fb10410fa61e783e88b6b380c6f98711117616664f88d90840f245410345938e260f8213bc5b50b32164c0fd889d05c5015e11c823313ae19cc13b402b80ae0c1401581be8bbb219c43589ec83330a0c2ee8199153714446ac49bb856a26ea353c9dd037e0dac3534a959b1a227a548c1fb05661512047c23b011d20ce41989d295172a2c4e94a8f81ee0b6a0d1c9d1034606fc0a98830951b1dac16d495992ce189c4ac4a8b8cce1c3427643e58e260f92544c9d70e121c942cf4a858e561e92541c1d1026a0722281c9d312ee140c3134a818f0e24a2437c9d910de0b920c4cc4718c606223a9c9d30e361d4a18ec31d0a9d125645b88af064501764ee8153106201741d742b583ca179c60689cf18920ad424a89d281770dc41b780ba8f3713dc3cd4a7f89862444323432986660ca253ec72b0ebd29ee4ef840d06da14d2181c7a3060529de31789dc94eb277c1b7862e94e70a4429c48c58fb623122e8c3130ba129c61b9836112a129be1a48343034900b60c98629005929b631486da94d7103405c4a6993be0d6c20683e69487342450d479b8bca1e6c12583cf052921461b688608b5b22bc42841b5982e30644e881b51485040e29585ad0205105e20b867294c30d6c4ee4a578d0a28aa51fc8970986163a3d4c9d3147e295c3f788d5130d049644b84c3024a1d3c3d441258aa2) (ReplayFast.packedGroup 6 0x11bc4e8840d011a127c14989d1130e26043c289dd06da11bc00080cb04661ef413e86730e3e038c2618aef00560c5c22089d90dc60ae417384a6811b023404a809707ee10fc25b85e291b722d43aa40e393a211bc1fa8a24805727444ee840d130e1da440189810f0a11bc2618aef062e038c4ec889d0572236c3aa849910961dac29582db119a1f442048051007a0bac0f7802a95df1c4c53447bd93ae032c3de402f81ee00ba3dec9d704361cca2bfc04b0c6d0e3644687bc85c7130c4e986671066276415c8a3d03a215140fd857f05c60d3417f838c95db1cb43ef4aeb84721cac19b4209841214b2574ca1d1485296e4ee83ab14b60eba573c72b0b4922661b9810d1132277a08dc9d70166046a307c7510c1d165644b8594866b0a1419a43fb88de2b720d1c3fb03452026401880895cb2884445860c95c7281429f49b1940226c4445c88b1a49011e4e68347008d0afe4e989d90a1a25a425f84b9057d2b8638f870d06fd00963dc8025121d0d163558a35068907b6301860113b610fc0f64adf922204da56ec9df0c5212a23f6c9df08ee24ea0f2c1e50fda30142714adb93ae032c119833695af2b5c4e94ad9980a281256bc9570a511956260865495ab26440da853e95a7227c2008d8a95a327345be85c909f12b3e4e7879f01d527f629f879f0b791d8e488876282d7059c0b587ac912327f4448859e959b22d44794acb898622343d54ac998ba289a563c98d08a62a9a181c303032d2a3e333846f079e083a2f1c5e313b103ae07587ed180a2812528ca05138d26ae36289d892f714144e389ab17dd1b163ad897712f61b124f1c5ed151d25c635e87210bde19ac4b849c988e6272203dc07b13b5104635b841084ff2b0c13f49b19a7e26c24d9cd3f1365183669f860c919734f44d946079196181a437c8cb1a55205e40b8606906b205c695424d849a312a3e1c24d1899002e126800a816f02dc6254721816e313235ec0b7001516ee3e185ba8b7b1f0c2de45058f8631220f2c1e50a09179e0f285e681d703ac28242e794921c82100c86f05cd03c635e80f08113022410046c186b61b022e8ca51095101d604b807485430a842e84249949209223e4c83513ad13ae27589d288330fcc20c45d78f92277a0a2c1450bad00460e38010803b00744e8486190c2277a0ebc1d713bd25ce3fe89e2910f221c4ef454992e6152229ec2330a79131e26389cc8037006c4e849499292277a3dec7870f7920d62aa8834958b0dcc36d89dc920f1c3448346cd900a1b32547c5ef151d25c64f08970951f2a3c4b84ac381d6179a290c36d0a4119ae62985290cd52ade05b800b189a17ba50fc3a1101120ce4e9850d10650c4e1898a1e9393086c13e89c906fd1cde6ed861501621cdc2dc498b881a27721b3c28b1315038e3d587db05b60d9c42780e501c6163a2bac0a50aea25d2390c6970615031e06387208323064401d450f823214cc2878194956b227443b8322827f0b6c09f897488331c4c2618418956713cc49180f893ef273428089f68e63277c206873094ab1fbc4c3848a80f7295403d82fa86430a2c2368320924b07c42b283fc9203149c457884a8f930fd429a47b18e260fcc3d846fb9ab2176c49240c7818e1f222eec9d70a961bea07bc4c301ed0f2e6fd8dfd12020f2c2ee49ab88922742430c40d10c106964e881a51061268e387850d13551e0e237836d086d10564e8804f082a20b2009c80515510046009801108e6268a320c9110a25175e30185d70c89109e3c1864085cf0b9c172889d08121eba0d1c28508de0faa00ec04f084d006e00e801b002e10340d14a29811a022448884bb14512a8614a847b04f50dee145837a89ab274c38d84d491ab1fbc46a4a23930e288a53bc37314ed02164eb847701092a3e0c489e094bb30f40c447e187122332113c2270fc1187e30f89da92bf257c382423d847a36021dcc3f313bd09864ee826107720eca304c33314b9181e3038609111634a2543cc3d0311138e0f284e28b7f149c45a85be90431c3c2868977104127d6497874888231ad426f84108adf0a44149856e92eb0b6c208c41101b920b64e8815b1059243646287db097e24322b7c21b13ea18dc2b7435f981a273a0dec9e112ea06f463f413d86be04f2536c96708b62772232c39b08c90e8e1d189d693c722ac3b4884a8cd7318463b46659a3a12cc4f1459b8b36277a2eec9230cd5166e1aa85f28b0714342cd416f82de27422bcc9d30cce160a0fcc39b03f10efe4e683bf0e55080638a89d30cca180427f854482df055c0ce816f0af107e638789bc82e305c4466414f93ba159410085dd01961c0c06781f913be053c53689d08fa71d5c46640c7818e1f4a53dc9df081629ea257c9df051612ba542c527115e058253dc28b093d29e6387880e94af1cac29380fa949f130c31d4a458a221df251ec9d30cce135a454cd8105e2360a2e3cbef02f515064e685c711521502515c051081e091a323c6010c8d22164d087ff110917764ef881513b908f62ee8d8283e3033c0f880d1047a277a18bc897062d26f6283814093531a141e3c9110c021f2a0f8c1f1019627320f8c9df13ba0f1c0fc8565019621ec45a89a703e1053e028880c827b04f40a74937823213cc4de81b48d830fcc29041b1836227aa347c8050d81198e339883e878f))) (q (ReplayFast.packedGroup 6 0x6fc4ee835b07ee08e40cf81b307be29a41568097018e0314192802706920d0c0f382fa8637130c25b8aef13b90c5e6f68ddb04a230f462341ed8cd60c5a0dfc9dd0e1e130c577844081cb1c3c4cb896308a9031e44987d70f55025e44e8333005d01ee03d891113b62bbc4ee407b93be0f5c38783c100f61b7c3ae81e10002276a03dc3c10472014403d86e10156261c0df89db00a208e44ef83d700021a140ec82ad13b901ee4ef842b09861c3c05787cb088207b403d889705961bac33687ef007e106c3db80e480f7130c4ef842b07820f5c38781e113b6000424c89cd0882193c21f87cb03da180c31f82b900a20c7c49e8945018e277c1fb83270522276c1b084c30472014403d8539101a277203dc32704720144192831b06920d0c25687ad08120e5c04b83db00f606cc18240c788c6106c3d587b7018d0c7e21f836107ee0ae411c870f0772167418f832505220a4c30d821b041a021c4e6834313ba221c206844b00be0bea0dfc3a112b227740ec81be896f17ec31d864d033e2772072c0e510a512b63da8a8c893310cc0f543f78ab20fda215c2b909861e2c3c2842b01260f044d48713153a276a215c7870f0a1e2c38787a30eba13fc21989cd064e22741998590883327643f7808c87af1c3c1eb89df051624ec4ed81e112ce1b84055862b074212b21fbc9a102310f5e4ef828b0d0e27721dcc565029e167211ec23d0a750906228834904810e7627981948717255c35d42cd9a220b321bac9c7126e141218bc9e1102e25fc2418737140234c43ee8d3285ff1c6442d867885cb133c29140af818602bc31f41b19b02360c4af82f705e206c211ec64b04790b8e5bf85af16f90b3643789b0858b0f040cb403f912e00fa156c9df081a203431484a0854b35642da427788ee0f7a100c9df06da0f5a0f7c115071907863008ade837f277c40683fa81830304057803e8333180453f419392222b2a097c7850c1d04663ff838c81fb231c4ed89dd07722182071cad31bbd03363018920812f0bac42082e503f622743878590811b0b344ec4075823206d202dc66b187e062202cc9df0826127a01fc70f0b0500ae53c89d280431c343bd812f032d00364eb847315b500064c0878513ba0db423788030ed2183c00689d70002274c015807513b210fc0108409007e2744206870d00b60be40f7814900060dac0df839902a6016446d882e80b7210417282eb03f62274261858f020a0b6c57787aa807f2604010874b0296102403a802b000200343c2860f0ed2200c01f82db0fed00fe4ec803f06660de424c403f93ba274420689d9087e356461e89d313ae376c684836d08de1c3c02d89d108de15942a5803e80b7016c499893d0962175c26187f7007e09dc0e4800309520bfc171803d0c060dd202dcc0516ce179c606819513ae1c3c6c18d6d0966347463f85ed049a17bc1ea860b0906184c4e8843f0cce27742118ded08de0e342cf8d970162188442b892f109e12c45bf8acf188e06244f0897f140235e46c788bb0e2237cc29487f70d3e07246298a07097e344413b8d2501b603044e58c19013a358428b8d751c162fbc6c58199113e178201fc9870fee126442781c9116e0c6c2958003097e04243d585df0e26163c02d81fb007e0802010c07513b210fc015800d13ae274c33380010ed2200c4c0878513ba11bc2d4893f126a008440189810f0a1da42d4893500ea2764015800d13ae274c333800113ba11bc04b88b7115622d44e689f913a2274c38788b70986023416d838b020a03f42b28ab50b1d025e40189810f0a1da42d4893f00ea00ac006800113ba212c3b580c7081e0b6c3c288030ed216a4365889d13a6275c38689351286199c04b871305a61eb40a482e903f62a4410e86350d26151a04bc36d08de0f9a010c855096222dc45589cd13f21c3c04b89d30e1e200c3b487850b5224fc42a88b7126a183c1b6846f0aca2ad446284190fee0b6c01081c90ae2168c20f83bd0739025e1c589d1011b2bbc4664075930227743a7846f13a22bbc526402b93ba0db4237842108560b144e8840d00560f9c0ab867f070a2172015c6290951000600689810f0a183c3b4880300020254015893500ea165c6ac8c7f13ae376c6b684b31a1227741b68d1d13a630f44e8840d1c16175c5f784f30e1a08c452c80b7188e278c0c4860b13c2120c4bf8a011af2186460284f313a61b1c61e89d90572356449c83f703c235b42598d0913ba108c1b68ded08de347446d8515139a2dfc0fd8a0505be00a4199895716ce344469289cb1ac2166414c8621011a025c629402b801a275c01540978afe0c2a046ca051ab212cc68489dd084637b468e853f1322290c2ec86fb055a1c446f98e0309ee008c14a89c3056216ac6ef82a5019a14cc382402b93a617ec3868a3d0d69003601588030ed2236c4e6878513ba0db42378001012a038c01588030ed2236c4e680cb130e1e144ee800105720ccc1bc884b0ed614ac0c982930436003431489d3011a0c5c065846f00020a4c10d876905720ccc32f808d041a0cdc401870d0efe145449a81fb012d0c5e16d89a70fa1064e4ee89d108de0db436d40e393b21d3c03a894b126a038c3bf89d103261b6a071c9d90ce20b6c4ec89d113ba221c3d88896812f165c16f408d84662742015c8030ed2236c4e689dd06da) (q (ReplayFast.packedGroup 6 0x23ec2bc888086071c0c24f8a1500a202ec3ce8651086626a212bc9dd014a095c4e6872b0a4e22d432c870f0a96239c36485810b0a161c09f86b5014d04ee4ec8977088e113437986d70abe261c31387ef0da62504181836d0bf2244452587630bae216c09d444d93b225dc4e6872b0a4e22d417184c70b0216142c3882113460b2c2264257939a149c20689a108f2196414285890aca15742af825711ee15e22c4c6c114fa22644c28aad135915e615e89870c4e2a9a052c9dd081a19642e880a5130e15e44a08373021611e43c5849e8af302944cb899d12ce261c2e880b513ba103423c89d90666190c01541778d9a065a015c70f12ce261c32c802b1572203c1068a9712120b6c1b9895102ee162c44986b30af105de3d784b90b1205da321c4790f162204403848b0bd30dcc24f45b18132028427ec4fd0551163618785b91061132e4b3870d0cb21d2448a860f122218041998987081a0de418785b90982035448386e11062061e29286a4814b27742e8847904d217a2015c70f0c1e259c32c8ab9101e00ac16d858d0b0e162c449857b0a2602942d886cd0d66065c265809d030e13ba2f4c967042a19642f1c7530b1600aa2e8c9dd134211e432c83350ba2261c4b38807113225422e8c2850ba117864fa8a568bbf0db42068285093d172e12a85cb061d0c1644689748337066c182815d04721e922dfc9870ffe25622dcc4c10de116d626086a08b5f054c0d788308b530f3c35745a1899a170c2df44b598a614a4564448192d204ca106c71307cd00ae015820c880b0fb420283e6888712d43d6433d87e2110c19e84808b2f289c294459188de38d4705879a81c30fcc0704225844a190a2c1cdfd0f8a234c169457f84521eca079c23f081a291c29a83f901e515264cb87990a9115c608b8d108a47342468e84b31405145e395854b1042146c336451591122a0225fcd110cc90c36028830c896f1cb41c444ad93b62444315862d0f0112661f98860891f276c30089670e1e244451483c10f01118e0ae81a488c3047c4dd4455933a2bb2226c75908c107d6279892303e903062a5809f018110de465888b136510ae5ca85df1725106e386809b0146282a1f0c045033d0c7e68e8a0f063d01ee239807a87bb14fc4c88d131a4a20721edc31314850d0648889dd0ec60d041de835b148d0f5e4ef805111810ee64ee8a6906b60e1c523435d900a083a18fc4b314010c6e3338013041d0c5e4ef840d06b6175a0fac91f036900464ef81c503ea08cc00883fa837b1c8454381bc8117295c04542e395ce27320d0c40d0341068e206836d03450b0638689110c8d0ab632c851f0d6e0d12098c6850c8d045622684368157045409840a9815602a4383429d8e26289213cc4d30fe61d24413829c84a7158c0b48a8284a3026c0518678849f01442078246841b19dc4ba41f997de13cc571407b86ba01ea0f3c9df0f161e143d183e10d0a17d438983f50f9506fe4b487ef1071063633380ae828701440ae819a826314640cb411780522b5a07ecc0d159d030e6028a50818302840fc40b980a205ec01a40af879e11dc2cf406d8e0201b204bc12b03a2072203bc22d029e083201fc65913be01dc04b898701561b7c01f83cf149211dc00f83a1129a254c4ae89630e4a1cb4366838913ba1a143d1840d017203f40a588cc812f00fc1e789df149211dc387859d0aaa154454789db012e25244ee40978e5a1c9403b803f079e277c23b870f0b3a15542a88a8f13b6292426189dd012e29ac43083c10c7e03941f987a30742195c0638278812f277411c8051033d01de01f846f13bd00fe01f80970dc21b7c05589df015e2774366820f00ed02be01f823900a227740cf8a2502f501661458058812f00fc11c870f00a2025c4ed89dd033e06ac0cc409793be00fc1fa8a6913b9023646a8d590906023203dc2b900f5023671a88d50e6e3564500407b887e210a036c4d9039100fe11c80510986277c03689d9112e1b144ed807b0dc21b7c055862b0bd21afc01f82c3028616844e680b5022e123c129852b116e298436e83df0d0a1e8c1ee876911e6214c0c6824e80f701b44ec88970a1a130c38789690fde0b043a7807b011a030c06089210bea1d7203dc5fb02621912036c9df07ae347460282e317de28142598d6d00162b0c6068acf0f861c3c03d8e3507ee365c0f389db1bb6025c37286e70dbe31fc0df80030186248c0578921138e1c4c3018e0b13ba37b41ad842307be0d5c68483bb00da14a41288987055906fe4ef807b03ce276c04b86e718fe1b7c37283f71b2e38d41eb8d1d180a0b8c2598d6d00162b0c6068acf0f86382c4ee835b08460f7c68481bf0a7614a44c38317055b23546ac41ed939626ca0f3c70f03c2259c37080ab0c56261c1d08952812f01ec1fb8d9713be0f5c68e8c0505c62fbc50284c3096635b40058ac3181a2b3c3e185ef04721c3c02880970dc202ac371862b18fe382c4c383a111aa254c4a68d5912ce0dcc6ed83df1a120f5430584830636079c0618923138e13444f0897f140235e430c80b103da34244b38e351a3a1a046358c3d0052255c6888d25139635842cc88bb0b7107b631d8aef13b9079e29d8e0b1c6a277418681ec812f277411c8051012e0aec156409795de1b341e087a301ca1c3c261863f00a2277c396872b139a) (ReplayFast.packedGroup 6 0x72205cc02b139a01644ee835b015310cc247409d939a22d406a809d0eda21240c083ab090e029e12a878c80b301644ee862f01721fbc01589cd116a042c4ee80a7081a08343ad844712ee02943c58773062e02a422384cf021e0b92054c0f50eda0ecc451898704be1a3456380a90c4d03d64e684470eb62774206820d12ee03d424686270ef5043e313861e81731c3430080a502162774087862f05260a44222802b139a016445a83170f1610344b3820d0cce02e409c876d0766228c0bb86af0ac62b1c4ce899711f2240c47f88470b96121a09cc9cd0f16277418b89670cce03543ed82530c1e273433388c90a0204e40ac40f5939a22d406a82db0a3a03d41a84177939a10cc313877a8173029408589dd081a0f9c05c41598faa1f6c4b384d715060bf42a4854282732674397859e821f27744ec810b014a114c087815913f5043e4ee84a900560a2c4ee80a50cce10341068967060e1db43c5860f0272043c38741598d2e18c209dc8b5069d04e64e680a513ba180c2fc81590a0218a40ec8197099e1c0a087c9cd0272133c2668433021d04e626b89cd01aa137a087c62704a5042e4ee840d0056127c3c5860f139a042c342843282171c340f040d5916a1f42015c02b01aa199c09c802b021e2774053878b021504e653b8941130d03ce4ee840d0a6a0fe41f7823f14be03ca06ac0d506da277206ac0d50c5e277206ac78b005604e44ee8215014a1964386860101aa12ec49686ea82730ddc087c02b0c021c3451480a50a0603be4ee87ef0c0225dc563834081ab18044bb89dd08a6140c1a040a7850a1cc201bc98d021e0eca015c9dd027200dc4ec80a7155602d4206817713b2029c20680d50276259c4c386590f1603bc15e89131256265c01540ef8f1610344ec813b014e259c4c380d50cb203bc1b98955133a265c01540ef93b2029c5558979027210344b3865907ce03ba0bbca150f39057e0ae8ab081df02940ad8333047602d43008a91030a05ec0c180e701de068209cc9dd13b2029c4c38aab066610340af89d9014e261c05a86010e1a28a418d89670666103432180a502b6265c4ce865901aa0a4c1eb817705760af415b88cf154e0f9c31385251432061c0be81390e1a19643a4413983460ee41ca81d50271068e2d889110c020b6c04e84d70a8a1acc0c088310a8616e41a941878a4a2444300870d02c2061c38686590e91061e2c6809909f905de4c380b50c021c34514831b12ce2764199840d0c86132a0afc327057a17a4553413b814e261c5558335057a226455340a786660ae405380ab12ce196448885e2814f277414282570dd90296053846f014a0c6c23b86590f9102a63c4830f05b6110a053c0a5014e055c09d89cd13ba10341b680a9034608341348516815302940538157027602a20abc98711a904ee4d58333057202ac4ee80a70e1a24443ad89770cb2177c1698278814f27744ec80a7027612bc55540d585160ccc1b38329155502ae3c58787064d029e05280a7139a02ac05389cd13ba02a40d18269042a152c4e688b50e56196417189990b82161438785e10a2502ae18d84cf0abe1c0a054c36d139a103424f878b050a152c48886010e1a27343958659133217042c285810b0e293c0b287ab12ce124a053c9dd13b20ccc0528659016a02ac0ab878b050a029c387803f01520c6c10a89670bc5029e05289d9066602d4055815701aa057c05289d9066602d4055815701aa0a143c589dd042a029a0afc31b0aa9029e32c870f0aee15ec20880a682af0c9c47b82bd15510356052878b02be27744ec878b05260a1414880d502ae029432c82130d15057e18d868282af1964052840d06661c3430089110d061c1c18d82b9130e259c1bc86d10e920c3c2dc82d310621d4435285250d090356052878b02ae03544ec872d0e1a0a4c1488213014a0a1c19982b906f20a143c586590d0618ac0af817682af0c6c34140d593b20ccc052878b0d060c6c15c8379122218043868291052619640ab86e304fa035430e84db0d6a0c3a0abc70d014a0a1c315878b0d060c6c32c89dd13b20ccc15c8379016a02ac4888601081a261c4b383a112b2076428c8abd02ae1d242c6415f8ed21b0c3e8858b063902ae4ee840d014a1964555836d06061e1c05585590e1e044c446838d007e1c1c10684110ffa049c35640ab815627742548aaa8157029432c80ab0ad615a42df40ab830e2aac148815f0156029432c868a830f1c343008a29015627740528659030e15a42df41878cb21c3448886010f0e2aac455840d014a167c11982b5130e259c3bf87470da2137c18787d10b721da441881870d4502ae05580a50cb21c340f7856b0ad216fa0f7caab0522057c0528659050e216431581ee81571c343008a290cb2029405585690b7d02ae38686011452244411c87871156277420680a50cb209b431589670c1e16fc05581d90c52055c41885b90e920c3a136c9110c021c343c388ab1556029432c80d5050e0ad44b3826d03a20c3a181c9dd050a095e2548aaa814b268423c89dd014a0a2c09d89d912ee095c23c89dd095e029212bca7714a904ee145840d0cb204ec1b68a7a8277261c4b3849f01760dcc37f8950814b27742068659014a273445a872b027602944e689dd081a268423c82570f161e143c483030f160ccc23c85650aba))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce40f7853b013a35d42fd89211ac2301437b866503f231fc1384037806e00f4052424b904e20ac365424191be188a11ec8df1be908be3888622843f35ec6c842139af2185a0f7cd791b21078635e85f08017002c2f841d98d7a17ba0e6c00b0bdd068e2f685ee834338d4284419b9c6a17920ccce350495062e44e83cf10ea0c8a010c02113a5061e44889d6806b00d40cd418594ce0afa0c1c3fb13bd06062d789d082ff11544eb417d8932277a0bbc0eb06e90566386825082ab11ac12041458e36066209dc59513b1025611789d681130254044413788d20cf2094c41b13a504763df89de81f3037c2dd40f3879e220206fc1e50a09030e2938987088e25a43f7870d11b628643b488230d0a094407940a58a4e261c22389690fde236c50c876910460082041c447116a1fbc333870d14fa261c395852703e6198c36986ab0d721d0426684c101be13bc12a890b0dd604743d1403d806e0ccc00789db13be27741e789cd016a00f409c89db13be27741ad83cf07be10344b487ef0cce1c344ef89870ce2106c3218897079203e4462869b103e286201ec3cf006e199c00789db13be27741ad83df062e1c342068671007a31fc36d86f70f160f9c57783810b6603e444b403d9a3a003c4ed89df13ba0d6c1e783df09660c5c5f782310d7a2dfc07587210bde342433586050c1600dc4e680b50ce2261c6b689690a220ccc2068e0b1b2e27844bf8a21007a00dc1e789cd016a19c44c389690666199c00789db13be27741ad83df0e1a0ae421f80a51102143444b80bb04a203e4462871308120a3c1cb403d9c6a190c39b88cb0cca344450388971566271c6028a04806f003c4ed89df13ba0d6c1e7840d01861dec04186db0df20f9c01b89df001e276c4ee831717de020c1e7835b021e1c341ef899d132e1bdc09d86e9018600f471a8d590cce12cc6848d1d04621af47058d9718a629f429489870a4e17c436986ab0d7235b46028c0d0cd6181430584830e6e148c25a8c3d188e273c4918129113500de4ee822d061a0a4414980d702b622d4206835b0a4e1c0c03c862903b605541d08385006d04a60f181c8821f08c461e80b68107030c3bd84330e56253c315868507421da446d403d93ba277c1ad877b06661034000893d128a0ae421f8083043e0b9c1b583e9070600f2041c9dd0cde149c0ae808306d6236c3b68a5a818735644cb899d001e276c4ef89dd06b60f3c1ef84b31a12347418b8bef04621af43868e0b1b2e27345bf80eb1ada1c842f780c318fe1b6c37b8a5d05260a445778605187a182c6238483002238d409d87370a4612d406b80790c52055430181368187003c4ed89dd062e2fbc11886bd16fe03ac39085ef079e273405a8d6d1ab2277c1ad83df0966342468e84231bda382c6cb8ddb07aa182c24180c3027238d461e8c47031227842918737054a257c33289231a222b6408b40c39ab2347400789db13be27741ad83cf07be12cc18b8bef04621af45bf80eb0e4217bc68483d50c16120c6b684231bda382c6cb8ddb0cd6278429180c3001e276c4ee84231bda376c6cb89df06b60f3c1ef831717de08c45bf80eb0e4219ac4f085231a3a12cc35e85ef1a120f5430584831ada35e430c80b10c42265c4ce870d1c1600042618129001e276c18b8bef01d6043a094cd110cca35846ba859911761c446f98e0309ee008c14a89c3056216ac6ef889f1b1604a437986cd0d09030e71a8737054a257c33289231a22030c503413b92be1304094401193be0d6c20286db05220a4c19e80b5081a0ae421f82410022186c196844b044904e61ad82b9087e0b9c47b412993b60d6c6c08d83112a257c382886706d6026c019863f028a1c4c1ab410f940e30f46234037806e0ec203cc2bb00f1042e0fa89ba81c30d6c20680e081eb0e8446840f3916a1c34293872b159a159c3b481c90e5227dc3ba85f50c8903c6395854b0b41039e70180e681df22ec6b087111aea37cc6c58e03113e039e27b8ddf004616ac0c540bb8e1a130c2868a4d0dd6204c41487db05fd020e4ec808314320be43f4408b8252022a05cc24f061d00ce6c08d830a7621ac019400f801e277a056c27f139d02a617780ac814f27342938486814b22dc45589f8813b14ec324823c80b3342425f400f801e11bc23c8157001e11bc333847912ce1abc463847700b221fc0094059801e11bc333847912ce1abc4ee837300b2276419989cd016a0294079840d0a6a06140c182b301cd0166007846f08f21c343008a290635003e007805906e60294077402b82521c72007c9d900b200ac4e689dd06e20d6c05d8667110a003c145879d051a02a2007c05913ba0db41b989d90cce259c3578997133a221405d835b06e20dbc052815b081a00ac4e688b50172003c4ee805912ce199c1ad837106e600ac4e6878b0c52183c0ec8911013a133c266870f032e17e4129409d80562734381854a801f18243ce8985057a07340078651158e122c028897d01e202743c2810b0bf2158c0538967133a265c4e688b500a225f4078856302fe06043c8854b12fa01444e688b5139a17143b789ed01ea14c2053c13b0eda21241d5848711f2029a085c9cd032e140434784fe813b25f44e688b512ce035404e87671092158c24385ff073503d6422857c81e327343ed87d507121c24393874d01e2) (q (ReplayFast.packedGroup 6 0xf5433589e1102e120c6028a05009e261c15682070e1a061c41880410c2602c431085911c06097445d8739059a281c4e38c19124613cc319842d0eb900860b081c8803b27340278987055a1c3420b85470e7a03b4081801d14ca058400bc6550391004600b80a5002e00844ef801108de055a008c9df002227744e680b5002e003c4ed80210272055a008c0170042277c4ee86670666003c4ed83170e1a10341ad815708de260415c898706f200c43958527093e295c3bd86d30f16004431582c310c20e043a040118fe200440614031801e276c00b802102ae26044ef833305720de44ee846f130e27340558aef0175005e4ef8017008a003c4ed89dd006222d43bd81f108ee0d6c36d822d061a2184202806f13be2774116830d116a1cac1ec406f85260a4406b878b026e11dc4ee815b066610341ad823f00f218a40ed867507420e141d883b305462634227876d0fba089440c885506860bc41ac4045806200843bd896b0c560e8401b40419b02360c38282f705e206b201bc8b5006e00f63b487548063277c018847718fe003c4ed846f13ba0c5c5f7823116fe03ac39081d91ada35640108d1d084637b47058d971bb63014502803d13ba003c0be89da807b342425983d50c16120c61e80159a12062462389e10a46084c0f780b11ac2188433281a11a2209ec00a81168063003c4ed89df13ba10344e68017187a02d409c835b07be35b411f823b16fe056c6ac8021062e2fbc7058d97130e00c403c86db026e29a42028629037216dc1c283b1089e07744058224806334742598d09046203ac39081d9031218143058483188e276c4ee84231bda376c63f89e1180a148c4bf8a0503de02346b08d811b06225433282f5036a15c200bc02113be005c018847713d100c64ee89df0cce005c29389870e561aac369800f13b629f445a802106660c5c386835b0ef600c4199800f13b6277c206835b087e0ae4000849f05220a4c01b81f1026e186c2ad821b14d21014228844b044a01bc17482eb00fe0e442db8abc806300f4020872b14fa261c0f985270d4a1b4c45a870d13be10341ad80310db608cc577878b011628ac41885b9061d00c63868031006e169c3b4878501a9010636d8aef008222d426685b5014d01060e487670eaa02741d0807f142500f62fa868101e900de38680310aba21fa00bcd590042277c4ee800f13b60c5c5f78231084637b47058ddb16fe03ac390866b002e11dc2378c7f12e227846028a05187a00f200bc9cd130e356402080170222011461e8d1d001e276c4ef89dd06b60f7c259831717de08c45bf80eb0e4219ac629852903c23424302860b139a35b405a80210cce10347058d971bb6311c25a897f0a4600dc0088101011a14ac20086b5068901064c38d59187a347400789db13be27741ad83df09660c5c5f7823116fe03ac390866b18a614a40f08d090c0a182c4e68d6d016a0084199840d1c16365c6ed8c47096a25fc291803700221b6c0468291052636046c188950e0a0bdc17a836b02a61a9c1d7826504d6117c22e808706460b4415b813d00820b3c1cc4015833200541d484f70e0a23aa01ec52918a634746238a07063e181c241803c83df084c6ba80b103de04a631088bb017b068412e808384f6380c095403d9b2e35b410980b10c42068413d819909ee380c12e88bb0e7207bc6c08d83112a35d417a8d61036a0f7201bcded13ba108c68e84b3046203ac390866b18a614a40f086050c16120c10980b10c42311c63f8a07180a344450286651ac235d40f788bb04ba380c27b8023052a27142d58ddf11422a546c08d83112a176443681f50556286a010c9dd079e00844ce8997006e00f405289df081a2734022882c807b1fbc001800f13b6277c1ad83df062e020c4c389cd016a04440948719059622dc54c8a17109d008661e800f13b6277c1e780211ada27740ad803d1ab200dc00a835b07be199c18b8bef084610346f68e0b1b2e376c12c85fb004a08a41e7833306b610fc09c82b912660c2c05e8a9109ba18da114c2571b02360c17b82f114d2101455783f1045109664ef83cf1ada22d46ac8015000627741ad83df062e2fbc2118ded1c16365c29d8259002a277c1ad83df062e2fbc211840d1c16365c05a8139004a095a12cc25f079e0ccc4ee840d06b610fc09c8307057224f44a2830b017a1db4258863702920964175425f84ae08b436d86f90dd20c343c58315061d095e11880b703b212cc6848d1d18fe29641ea81890c16278424185230c261ce412ac0b111760946310825d049f06847018135852a04ae27b8198804300f401b8003001e276c3338a7d0e56261c36981c90a4e261c1998020813b21340b08869057a0ba2010c767116a21340b08869100a0af4401893105d207ec010403d806e277c4ee840d139a01144168d591a3a003c4ed89df13ba0d6c1e783df0966342418b8bef04622dfc075872103b219ac302860b0906314c4e68d6d006e000c4cb899d0e1a108c6f68e0b1b2e376c61e8c4718ba12d429182130162188401e83cf1ada00dc001800f13b6277c4ee835b07be34244cb899d0cce1c342118ded1c16365c6ed8011126631fc5038d110cca35846ba81ef1176097470184f700460a544e285ab1bbe228429d809d0d6a17ec09a812b0ae500f60d08295033213dc701825d1176) (ReplayFast.packedGroup 6 0x4ea13ec21f1175045621d811484f3277c145846f13a212a44ee4277939a149c11c88e50a821aca13ac1ad1bb109c62ed89fe843f27c410f426d9ada084a09dc9d90fde04ea135c7570eee1e9a114c6211aea087c506822884cf2d9c5be81e713f9099641a89b084c3152c38a84bc84bf09dc4ef425b81a60b2a01ec8b5100600f20d7c07113bd00864c383a1035e0082001cd811b0622a400182f70afd09662a6811883f31e2c36d419597de2d9c0fc819484a3152c128424f8b86093a12bc5c310350946395851a849f13344f742498e4a12da120c7ff130e16b211ec72b129d08a612e8e03152a2792100c9df082608020ebc9df08de075a112c0b703b1086e14581f2840f37b46ed89db1ac635d410f88bb04ba380c13a85ab1bbe22845178a9484030a2425041f381960d1c24441b39ab206ca0f8c43703df084c12a81a3148a1ce2073c22f04ba039a0f3cb6715a1077645d8ddb0c2a228414c80108363377c11e81b103420a543e68198824737b412a41218eb62444526407f972a2e4c0c8812102461ce445d807e836f228401189b51bb206b401840239bbe08f40d880a5004506d62918059036735840d141918a6610ac4af412b91760abc45089b50322189421181a11bb22a84052812a80df090403741b19bda18920d7c0a10132261c1d0851f0ee22a641e94195832a16f20d6c42313b9041e6ed89db13ba37b421181068023376c4ed8ddf047a1cec27b819900222a820d3cd590346358425989ca820f356408341a39ada084c6ba821f04a9064645d82af048226d40d08e0302562a820c3c7ff12d905e63ff898711b9058e4c3816282d7261c4a0407f93ba37b41e1807e82c71fbc4a94161881e00aa0acc1a704660f820a8c47713f504f64c383a111d904460888d6082732df45618c0501f904d66f689dd13b6376c2118250805722d4015412983322a82088ca0700b1041e68e8d6d020d03ee6c08d83112a0bd40da80fa821f077c12d410993ae06e44b041079a220c7c69281ef1ac212cc4e541038966347411881e512e2182c24187210cd627842918615016234245028c5312f6281c02c8d61135e22ec12e80310c4a0f2c0d08a1d052a286c0cc85db09ee22840c78e04809f068402740ad982e30640db81b5036602b2080c97d004d03ee29482aa81eb097470184f70c2a22840588ddf048237c421a40ef915e1692076c4d30a2903360a981af0339011e02381e481770d7c32940b582c61e543c7816b02a2168a03ac53f00ea27f201cc039001e275c23984af13b9025e09686a8807302ec293803913be003c4eb847113ba289438984a90f16080405f82910526086c3f58337130e030c4b9865b019a1ffa01cc00f13ae277c23889dd040212cc68484a90f1628946f68e0b1a3a35b405d8c811b2e02fc12482910526125c61e8bef0436043c33587eb066e2b840d1852715d627843028b7d003225fc0758a21188e281c02c80b5042600e416389870db2025c4ed8ddb084602c432f87ef0c4203b46ac873901dd00e600789d713be11c405f89dd09520a44149821b01762bac293878b06da22d432f89870eaa00e4352876d0842214204bc5270e2622d4300896701c6197c20f81fb01f61b4404b80dd0ece159c3ab833f109a26940bc40cd845a149c11c88b5019a200407d81f30e5221dc3d540ed8a4e36046c1883d107621a4472870109be035626680d481c71dd4394863a819b298c47240c3916a1584267853c8177003c4eb80bb08e2277a05ec6b50cb902ee00789cd13ae02cc11989df0e66071c16a818313b902d625988ca815b0bb417989ea815736046c182f105ee1d82053cacb0a5a0b6a052cded13ba380c7028dfb1bfa11f46f883cd01c502766ac89d911422a546c08d83112a176417a8ad51485023e4be88d4811b0e7c0668398802f099c00b408b8bea2482007c00f07ed021e6b681ee810718544d78299025101fe31080bc80df0684041404f825609ea023c79f06bd000e0d8800300810116075879f015900de43681f4806318941274023834204d200ec5510d9900460118625045e108c6f5400f93be00444ec800f079e11bc0ab40199a3a12cc305400f93be003c4ed89dd002227641ad83df15de1fbc4b4850b0a1a13ec0f381590cd9004600789db13ba1c344ef835b0cce00443f68019003a0f3c3f8862b0c5a0e8401b401d93be0a2c270401993ba003c4ed80110666277c206835b139a02d41a3804f06ce0c84233886107da00640238261011e041c52f86a68033277c00789db13ba0c5c00887a91ab21fb463f8bef04622dfc075872103b20d6c4e68989050234241ea866b13c2205c241833306ce0f3c6028a05051602d447d82bd11a225744b1852918a635b42118ded1c16365c6ed80191166229c44d89c7140e344416681ef1ac213c44c88c3d0a7d00664ef89dd001e276c00889cd1312013c20680b5130e0ab418b87ed06660d9c1e7866710c2081c1f6835b050235b415e8321068e2fbc2118ded1b2e376c00e80310006006408882c9021208e429580fb004100c63d48d5918fe08c45bf80eb0e42076468483d50cd6278440b8483079e199c6028a05139a013c2068987055a119c01881530e0a184c05886210b22380c12e88bb0e720b3450389c7182e06440fa40318c561ea46ac8c7f046203ac39081d91a12))) (q (ReplayFast.packedGroup 6 0x1b3405a80011342365c4a18a93126601ec4e880f7113a017c374803f0e5631fc07a870316fe076c2fa856d064e18a434880c509b201f202fc89d13a20c5c34284c3081a24f44a28a9306c21c3c23a83c5124a1b6c0fc8aef03160824430829105260f041a182fb139203d4028805e81ef02644ef800d13a6006c06989d1098611d41b0870f019e18c403d80f705b607e415140d38132277c00d800d13a60d8423a85510de6277406982b9087e0c2c00d8099001a27744e989df15261b942a886f3016a00043ae80d30a962dfc4e686f918fe153c4d08d97127a01ec368807d9a3a12cc68489d30a522d9c2f38c5303c20f54305801b08ea27746b682b90846076c6f68e0b1bb60d8400689d1180a103418b804717de0f0439084e314a619ac0bb862913c2281c03e897f1a2201640fa8a21086e09b40588621040e290c4c88c3d0a7d034e045831713a102d600d8099016a2742067c9d9051e143444b80d2816b11d449d407b93a2274c00d800d13be026403d800113ba0c5c01589a88133274c00d8475001a277c04c89331342250c4ed80b5019e274409d89dd13a208ec4d582b9022a0c2c512840d095200ac11f87b3087a0a4405c8a6f066205bc29c83248277274c006801b08ea27344ee80c1116a0a7413481710b8613341df40cf86da277205ac12f12661c3c379875d069617e451e86988133277400d847501320ae44ef836d13a6276c14380b5001a196438789d1144a0a7420684a904d20a44152815513421b3405c812f07f2089c067800d0d09033e1e28239007e05bc47e8539032e28c4231834a816b27744e9800d0cb2006c372847501320ae44ef89870da20b6c14385590a9e152c4e68a3113b61bcc1e389d1144a0a74206826907f2055446681a50ea205743ae834a8133274c4ed89aa80f711d425789dc801b02644e9800d003611d44eb83a3139a1bbc4ec807b13b9026600d847513be00344e989db13a203fc3f1813b13ae0e8c067828913b9003600d893d1286251c499847513a602640068ab913b6274418b89dc801b1c6c26185fb016a037c4e6800d13a1037e35a852713ba1aa44e88aef025902d64ed8563122210c204cc099003611d43f589d08133277c00d847513a602643c580b506c227444c5849e816b2734293894504e624f44a18947126611d44ed8185116a1e8c2fc81690b860a0204cc9cd0a4e382c2e48b7d13be320468489d30a522d9c2f38c5303c20f5400d893d128e251449989d708ea08ac0b08bef0e36130c37781e501be35643908a0718ba19ac6888a2710de099440b8ae504da075c68e8059096622d46b089d1180a087c4ee842301322bbc6b680b51bb6029c61e852d1bda08d414c8d97050608a20ebc7ed13a105861b083f503ae06140b085348457006c4ef893d128e274c4ed89d1013227720b4c1c902d227741b68592820b141c28f858f020a2862104c9cd0a4e2bac24a86d4830b1b4c11c820882e3276c33e81c90eae05c2067c0d1019e166a00dc9dd13a6061433389d10056006c13c89df0172276c000846f06da03643ae8aef078103d63428689032d036e34281970f4623f206cc6a303f200fc57786830589022e38789d9051e143444b89b712d228fc40880db011502e609789a880571544366401b93ba006c4ef846f13a60614333845306da00ac05c8667157102e64ed863109022762015c9d10056274c09d801b13be11bc1b682b9061610f408a89d1042a09a40ad840d030a0fdc152823b047e069444384a9146205bc539402b862e276a00dc9dd13a606144e886670e1e0c5c4ed89670e92277c4e989d104f2061418b89db02760ae4143846f09520a4444383f907de1c4c6ec8e0b06da09a42068d1d096634245b385e7180a011c39081d90cd61814305898707ee365c22486670e1e0a9400d81550ba6100406c89e901821cac45a852701e200ac11986a5017103665bf84f9138e12d44bf8a21044e31fc5038d1100b210dc06c8d591ac2087c45d80f50456267c15540f589ce05bc56e853900fa249c6b68d751bda03d206cc8970fde1d9406c82ca844f053c11382ab94620ce2152c70f139a0f442a5828d0fa50a8e36587ab08121c4c4b783a50a690a3e4ec889708310a1e21d844b0f0506164eb847304f2274c4e8828713be1fac3f180ff139a0a3c0c289dc851f276c09d828913b906164eb847300f6276428688970fde1f3c38f818506f90a363ea82db073626f2144c2b901a2033c1aa89d1045a11cc20687b3121e0094185806100a610f402a8223044205cc0b685210cfe21ea143c9d113ae11cc4e9865f0fd6273414386b513ba28943898289062e261c293871b0986025a144c65f1572276a143cd0913a632044e88b670bce301402389d708e61fac5be89cd0b92079c4bd8a071a2209e468e87210cd627844bf8059086e12cc0ec83d50c16288414389dd13be0d8413c89d708e61fac4e682591b2e261c70589d30cbe103413480990846054c6ed86ef1ab235846b6821f1aea22ec6f680f4850f27444ef89d3130e197c4ed89dd0133275c23987eb139a149c45a840d04d20854143809901421b443d08aeb146a153c0288aba850f273445a82db12ea233453387570a260e6c140c4cd0a62153c39a427f8e36248c0fa80a100d9054e45a853b08021f6c266815307760a8a09dc9d90a1a) (q (ReplayFast.packedGroup 6 0x2d9c6b6807f0e7228740568d8081ff199c3e484c313a20a2c36687df003e081450f83a1029605344ee88d114d6258c4ae82490f5903de00d804313b6274c4e689d101e7152c38786670e5602bc49d40d393a21ea2064c47701961222062c9670e1e225c3f7850d118604cc12d4031948635842ed82710061013e145840b009e127c4ec837312ca295205acd6d0cca07c203fcd6d00fd00ae5b381e509c6271c62e8d6d042600ac12a89f30e7206442e740a59ab235b405281a68133233c36d404f868e0a2c2058489093e031406488ce8063087c13688bb055e00c40db81ad079e3764027404393ba026405a89d1081a010c261801b001a04bc33989d30c02004c06885510aaa1bcc3a1815f058103463008673025e274438a84c30d9a1a1416083fd035600fc41880b98d12246a009c67300261f2410740218ce61dec01040b58036014a010c8b50a961c5453e80f10e56149c22b8020814b37ec6fe847d124e17ac0ef806c8133274402189cd0036029418b8098814b014c00d40998a961c544e9872b12ce180436684ad07f901de4e887150c5617dc5208a7f03561eca021c9dd00362744021812f019608cc478840d00ee01ac0ba89d31516067c0ce84ff00a2057425180f480ef006c029401d803a02e2029c9d3151613fc05c4043803627343bd854b08ee2444261814f116a04bc201804313ba274400d8077139a10343dc81750132274a021ca7d0e56261c29382e3008609441b4805304d6190440388e3113a03ca04cc43301710256058802281072a944a9401b8036274a040c02309661752027c26d043e02c445d825d0c4a0294027406f88ee20543174031936a00c41e7806e80a7200c1db83a08037014c44680810f0e025400d89d713ba020c04a809900a5020e08c83cf13be1c6c4e8822d010502662a689cd13a21f9c4ef408180a6025400d89d713be11dc4e880ff0632020204ac09513a201844ef4095930e197c02987ff111a006c4eb89cd13be11dc04a89df07ea277443089d0812b1c6c26180df150a1192041c4c313a21ecc577802f0bf6193431d408193be275c297836506c622b44b089d080fb05dc088406193ae11dc56d40538036275c4e889df08ee1fac03e806101fe1f8c068805313b901864e889df13ae11dc3f589cd001a006c030807d0dde3564261871b096632046848b670bce3014023872103b20f5468e860b03ce2df42e4897b09a227844bf8a21140e197c4c38d1100b210dc06f826d1ac2087c6cb88bb055e277c23b8e0b026a27c4039407d93a20c5c4ee406193a2006c3f689d68057356468882cd005501566f68ddb020e1444041405393a208b44ef87ed10c2243c20687b3004a0fc4029806100aa088c110407b92fe280413681ef04aa272c39c8d25112a042c688406d854e10044e5806c80e727746f6835b081a04ac0fc815280db358439c8d7511760abc0db405f8cbe24344b3871f0a5a2ae409f80dd0972236431384ff1209006e00d888d001a276c4e88787121a01cc1e7805f0036276c00687870ffe275c4e8888d12ce044c32f898705ba254c4ef89dd06e621e453b89951336103410684b90aae1eac3ec8adb063209dc19b405f898624440b2806d0fc6017c4ee406d92221804261871b00e60f3c3ff89670cbe261c036895113ba129c1b982390db60c6419b4073825e1ffc1c685570aa62464107405f93be274456d896113ae01f4039401b93ae006c23b89de8037277400d809500be275c4e8822d12c2082c039c0d113a217cc11689df121e10343d98535004a01ec040807300a60ffc14b805480f710340b9816d07d616dc43d401b990234242948b670bce314c0f083d5001a197c02f8d971bb2276c4eb89d1180a011c390866b13c2205c04c8d1d096625fc5108987025e01ec46489df1c1627746f684770fd607e420689cd16fa079c10685c9086622d4262897b0c4e006c05a8a0709721f1402c83a7119606ca03dc00d130e276c04c84b3190234242948b670bce314c0f083d513a2301402387210cd6278440b8d1d12fe288432f8d9712ce3764357816b079e35647058adb0a4627345be81e70b9222d44bd8a0700b2358403d854f003602d43e28ded034502d612b89cc8133275c4e885f300bf275c02f847713bd01f64eb881501fd017e02f89df13ae274407f881513b9008e6ec89db1ac6087c6ba88bb0046228454d827080bf277c1b989d700be01f440a89dc80fb003432f816b1ab201ec4e687eb13a101ee2e48c811a12314c5b385e70a5207841ea84b31a3a182c241800d130e276c32f8e0b1b2e37644e88c050fd604e40f38b7d0e6a2bac390897b099a1b4433584b5140e1f14291805904da35846f6821f04a9017e006865f06e6276c4b3898712a226ac4ef89d70436017c40a89dc80bf277c14588051006121445b89d1139a197c4ef841306fe2bac1f1824307b2049c0a18173078d00ae69281a68037141c2e086d1123a0502006c07d13a600344e8807b00be1c3c00d847513ba02644ef840d000200ac2eb84c30d0a2bbc220409980f6006c23a893a80fb01ec1b089de80f727444e989db001a1c3c02f801b13ba199c4b3821512861d3202fc9d3003600344ef809908ea0d8438780d3019e18c402f845313b9017e4ee8099003611d44ef836113a6003438780d3019e18c422882b9050e) (ReplayFast.packedGroup 6 0xc3308c5300b6261c07989e1139a2dfc40b8483006a0f3c23684670076001c03f89da80772fbc26180ff09c6153c2a88e0b02ee281c4ee8ded1a220b34211835b04da021c0588d6109e200ec11c80570da21a1451c8809094e05340a582db119900d64e880071276276a014c00713b61fb44e8402387ee275c00389db0fda2742003c00707ee001c4eb89d312ce000c33089d10be60dcc16e8986800f27440018007004607fc4ee804e80472774021800793ba0a2c4eb800702a211dc53b844916ce179c61e8c81016e27640f989cd0b922df4022818913c2311c2098e0b00de264c53a8d6d1bb235645b385e7187a089468483d5102e120c4e685c916fa365c4e989670006198460281e700522b5c68882cd04da02c40268c530a52261c29380831322254427888070046279c2e380e900690136519804d01ad001e6ac8b670bce30f41128d0919020f5405b89d708ee0a2c4ec81f3139a17245be80450312278440b84830826274c4c28d9712ce000c3308bef0c021c6c602849f1c161fb40e883731bb22ab41298d6d046a16e44dd83130f72344416684f118a609b429480070129013e4e98043079e004a021c4130006013c021402d881a18a453a802d1325020e60289d1139a1724133404393a2261c33089cd13be152c3958527116a0a2c381899910fa073c3dd87c10f8e295c24e83d10eae23343898909130a08dc4ad85a88037261c4e6854b107e1c0c0ae8051048e0eb44ee401581062532006c7ff130e0f3c43181788007277c00d83f713ba27440018043062e276a001cb670bce274460280470e42076402189d3003602b42598d1d001a376c4ed8d971a122fbc2718003079e11dc0ab8c7f1ab20f543058e0b090627746f68423187a35b400a40038006277200fc6670f921b340bf8a89003e08143d1813d0742052c4ee88d114d6258c4ae87e0802f2d9c0bb89c716fe030411a400393a2000c0508ded13a2041c05684b31a1234745b385e7180a011c390801b0006154400b84d101221be463f89e112fe07641ea860b1442152c5bf800d1c16010c4ed84231bb6365c6ac85231ada01ea050c01b0086276c4e9800d0cce05ac577812480f709b412a8bef16ce1ce46c08d83032221b403d400396ce179c4e88c05008e1c844e980ad0d9a1afc6ac800300b6005c05084b50a45028602189d313a2003436680170d7e356405684b31a3a34245b385e7180a011c39081d90006016c302860b0906024470589db0846261c6ed8d9704da02c4050804313a6003400d8e0b132e26744ed835b0986199c3878d970dd21bdc0fc8aef094e031c31f80331ada1ce445d8134814331fc50380591ac237b40d140178086274c00d89d1130e30145b38bef09c6179c023866713b605dc4e38b7f124603043bd872b0a4e0322001c017000630145b385e713a2011c3908c3d0311000e4f08c7f0086274c35f801b13a21b340488e0b081a276c1ad84c30e1e243c37b8aef0f72014443084050782110432a80db00060284216401793a61afc6ac80ad09663474078860b0906005a078cc0516ce179c4e880470e42076414d8c3d0311005e6f68d6d1b2e00340218ddb0036024470589db0846274c35f8d59015a148c136825513a21b344c38bef180a041c2598d1d0cce1c3c6848b670e7236046c1819110da03c44e88d811b0621b4434840d0dee2bbc00b87b881e331fc03d8b7f0ef61cac29380f10191024602189db06b6108c00689d3003627444c38c0516ce2fbc27184c30bce011c39081d9015a12cc68e86670e1e376c6cb8d0902ae3564088854b0aaa2dfc0bb8ded09a2181430584831c160454006801b0086274c4e881111c162d9c2f38c05008e1c845f784e30a962dfc0bb84d11bda055c6ac89d913b6041c0568ddb1b2e042c2aa89d1081a276c1ad84c30e1e2bbc37a80250f720f0431e863f088219543ae83a10c0606042168091021d042e63f89e11ada12cc68e8d0916ce179c023872103b22fbc271817709a2181430584830846148c085826d04aa1ce46c08d83112a064443681f5187a0a8208ac4b50a46068c6b08059140e31fc37381f915de1b4425383c105b61d7409e811382961eb2088c01b001a010c4e989d102ae276c1ad89870986199c38786cd01b22bbc40187851012052c07288d1119a25747058861080a1f5400182490da2129c16d40038086276c1f88ded1ab227644e8842313a614a46028b6717de138c2f380470e42076408380ad096634746ed8d97001a342411f8003187a311c0c486050c16120c6b6803d0c262dfc12a87390a46289c07c839d0051042e6848d111a3a25fc05a41078036010c4e989db139a03044e880f78e1e27342a5872b031a199c4c387030a4e10cc07889dd099e0c5c064c70f09862bbc1e08197085a1ad409686b0815b010c4ed807f13a2010c4ed80ad079e24ea056c00d0036010c4e9870f01ee034c6ac8b670bce274460280470e420764684828b068e27640648c7f07aa276c0798b7f17de138c0bb84d113c2205c24184c3130e104c3338ddb1b2e1f24250846d08ce03fc2a7855113ba37b4211841518a6281c68882cd04da02c470580871ac2275401d823900ae1b44315868514d6287c0a5814d0f5a129c16d407f93a20c5c4ee403b9bda27742118621034209ec0cc84f71c06097445d8b7f0076)))) (q (q (ReplayFast.packedGroup 6 0x288400b802713b9005e00384b31a3a34244e9852916ce179c62981e113a23014023872100b61814305802118fe27844bf8a210022277c00d801d1bb6276c5f784e307ee365c35f817f1c163564291826d016200ac4cb8017140e01646b0821f117604d2013c9d3002200746ed89db17de108c6f6800713a62d9c27180110a962dfc0bb8a071a12344470583f71b2e02d200bc01113a6000c3308b67138e05dc00b8c1718322dfc0f180270e561ae4511402b98fe004400383f71b2e274c5b385dd00522dfc03e40218022274c001866113a2277c00d801d13b6130c4c3870f0042155437a86e70df21b444ee8aef06b60f0422081f90eba287c16d81128043277400384b31a3a34244e9852916ce179c62981e113a23014023872100b6181430580110d7e356424189df003600746ed89db09860fdc6cb870f15de108c1ad80e503f2031c01086f7133a382c220863f006630f46b68c470c2612d429187391bda0952010c00713a2000c33089d30022277c00d801d13b60d6c0fc842315de12cc68e8d090a522d9c2f38c5303c23014023872100b6181430586bf1ab2120c3668ddb17de138c1fb8d9701b220240a588cd1bda382c3ea8017096a317461e85230052358402c89f3010609b412a8d6d007a1ce45bf8d811b06225401b802a8037274400d89db00e2277200dc9d113a600440018661025e277c30080210c0227444ef812f0cc207dc035801b0d9a1a140a281ab13ba2744206819f1062014405c4021802600844e680430aa215543798743028a05740d589dd081a20c2021c01113be27444e9803b081a277201dc12f01a21b344e68685047900be2178974805b37b46ac826d043e09c405888bb01cd00464eb8003002207140e38a3713a22b744ee40238a0e1fea002ca431322065400280748023275c008847713bd0046001866113a600444b4850d13a2225c261871b080e087420e816b06e6277409089db15de07e4336401193ba277c00889d7000627440168d59000e12cc68e8c811a122d9c2f3802317de079439081d907aa182c24189d913be00444e88c3d03122784291826d188e275c2068ded1c16274c38d80030cc2281c68880591a4a358401d89d104661c6c6ac89671222180455c852d149e00bc0668d971ada01b201dc9db1bb6108c2508aef03461e2c6cb8acb09ca0c4418084df081200ec2fd887309ae07ec16f403b95961ffc44689d3130e1c6c261810505b500b60dc81bb009618a404c402393ae000c01181bb037228cc00889d113be00b44ee40238046276c4e8831713b900be3c383048047275c00880cb13a6356400384b31a3a32046848c5316ce179c29481e107aa182c2418987000619844e88c050466011c19d8c3d0e42016c62389e1140e148c6888d250046259c446878700be0b72011cd9704da274470589dd1bda056418b8dd9014900464ef89d3139a17245be8d591902275c003800316ce00440dc81bb187a18a401180030022275c0dc81bb0c5228cc4e889dd13ae0474037833b02e61eca011cbef01f20e2c02c8d61005e001c6ac89d316ce179c61e80b717de07940c489cd0b922df407c85970a46087c2598d1d1a1208941ea860b090609b438d84c3000619844b384ed1222274460284d50a0e382c21c82db0076365c01184a1081a2772017c9dd13b60d6c36d89d0804722ec1578d591bb2008c0d8892307b609c2008c9cd0b922df46ac8c8113ae001c2598d1d13a6000c3308d0916ce179c6298529130e07844e88c0507aa01140f3860b0e42016c4bd848313c2281c291805904da358410f8e0b1ada35d40218bef09861c6c00889d300861c6c2618bef1ab2001c6408b7d16ce27342e489d1008a30140f3897b140e01646b08d6d1aea382c2f3872100b62784291821f096634746848c530a5207841ea860b090609b4293898713ae000c330802f1b2e013406f8072809b001c6ac8b670bce2df44e685c913a20114390805b13c2148c4e98c0503ce25ec50380591ac2087c2598d1d1a12314c29481e107aa182c241826d11760abc300896700061984040804d1372225402b401193b6376c06f8299009e365c45d81dd002214ec138892315d1015e279827e8087274402b8d6d1c1627444e989cd000619840218d9700fe0c5c4ee407f800e35646408b670bce2df44e685c913a20114390805b13c2148c4e98c0503ce25ec50380591ac2087c2598d1d1a12314c29481e107aa182c241826d11760abc6ba8dd9036230f404e405793b60c5c4ee404f8a4e261c45a89d3111a1ffc3c3854d08ca0a3439f81670f5d01364e9800716fa2d9c4e685c9180a37646f68102805f24444e9871b0986000c330888d0f0e15342088097005d010e4b389d713a2261c219888d0f0e0b7443c805f14ee030c18c833a80771e1c0c94007800e00ec06989de807700ec4eb847713bd00ee003803b13be1ea44e8403b8076000c4eb89d3000e1c6c33084eb13b607140e3820113a100ee00389df01a6274c0018661000e05ac1b989d10be6275a003c00713bd00d611d88f50a6d00a64ee8ded0846021a011cdd913b61f140914007800e11bc00384af13b9001e4ee8023005227444e989d7000e276c20a89cd01e5008e0148c7f1a122d9c2f389d1180a011c39081d907aa104c4e989d70e1e008c6cb80071bb6276c1458d5913b2) (q (ReplayFast.packedGroup 6 0x4e38d820f09fe13b2008c9870cbe0052003c9d313ba000400389d0800b201c002400793be0a144eb847701c22b144ed89670d5e197a002c7ff0fc9000e4ef840d06b60432000c013000211bc4ef400193be001c2598d1d0022000c00981ff18fe34245b385e713a23014023872103b20f54305866113a61c3c1e789dd07ee365c0028a49002e223c705894917de13cc2718053138e13444f0897f1442006c6028b67002e004400983cf149227444ee894917de0014279835b08ce11b4000815b000607fc63f809f13a6075407b89e910ba0ed45bf84608037344402c8437003617ec261826314d610e200dc77d00a9005e4ee89d10022004c1e780030cc200044e9870f006a00144ed812f12ce1abc3d98373119219343ae80af13ba056c051809b03aa1c0434e885d120617f2009c0030002004c4e889dd0382070c0c1401393be005c008800513a61c3c00186610bf6004c4198d588027001c00889dd13a210341ad800500e2127c14884b31a3a34245b385e7180a011c39081d909e62fbc27189c709a2181430580030002014c6ed888f1c1637b41fb8d970906004c02580d718fe30f44f081170369005e00189db000a198455c401393a2001404f801113a603da002c9d10006000400289df0d2e27741b6846f081a127a002c01113ba274c38789d100362d9c2f389d1180a011c39081d913ba277c008800707ee365c7058ded13a61c3c2598d1d00061984684800517de130c271801d03fe0f3c236846718fe1f241ea860b0046004c3c2805313b6376c2118017012618ac1e085f510fe245c48587930f2e19144e68b7f02ee13444f0802112fe0e2c5108d1100b210dc0438d611ab2143451f88d5011e06fc4c18146802f000c33089d30f92004400b401393a200744ef8a4913ba103451c8007096634745b385e713a23014023872103b234240088003003a07fc63f83d50c1600144e98661079e1f244ef846708da2fbc27184c313ba1034000815b07ee365c7058ded0782031c00983a1139a2dfc0bb84d113c225fc510801f01ca130c30080151062109c4c18100803f276c6ed8423003e0e2c6888059086e021c6b08d59112e20dc09287f8803727644d580cf0fde276c2a8829f062e1d3c00d402386b619a41ae89da80432fbc4e8801f800227740ad800316ce075452383b5023e30f407c401d800a27744ef89d1081a004402989db003a1e2c250401d803a274400889dd000a014c57789da803b000c4e9801109861c3c330801d1ab2225c1e4841d0cd900764ef800113ba001400889d30782004c4e6804b16fe001c2598d1d1a122d9c2f389d1180a011c39081d90006014c4ed8c3d0312181430584231bb60fdc6cb8e0b1bda120c00e829101ae31fc4f085231ada01ea00ec9d1002227744ef800500a6276c1ad86da8027130c4e980110e1e001c060854b08661dec14681970ed20354216400593a2277400889d30006198418b89db12ce00141e786af1192004c3c480168027001c2598d1d16ce179c4e88c05008e1c840ec8d090022000c00281ff18fe0f54305844913be277420689d3062e276c4b38661079e1abc1b9853500021c3c01a87b30b8e138c4e384d113c225fc510815b155e06a42368467008206ac1238051025e23243ae8a4907ca13a41fb8d971c1637b40098011000e274c06088b512ea0c3c533824e802727345bf850f1376344402c8437187a03141898d59006100164e989d10022277418b89df081a0004002878b07c6261453b801c800b00444ee89d30002000c0028012803b2744206815b02f62ab43d988311411004e4e8831713b6259c09789df081a056c38784c31222004c1b98aad003a20c404481ab02610076261812f139a09bc21980770dc207aa009c9d1062e276c4ef840d02b6198431783e705260a440bd80d70f6620c40448239139a1a143bc400593a6274400889dd062e276c4b389df081a000438780030cc21abc01a83730f660f9c0bd400193a6004400080030d6a00144ec870f0cc217ec131400193ba001c008801313be11bc4e980051356276c4ec84fb13a201c4000801b8d0a022a002c9df0009005e3c283a109221e8a002c011000e0fdc6cb8003002610a421284b31a12274c2948b670bce314c0f089d1180a011c390805b0c0a06f440b8d1d12fe28844ee840d002e0004211801b0a961d745bf801f18fe00144e889dd062e005a002cbef003a0f042718ddb1c1628ec2b78c3d11de344402c8d59086e3584002802c803f076c0e38adc803710a4212870f0cc21b3400d8425038e071456e401b80e20364342894312660f1401f80f50bea0c2434884d6802f27444ee80110006004c21289d30e1e19844ed812f053a09a400b875d1572008c2ba40178006274c00880130572276c4ee842513a20a741348017003a103401d4017884a1c3c33081fd038e071455c80230c5200ba009c9df0022005c1e789d30036155418d8ddb1c16004c0038b670bce274460280470e42016c00181ff18fe27840ab8d590a4612cc68e8d090a52314c0f086050c16120c1fb8d970052358402c8a07187a311a00dc011002e29244e8800303fe274c1e7801e8027004400b800303fe274c1e789db0025005e00384b31a3a34244e9852916ce179c62981e113a23014023872100b6181430589df0036008463f89e112fe) (ReplayFast.packedGroup 6 0xe405f86111b2e37b44e68c3d0dfa255c27a81ed006e35644b484d30702261c29388b50fde1d043af877f114900364ee8003139a277c01c800f0c22004447483170e16276c11c87ff115e261c293800d11062002008c9df13ba11dc008828500720384562861113b6259c4c382dc802300e4008800d10ea220c3ff8003139a261c5428787002218044b3800f13be184400189cd130e149c00a823911ca004c3804015817e11dc308833b0e3e136c3bf861d008900460088003139a0962008c88300722a8c4ed87ed1a3a34240078c8100062df45618bef01d61c844ef847713ba103425082910526217c02d89e112fe14a46298ab707aa12cc30589cd11622bbc2118ddb017e18446f689870a4e301461e8a050dfa255c27a81ed004635b4400803104720a6419d80290076007c6ac8a43005603ec264400d8ffe0042005c0bf13be11dc01c86ff0fda17cc4ed800786e600fa001c9df000e11dc059800f13ba000c101807900960caa001c9df000e11dc199800f007227740018ded180a30f4126811b0422085c38f8d6d06f602cc30880851b2e3204629866b130e14a44f0800d13be11dc199800f00722774001840d02361c7c308808500c212841ad886115de1e2c149800b12ce180426d861d09da0e1c1c9838f0efe011426f81fb104e269417082bd056e00fc02488e111ae0ebc169876d039205242d1400b93be001c23b89dd081a12843c5800f010a0ccc01c800315de21842118c81180a30f4126866b13c214a44c38c531bda046c38f8d6d06f618446cb8ddb001635644b4867100320e0449482db0596072441388250dd6107c31a8639002a0d6c54c83790b460b5c16c83bd011900563f786ce801b276c6ec860109b6187427684df001a24441b981f9049635642c1800a801b11fc00e8d59100e002c518855b06920f0a005c0351a120f5468e84b30c16277c29180210066009a004c4b31ab2270404e400793be002400389db13ba012c3ff80b3001611dc4ee815b13be103401c8967001e184456084a514da01a2005c9df00122774025800f016608cc23d887102122b040dd88bf0c521b6a003c9df001202cc00389dd081a012c012833308ee277c4ee835b02b6103400786110db62b04034806700c60194391845a800f277c09b80090466003c23d8871023608444ee840d009600940ad835b14d21b6c06b800700d201940e98459089e072c1d7881905f602a41b5400993be00240078084801300e432f89870ffe003c00680390012002c01c89df001e11ec00189dc8017061c1b9825e801330f4602852918a6002c0078c811a120f543f68d1d0966182c6b680390082005c6ac8bef0462010c390805b13c2148c01089dd0846277c2068ded0cbe261c3ff895312ba00446ed818706e61bf40198957053211dc27a80290236001c4df871f1aea006c5088009015500364ed8967007a003400a860102361c7c26d877f0f0e187443a804592220d3426080dc808700bc5bf8258808330142948c530016003c6408d0907aa1fb468e84b30c1635b401c89df08f6046c61e824d0cd627844ee8ded06b6108c57786db14d200ec6ac852300420ccc18880330082003c6408c0518a614a46848d6d0fda347425989df08f630f4126866b13c2046c4ee8aef007635642918033081a1c7c4cd87870cbe006c35c895d0e8a029a020c2af0052376c4b3821903f62692019cbef04621ce40188d811b06225427a886d03ea02ea00dcd6d17de14a46298c05006627741ad8d6d03d22fbc118865f0a52261c62987ff180a09044808a850eda006c02e835f0dfa255c27a89bf1aea284420080df098500ce5bf80eb140a1bf44ab84f5137e007c6ba80330ba900ee32f8969007500fe4c3801c807b197c4c387ff001a226400e403b8efe03b201bc023016226fc13e8028804f02c4013402984ba08bc01440278c42009c45d8037154100ae25989be805300a40158128805b26d43128027052a0664014802d04ea063a01bc19904ba00a201ac24d039900c639c821f0a2200c200fc01f043e35d455f403381f62842018cd59137d008e6b68022805f274456180fc805b3814516402b9c06066a014ce031459009e70581a08047183410940218906084a00fc9cb1ac5006605e89d2802703bc4e64007880a277a002c29b003100064e889df13ba1034000800506da04344ef846f000b274c4ee800113a200144ed89df07e62182002c005079e001c387866712ce277c35788c711921d7400f86670c5a004a00fc4770b3900164ee8001003e276c0038667000a276445e400580020084002800713ba277c142832f064e201c4e8817d13b622644c38aa68043277c003866713ba0004442828513be2744206849e803f277c1ad83de800b277400089df00462734003872b130e10cc2a5870f0cce259c00f8027000e259c4e689870e1e000401089df050a053c002848b158a2742010c9d90c021fbc28682610041009e1e286848047276c1f98a6913a1008625582a8803f200c463848a8007277c4eb89d1000610344ed8899021a007a003c007079e277400089d113a6197c01088bd0006276a010c00113a2001c1e789dd004227644e9800113a2001c1e789d713ba277c2068899003e0432010c00313b5007e4c3801d102a001200ec65f153d006e44d88650469005e4b4865f02c5))) (q (q (ReplayFast.packedGroup 4 0x24a408d833b0d6a273411c8a228007277c0038285001a277c003828b1a3a34240078c8108ee0a44149885f00062df45618c3d016e19ac4f0897f00121c2c11c89dd062e3764259852918a607841ea860b002200e43088d971bda27344c388b50da6301401786fd12ae13d40f68023016235b401888bb00521f142e640078022003405f89df08ee277420680390e2e127c15e80068013000c4e6800d001622d42938c3d0022244430085290072259c00780bf13be11dc3088d9713ba10346f68b7d190235b40098d6d001e32040018b7d15862fbc0758721187a06244f08d09001a002c68e897f139a22d425985270072261c55b83d5102e14a4008896713be11dc3088d9713ba10346f6835b10c212840fc82910526217c62986fd180a255c50284f503da008c01888bb055e00b400487ef09a60e0445c8741104619ea009cdd90026314c4c7849b021206ec38f84db0c521a5424f80e306e6094a009cac317de03ac390818913c2342468e897f09662adc1ea881713be1bf44ab84f503da008c01880b1117600b40148dfb1bfa11f41e68401114235d44df8d590241004600689db0fda34744ef89dd01c234240078c8100062df45618477035e2fbc0758721081a1284148829310be016c4f0897f0a522adc0028c5309661e2c43084231bb6) (ReplayFast.packedGroup 2 0x197c4ed800313b225a43f78a710a221fb46b684771bb6355c0078c81084606bc36d8bef05220a4c118885f016e089433589e1000a148c122873901620022003c0bf13be11dc00787870016277436d8aef05220a4c42f800680170d6c4ee4009917637b40144007800627644b487f50a16222432f800f0076)) (q (ReplayFast.packedGroup 1 0x2742001c9d10072197c00189d913be11dc002889902d50016002800313b20482002c9df13b6001407089dc800b276c61e80071b2e27744ef8039130e) (ReplayFast.packedGroup 0 0x13a6000400189d7001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804400080a000008060002000000000000000084000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804400080a000008060002000000000000000084000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804400080a000008060002000000000000000084000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 86, 91, 157, 173, 174, 183, 205, 207, 215, 230, 234, 243] 0x804400080a000008060002000000000000000084000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

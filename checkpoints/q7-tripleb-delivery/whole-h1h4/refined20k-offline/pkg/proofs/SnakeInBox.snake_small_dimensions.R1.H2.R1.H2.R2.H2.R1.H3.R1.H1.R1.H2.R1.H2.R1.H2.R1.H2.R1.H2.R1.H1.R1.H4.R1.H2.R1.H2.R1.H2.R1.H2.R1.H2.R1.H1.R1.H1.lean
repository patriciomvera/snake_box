import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224447889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6388f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e891) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619431823) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x17627c4d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1742d855) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2644b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1922a444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e821) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1021f42e83d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x20230440841)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1be17c2d81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x101147) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x108153) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2984b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844f891) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0xe61ac31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43b859) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x109145) (leaf 0x12222408809)) (.fork (leaf 0x1171a5) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c23646a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5702e)) (.fork (leaf 0x15629c51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b432825) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x10f1bd)) (.fork (leaf 0x1021842f821) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b627c4e89b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1d432855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3346288d)) (.fork (leaf 0xf21a432829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21642a819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1a224446889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844f899) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023045f8a1)) (.fork (leaf 0xd619c31823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10d1ef)) (.fork (leaf 0x17627c4d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x102145) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c64859)) (.fork (leaf 0x13623c45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b616c2581b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10316d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x87)) (.fork (leaf 0x14e29451883) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1b432845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x20220430841) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0x10815f) (leaf 0x120890))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc32835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1b61742d81b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e32c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f478881)) (.fork (leaf 0x1c22844e899) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ba2744d895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1101a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21742d855) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c64851)) (.fork (leaf 0x1de1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2744681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15224444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc59833) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104169) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11518f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1a233c668cb)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc4c839)) (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3746689d)) (.fork (leaf 0x14224446889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023045f8bd)) (.fork (leaf 0xe61ac33863) (leaf 0x122894))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233464851)) (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xd219c31827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b859)) (.fork (leaf 0x13623445883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1b616c2984b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x116a2b)) (.fork (leaf 0x16a2744a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x85)) (.fork (leaf 0x340380600a113826048020) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x124898))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ba2844e895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744680d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10e1b9)) (.fork (leaf 0xba16c2581b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b435865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f821) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c631461883)) (.fork (leaf 0xea19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x15222414809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4b81f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2444688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f62ec598ab)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10f1e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422843) (leaf 0x6a054)) (.fork (leaf 0x1c62ac51883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18628c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c32863) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d42a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10d18f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722d454839)) (.fork (leaf 0x102159) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a228448889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4c821) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619c31843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1181ef)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa3144a855)) (.fork (leaf 0x106a0b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xba1542681d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x105145) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b452825) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4d88f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b859)) (.fork (leaf 0x19623c45883) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2d452835) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c16d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4f01e)) (.fork (leaf 0x16629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x10c15f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d432835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xbe16c2981b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xfa1b43584d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844e891) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63d479873)) (.fork (leaf 0x13a26c4681d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43685d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12781e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x13583a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62ec5589b)) (.fork (leaf 0xc21742d81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2644b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c63847)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a899)) (.fork (leaf 0x15226444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc59893) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235462855)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c23746689d)) (.fork (leaf 0x12223c46889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224447889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6384f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844f89d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x118a2f)) (.fork (leaf 0x1c61ac32863) (leaf 0x122814))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544a855)) (.fork (leaf 0xf21dc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0xee1a433863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23646b899)) (.fork (leaf 0x11e23445883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xb614c2581b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1942682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1d434865) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfe17c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x107147) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21c434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1b61742d853) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de37c678cb)) (.fork (leaf 0xe21b43582d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10c145) (leaf 0x1322240c809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5d03a)) (.fork (leaf 0x1c629c51883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19422825) (leaf 0x12589a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x13a2544681d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x18624c41803) (leaf 0x133836))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x10e1e9)) (.fork (leaf 0x13e2744d81b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0x10b13d) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394668c5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10e1dd)) (.fork (leaf 0x16228448889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c4784f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f899) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045e8b9)) (.fork (leaf 0x1c61ac33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1161ef)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea35462855)) (.fork (leaf 0x1ee1dc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da39452865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x103145) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4d897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b899)) (.fork (leaf 0x15623c45883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x107151) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a25449815) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10616d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x4e01c)) (.fork (leaf 0x15629451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1422744681d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x12622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10aa13) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba35469855)) (.fork (leaf 0xea1cc2a835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2444788b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xbe16c2984b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a626c49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b435865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e478881)) (.fork (leaf 0x1422744c821) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x104a07) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba1340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2844f81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc21742d84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d2394718c5)) (.fork (leaf 0x10f195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae31c61847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d432835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c23746a89d)) (.fork (leaf 0x11718f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21e42c855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224446889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023045f8b1)) (.fork (leaf 0xd619c31843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3544a855)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a232462889)) (.fork (leaf 0xee1bc34867) (leaf 0x12681c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19623445883) (leaf 0x134838))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d452835) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b616c2981b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10216d) (leaf 0x12b826))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7)) (.fork (leaf 0x1101a1) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744a81d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee35c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45689d)) (.fork (leaf 0x10115f) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1b61742d84b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e899) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19631c61883)) (.fork (leaf 0xca18c22825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744d895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2d81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x19222424809)) (.fork (leaf 0x10d1a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63746d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc53897) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1181e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x6b056)) (.fork (leaf 0x1c62cc51883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10a139) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe619c32863) (leaf 0x121892))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1942a835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe16c0f81b)) (.fork (leaf 0x10f1ab) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11018f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c678c7)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0x104159) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844f891) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e43b869) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea39452865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x107145) (leaf 0x18620c21803)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d234464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2844f89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1962ac45883) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ea2d44a835) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc35867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5602c)) (.fork (leaf 0x1c629451883) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18622c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842f859) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4e89b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d42a835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a23344684d)) (.fork (leaf 0xf21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2d853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a2644a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c470881)) (.fork (leaf 0x14227448821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c634c61883)) (.fork (leaf 0xda1a432825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021f43683d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x101153) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239471865)) (.fork (leaf 0x16e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x19226444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc59833) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619431843) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d81b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3646a895)) (.fork (leaf 0x108175) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac2582b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4e899) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14224447889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cac04a82d90205126e499892d064112662f0893311f512364dc848c892f1114216849587b20f6c18c448d937a0c821c1c3830631120e09b8139063912064a68951063511fe1eb847d87a20f3418c447b811603fa1ebc38506d90f561eb83d506310ef61db83bd063911e67f28ff486cb0d94715447786ca38a223ac3651c4d11c61b28e2488df0d94711411d823a3502233c11d1a7d111e08e8d3c883f047469d441b823a34e219ec33d1a65106619e8d30882b0cf46974413867a34b2206c33d1a550cfe19f8d1487e30cfc68943ed867e34421f5c33f1a1d0fa619f8d0c87c70dc465643b386e232aa1d7c37119510ea61b88ca6873b0d8c645436986d231ea1ccc36918f10dae1b58c6c86eb0dac635435998ba0dd41ac8c4e86ff0dd4625437996521d521afcb2706bd0d16591834486872c8c1a14173964605ca022cb2300890dde1be850a86e7253c59b436d887e10b21b3c70f0e222d1a096c12d16590d9670f80011c410d761058b3086a7022c040433f9a120c9c685433d9a4e34a40c7c18f16610cee68b8b831a31070e6a18d4502db070c598411d9a6a0cac69b410d99ba043466f400b801633bc66e8cdf02da002c1b7837119de047464e8cad197e002c6788cd5199105b66588b791965047666f8cdd19262dac64a400b86ee04741b88caf06de32841b68c9106d232040b6833d067e0d4c1ae833b00163fcc7f88c108017002c60f433b867630b21aec365186d0d4e1ae8c44867f0d4c62a433d867a31920b6c36718e504761b8836f06c60da41b58cc3198a32c46598cad193a327c6498c95191a31ec636811d06b20cfc6268c4f189230f40b68c3a823b317462b8c59023a0dca1bbccd919910dd61ba8c39064630ea1bac33f18790dce36e8b2c86e3328c1948ca486df0d8c1b68c8e86c70dbc1b8836306b20cfc62f8c6118b231346278c49187a05ac61d437186d631ba1b7c36918f90db61b6836b06ce31c21b6c36918fd0dae633800318d10da663a832518ed0d9e19e836318c50cf61a9833d18a50d4e1ae835318850d761b2835d18690d961b283671fe23fbc6074367801630721b2c33b18550d8e19e835918a10cf61a9833d18810d4e1ae835318650d761ae83631fde3fb460643638016306a1aec33b18510d6619e833f187d0cf61a9833d18610d4e1a983591fda3fac6054359801630621a9c33b184d0cfe19e8c2f067e0d4c7f48fe7180d0d4e0058c14867f0cec611433d867a0cfc7f58fe918110cfe0058c16867b309419dcb271841002e5918c12801300245e1800a867300245e0800a866f00245df800a866b00245de800a866300245d9800a800f00245d0800a800b00145ab8006865700145aa8006865300145a98006800700145a88006800300045a78002864f00045a68002864b00045a58002864700045a4800286432ca45928b42863b2c9c5918b4086372c945948b3e86332c8c5938b3c862f002c58b8008860f2c2c005430595ea002a17dcaf300150bde578800a85eb2a5400542f39522002a178ca8f00150b7e513800a85b7234400342d5919a001a169c8cb000d0b4646480068587231400342bf9186001a15cc8bf000d0ade44f8002856b226400142b3912e000a147c88f00150a2e445800a8513221400542818eda001a13fc76b000d09e63b4800684d31d9c003425f8eca001a12cc763000d095e3b0800684a31d7c003424d8eba001a114c75b000d082639b8002840f1ccc00142058e62000a100c72d000507fe394800283fb199c00341fb8cca001a0fcc663000d07de330800683eb197400341eb8cb6001a0f4c657000d074e32a8006839b186c00141bf8c32000a0ddc617000506ce3098002835f183400341a38c16001a0d0c609000d067e3038006833b1814003419b8c06001a0ccc601000d065e2ff8006832b17f400341938b9a000a0c8c5cb000505c62e3800282db1714001416b8b86000a0b4c0070b8200120b2c0070b7e00120aec0070b7a00120adc0070b7600120acc0070b7200120abc0070b6e00120a4c0030b6a00020a3c0030b6600020a2c0030b6200020a1c0030b5e00020a0c0030b5a0002093c0030b560002091c0090b52002a090c5a50011047e2ce8008822b1644004410f8b1e002207dc54b001103e62a4800881ef11c400440f588de0022079c375000903c61b9800481db0dbc00240eb86da0012072c36b0009038e1b4800481c30d9c00240df86ca001206cc32b00010356193800081770c9400040b98646000205bc321000102d618e800881670c6400440b1862e0022057c1a3000902b60d080048157067c00240a9833a0012052c19b000902660cc8004810f065c002407f832a001203ec193000901ee0c8800480f3057400040778176001203ac0b9000901c605b800480df02d4002406d81620012035c0ad000901a6055800480cf02a4002406580fe0002031c07d0001018603b800080bf01c4002405d80de001202dc06d000900fe0358004806b01a4002403380ce0012018c065000900ae03080048053017c002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x142e2858b3a8d17296459c468994b62ce2342c787165d19fe3c08b2e8cfb1e24597467b8f062cba33cca5d167119de19c8b0c8ceb26bc59b467393522cda338c84d166519be5298b38825704ac596412982522cb2336c2cb16650b361668b328cd71bdc5964667864a1872332c6f11659198e37c8b2c8cc31bcc5964637909e2cca2f4c6f5165913964248b3289bf211459943ed8012169a1b5c4df09ca2d12021c0430bd22cba063c3ed018e33f467f8cf519e63324595813f19ba338c666836b075f32c40698cb2818f0ebc66e863716563324666836b1962031c659465f8466197617f82ce8cb73b8c2cb8ee48cb30e341c983188caf036c06b83188cab11244f7842e89732cc40de818706b912de581842a80bf12dc59c403180be00c425c412f825e2cb2329cb2b018a04f408046518a122cea309c61318b50ebe1d78ce68c1318247dc46418c123eda31bc3af19d1070e0e18c86841f083c64b4635966a22c450189928c672cd4224862f9162266a1dfce8f077e3a42105c32507a2082a316cdc70ff23722315cee3137e3b92313c0050639189670283091c05187e6ea8dc7173e372230dce8f126a3a4230cc42b16e210d230bcb2b01fe2db407e46158d0e2112300c859108d17c60c684d08ba312542af405980b217c4596450196761224258c5370739117624d860106410f0e06e82ce8427084c59843b383122cc21cec509175214021b8c9bb136e2d1a1b7cb2b020e2d6c08143638c9e129a189c5db11ed0c26184836306262cc21b1c87f16590c26599830911022cb2129c25504a60c6219fc45b08ba2cb419ec64f0de10cee0ce81af11e905be20189bf1669047619185d0821b05bc2588b2e82173a3c1e18e9080170cec30a811d067a0da4692833f07660e74005836306de0dc46828cf31a0e32c4664810b196233cc64180e71655042e6458c9f021a32cc6588cf519e6324c64a810b0d962cb2086ccad193632ac6608cd5021a33aa1cec39d1976332466843b399920ecc66a8ced0016341a30ac1b91a9d0cee6b18d610c2a354419d8d528c2b0da4690841908ce0fc60dc8d4c86d30fc430a83af19da0da41d98cd68c2b340c1d78ce719ba337c6808cf516fa33ca1d7c36919a233221b5c359196d0da61ac839d19790d661d786150c2e0da41b5861306b1185e0e18c888c2b083c64c46138c262cb462b85f118b1184e62b805918b1184670880071c25183e72580051c99183672c88db1cb513ee27d8b2d1e3a118478f44fb9e3a13ec78f460b96723e3453f8f8a8c132ce47da8ad51f65181e7ea83391fad0f8e7ee80091fbd0ece1ce8cc107c6083c1b78c9c873b0ecc30381c30739181e1078c9a8387320c5958097190906e66a181b91a86070c59987731a8906e65978d4503722cea302cb371c7a22f471f46038306086410942c39662087402684a2841f324c2578c9484170234040407d9662082c03e820e85732ce416182b914a5180645588fe8bff23e447f85e105720c822fec9ff13f22d1a2fdc7f50fe6126a2fccb2d0c861bcc0fc87e88bef3dc42718f728beb179c40484be8be7264459a45e79016203c24d45e5956e2ff455f45e380ee01bc1384377967614d41bb45df95aa2ce22eec785165d05b60b687731665176611a82370631175e06e842e85d3218c1748b2e8b9f2b4459c45cd8a2214745a241f1965e06b45978167043207c22e5c29902ce09da2e4c56f053a09ca2e3c237010117160628b2c80b3016459845c38192033418c45c18926124418c45bf8a26147c5a245bd89f62cb22ddc94512920c822dccb35116227bc4aa8ad10b6d07a659686f503d21bc22dbc993166916d652a8b388a472cdc4d98523135116ce14d831c8b63025407f45af84e22d8413a45ad89a62e24266413382660c8400284828b573adc4bb8eb88b531e643ca8b468b4b1e5c3ce8b468b432ccc3b787c1108d167e46e831a8b3b2ccc43c87b71095165e4e789c9064116565c382108b27200c5a34591935a2cda2c7cd7f1b290a7e6e3829f1b9115ee50e8b36805f00bc59545798c861fa22bbcbcb0df515ce4d98bd5135904c60988b2c8ae32cec24285350a9915b64cd8b348ad32cec24285678a6e15322b0c9b317ae26c2163c2c71665131659882151712128a12fc205098908a6597822904be1faa2a8c76f0e821ce22a6c5011675152e0e981f50ded15267cf83351f41149e5ce82c68a4707ac25d451b82662cb228ccabb17de2b0228bc42f176210aa28aceb31d91143e79583311e5913fe7df84fe866f0cdc7e444ff866e3f1a27dca23166d0b2659982c917360b1227ac8b5167113ce597878504b21e0a278c4f1165d097e13c825f0f0108a61148b2e89e309fc134878089df22dc4d844dd91ee2fe447a44db93962d1a19bcfc3066e3f12114c229049a1e0226cc7c30f820c6a260c9630981135e4248bef109d13560fe8320898f1ef43dd831a898b07fc3c144c192c20c6a10ac215166112fe4978931168d07ee0fd8320897b2cdc4d88c01135512ee16d83208973063429b8216896f22c45688a54896b0b2459942c5858a2cca259ca7d167112c63a68b38895f194c59b44ad8642126c45b892889572cc40c6853706b90e0e1c48382895326a415f89ae894f2bac3f144a5831a1322251c20f16611286403849a893f2afc6018aba893b) (ReplayFast.packedGroup 6 0xdc2d8475f863217643ac475d82c61d6e0c486968e5b2cac065872c8eb3058c0d3869685a71a2416985b48eab229c3574751838206b4597885902da18da3a7c2eb16891ca606887288e9b00d402d81048e7f0c642ec815e8c3b18f430e473b8916121459c8ad315711ce611f823d0e3d1656598859509451cde1c280cf0e451cd62818b950a1516c659582e50b610be617c830d16891cce43a885509ad1cc6199832c8e5f00dc06781ab00591cb659582e5011203fa177c2dd05de1a9a395c219043a0c72394c2fd05ba06a41674727811214ea391c039038a00b2390c6810ccd11462288a0316691c7e1ca839706311c765168a2f06351c6e25f87fb09351c66516871791721aba388cb3513de16da387cb2b020e2d8c080470781221aa2382cf4f1ec1111e79f8f13088d1b167748efc8d873af476c46c19d7a3b4a35fce951d550dfe1bf8e7e8d7b39ac73f46119cd63a12306c6110c191aee6e68de28c4b37346f4460f8b1a36da305cda31b6d18266d18dbc8837106c6ca41b9837235c2303cd571ae118160dc8d6a8c03355c6b5446f87d6189474b43eb86fe183c740437f8c020dfc1f5846f1c6918063028e6c86ff18041bf86c51bf518062cd86c31bc9166e2cc86c11b9d16662c686bf1b7116362c686bd1b49163620d86bb1b2d106e206841b1b0110360dc840d1ad90d4e192801307aa0d4a0dcc3e903723562232c1c1166606b40e38601165d032635a846481030c94064808b049602022a8c327145e1f042a84547960e1d6227ccb070e4d11ae5828a72862b2c1440a417b862a05ea053c315014d0d4623583508797151c1e5434f8a8e0d3a0bbc54702ed0d362c6834c82eb16340ba440f8b3613e21acc59b081d0d262cc8348841f0d64671820f0c1633ea1f4c35907d2181c67245498a921822309c6130c111b262a486c88e07184c36447019ede3dfa37fcf6d1efd1bee7b78f7c8df33db47be46f79e8e3d7237acf471eb51bce78484748de33b8477b46ef9dbe3bda376cee11de91ba676f8ef48dcb3acc76546e39d163a82370ce8d1d411b7e7458ea28dbb3a3475146db883e39da1b2cdef06c91b666f883648daf37146ec46d59b863762369cdc51bb51b466ce8dae8017002c6c646cf8016362a1acc6cf06b232e2367ccb5199d0f8e7e683e288cf3f2c1f144199f9a3f421f8cfcb1fa1031e0638d7486eb031c6b9400b818e002c6bb436986ea356a063c6cf07e2119c20c80c706d2348a367c3751abd1b2e1ba8d5c87c73f3c1f143379f820cda304cfb10c111b267d786088c833eb432046c79f5619022a4cf890a91184e7c385488a1f3e1430944779f0611da23acf1b08e911c678c847089f73c5c28784fb1e49143e2878f328c4b39f4307c6051cd1107e71d841e882b38e420a44139c6e104a306ce3307d51816237860d0c1e38c43028e408c1f183c727460d8c1a39721b2ce0106c90ea66ff83a8873337f41cc46119bf20dfa237c6c508de18446fb86251c0d18463088e148d8b3784361cdcb0d8336d435fcda10d7b364c35dcd7d083735a4206c1b91aa90fa667c820e8373182c0dc841b081a346c67b83e8837306e46a3460b99c2181e65a8cca838731240e14479988e070a1f1c47907c6181c7ed43e387c63f8a23cc4790c16181c7ec460b87c63f822a4c5491f3a182c7c945498a923e9a309c6131f36182c7c846138a923e9223bc4771f32182c7c744778a923e8a23ac47509f63ca223ac50f1e6d11c623884fb1e4d11c62878f34888f111c27d8f22888f143c798441f883e111c3028e48888f183c72b441f8c1a399220ac415083e1814723441f8c1e395220ac60d1cc5104e20984150c0a391220ac60f1ca5104e3068e6087d70fac20986051c85104e3078e5087d7183472f436586ca0fac3128e0e87d7184470e43a988ee0ea43128e0c8753184470d439988ea0e643128e0a8733184470c437f88e20dfc3128e0886ff184470b437586ea111c0638d1f08290dd60dc8d4a841f083c20f841307d63472107c1b91a91070e1d4820f03860e641ba837f0c251ae60218b2a8a733e5429c8f968d6f28bc3a187af0d211ad650f8b368267193c59684af0c8e04ca2e3c3250142171a0afc327037a061c0af4633888618ca311c443166a2b44319461d864a188c30e45bd864a022404044618d6a11842de46b593a610c22d3c325017e028404042ff81ba092417f81c9059d14ee19285c6873b2b4c5168ab885970e7459d40098a76002422c85a683df2ccc1638b93059507b659781ed16fe07ba12fc25f165d152e2a58b2c895312a459b44d789ae2cca05ec32901791ace00388928d631e2c59743ef87de2cd2357c00111411ab619a8a968d57295c59c45a3800a234a19cc3390b451aa60818b2a8d4f212c59946a5908e2cca334c3290cd11a8e4cc8b348d4326c459b469f93562cda34ec9b3166d1a6e4ca8b3486f3063c1bc40a3895e2c9c051432d80020cb234cc99716691a5e193815e87e70fcc59a43f787ee2cd2239c33108e50fd61fa8b348d2b0c9404040fd81fa2caa083c107165503fe07f8b2a820304045954105820a2caa016c323005908461088b30834b0cac0d2420d841a2cc20f9c1f3165d1a4e0f68b2e80e7000c03945098a122cea281c5031675141e2838b3a8a0b141459d4691864e1ce218fc007063d))) (q (ReplayFast.packedGroup 6 0x4aa4f8c4af0ce51d6e0de875a93b727dc4f783f293a32ccc34789ae9397043433749c98f6e26d65758ac2935f050c09389af166526ce43c87e2935b26b459c4097812e2caa4d8c8b300060c724d7c8590eca1a924d6c6ab17c219e24d5c189099126a60268942933b2cc41088b5f0425266e0b182e504dd22ee45d84c8933300d40148210932f2ccc18487b70ed9265601e831c914b2ce418d871d1149264e185835c9323024c1f9498f8c363a6216ac44307a61efa0d0c8ff03420b5419048959666034444a40a584de02941394919827604f45a2417f82c205fc34b43e9841e0fa44578cdc918b11f43fc48c38d061dc42f78762909b15ac1f747c99662060c10c82108a7314e47b5870112321f221b4c8c31ace2cc45978d5310fe0da46b78d828de714e43e446138a72184a365c84d0de5111e462884d088d11de29c847689f7213427d460d91861b2a2cdc84f0c19104e42784128387230c0e1859b1bd1105642784148db7213c36d437591860dd24c6c8c306d106e60e188c30371031e46180c687d7230c42781c307d50dfe0e188c3109e0dfa307c8c30386183a2ccc8c303861662237c1c31186213c2378eaa8c0b070c46186049317070c461859b1bc5106e46181c30835103646181c308190fa646181c307d1083e46181c3041d163646181c30b1a36f2368c00b0da11c0e29c87028a9314e42a446c98a721b22287c5390a1d1bde46286f68deb231437a4471909a11c223ac84d1e1611d24c4c8c51e8514ce4628f44861f1624299845f061e0fb24c3cb2b027200ec083418b83161a5a408c1c903960c62406c811101a0c824acc10516b21aa234cc69b17e21a624abc95712b20c6a4b6c53703120d724a4c0eb0639251659786b117c217724a1c20d172a085249fcb3b0a7e07142a6493d9b8e0ac46e4438787020e1c18c493b8f6e2bac55b4937966e2bac495c6470b21249e59982d903dd0ebe1d78b2a924704343a58276908b2ccc3db8b330b3a21e45f28844923b1c74460831a92372ccc0e082fd059924667bd8f5f1ec9245e7b888b31ee524560e188c31ace106a489c521036a140e2818bb90a090eee1dc83bb1689243e50a89ea8b6f025404b85b692172cac0808b61020921de43b8b368a0f2cec29081ad0a0d241e047829b04ed24165958041089a16c2481cb3105fa23e60c6821291c30efc7418e671cdd234e3f28be70fc5234635a8461086a032c38f48cf91aa236418d48cd81a20b640f748cb886a1efc1c587769193025459548c196722b4445485b48d9f1ad450a85168017230c36788c91aca231c460800a91930dd400548c790fe3542462cb3b1e72122c79d48c39a2e043468c45398a722cea0e1c1c3165521364268b2a91830da4063406980d2019c35440cd9656033416e803701fd22fe29a84c8916b03443fc48b394de29b4190444f8896113c5a247738ee62ce2457ccf5027e33ca455c443086d229645385b480a7014c451c0370059068e0cc81a30cc1065e33581970cc91e563218794809700bc025802c914314dc286489f9666070444ec3010591226e53f8b3891330d6c196489781e6102418e470b8e161c245a3489596660b740da84b48fdf126c3f783209093212447f485b9266216a1e0c3c10639224e2ed871c901f161c2af40818142020204ec09d101d0b1659982fd0589224659b8aeb0c9e19ca447c1f503a61982446cd79045e35ea445cdc710023722444cd670c0115e624d85fb0af1083e664820e88f3010c07f41c388f2010c0e1488789361e82442ce6f1d05220e6bc87931af522067b88a6f1ee500ce354803301fd21fe6bc82211af5212e4258b368ae715cc59b44cd899a2e9c268487d965e1d143c9867c90ef26f4322867490eb3d4c7b24347966a22cc591834690db367c6d3486b860212d2434cdc7100a3722128c7e904a21f8a433c56d03ee16da357c8a50d5d0926124824b0631219611e823f0631218e04f80bc90bf24945fb892690b7178454287a090af0134106484f9c5a13d471747fb8ff62cda426cf0d08a23c3a425c6470cea07f43f4481f95d6193c1b182510fd11fc63f8881e90932f2447e484799ea33cc0a68151063920de348831a905b0c8424688b71369209e0b68b2e903f1fdc5a348159db63bc2407c0830d29202e59d838f0ef50b160e082c4901314d4285480780aa1cba401c19d032a19823fdc7fb0fff123433a47fb966e2f5c32387888ff3110c21647ef915a23ea0cfc67b033e19f23ecca7d09311f5e7b48f788fa7070459847cf88b618623e6c16f06391f26381850f066e1b1c1f884ff08cd1f1e0cd81af0cc11f163fa83208f7f10c45d5842c8f63369c6dd47af8f3619fa39ac73516751e8647c8bf111f51e7e31486668f332cec29b877c83f72cdc596864f0cea12a40fd866a8f2b1fd43f4478d8bb60c6a3c5c7f50c8e1fa23c4cb37091a0c8445b869c8f0f034422184308f0b16d413486788f070a0412b87ea8f0322c40d0c8f7034223fa3bdc77b16751df659d81c10a991dee0e0853f0a990a16141828506b91de659a8ae10c691dde06580cf06311dd60d1867e8ee71d24537866e822712bc08986648e3706b42b3415589361ffc38d415382aa054c5a2476d89be2f94353476b848e091438f476985fa0b3a3b3c56916611d963b8876f06351d8e2ed811c8ec3) (q (ReplayFast.packedGroup 6 0x80410485b496c7374c6cf860a96c32b4404a8b3496bf1d0c4274b5d96a60ebc302858f118e106a312c625073129465698a5096b702ac13b495592aa295a362c6c51cf52d667dd8a5b1f792d5e7528b571d4a2cdc4a98ea696af2cd41e98ea696ab370430f42b185620ab418e4b539b1e090c6c847b99676148439a424384861ee45994b5181a211142164b4f94123da25a6c6bd0d771aec2cd4b4b85ca241a11dc23b17de0b125a4c45b018a10ba219c45b018a10ca5a1c3af165a337c457840c9683226c28243e9875e0fa259fc9891d0d1eae22180c508611ea63d487ab06352cf61de82a707752ca659a842f0856280c4b2856c964f14842824b25812e025434d499f891a267c4d18196963306f40e2849495bf115421e842e95232cac09c8b1887530e646e88de6859b08cc166439995be0e621b2cadf0da637041b28dd50db637ac37183a90a2a26243748e8714523a7437c8eb115221bca2cdcadf0b352c8e56f83a88db32b7c36c4b2195be0d921f5cadf07d50dfe56f837e88df2b7c2374b1f831e132a58ec0d116552c6e06d805100592c66595803b0e1d26d64ae89b48ed30b5c3b44b1795ae253c55d4b158c563b3a436cdd50c3e18b44364ae98f6e2c045748abc83ef07dc4bd89750341246e27584ed0639122e2458b3a858b2ccc48d8b6f05892c4e6bc879b1af52c4659b88b7137215824a0ce8f12823a42587cf491ea526c627689b09463067c518867c961b159419c497f92fe25ec3374b0b802e004424a43c1966e26f40e9867482173a3c748810b07812c2659d8809172215c2358c6b1179219f2583c8770f112c1642a8861168d2bfe0028320936313ac4d84af9810e134a57bc64b0cc928ae0478a2a95eb12bc3f3429d831a27f214bc29d052e2d122ddce8f0b763a42579c54509492bc64b28ab695df2cc417e81c109552b7e6fa82ed1be5031e0638d671add20de38e883695b70f3c3fc4ad98bbe2b441f9470d8e1a1c4c1904ad581a2145a567c2350912062a565c09505ca09bc5cc826c9593193c3de4ac5861221e41644ab1917217bc18d4aa38c9e065a070c0df01c20fd2550c0f301da0fd24edc9ef13ee276c54fc0eb07dd11ee59583190eee11ea1abc357065912962c384a4901312144044053836e014a54ecb2b089a010430b4a9796721aac5f98688952b1a04341831a843f087c10d8b44817b2cdc3398bfb0d3d01b64f288db0859019e036806f00ce02f2549c1c1059d2a467628f791db63da47788a491411149e6b28600896b2ccc06882dd1666149c25a476984661da2547c30905fa1fa2546ca3515173bb4777862b1d9e1b022e1cb3305b2170c16344db9386136a542ca1714ff1ad421748bd917a2cda53dc09504dd25964b28b3694f32ccc16c80d1058d09d613a8b6704ed29ce59980dd113d299e6e382ad1b910fde59a83f516ce0fda530c57506711b5e43c84de8da71b5c3698dc71b9236fc5cf8db2909f2ce456985b48def27bc4aa89ea8deb0b6412082ce8d97034406986a48a671b2c299447588ea14ca209c4750de90e661cc841286eb0dd46c340c7818e3622299c5330ded13ee2998f58883f13ec7748f02882b1054427841f1cf1297620a8e749313105473944fb89f62622238cf0708e1296e5778b3685db0bb4595473985b21ce413748638042218a48ec91d1671292e16c80d103821da24cbc301132d014e06080529227244c59d496d837a25b23aec16d0ecd1c6e38d8b3a8e33258438c47338f5618a439041a7834e1d72391c73316650e261c487228be3161c2f84a3f9656110c24e4353801a0d4a2bec5df0af90e361c68a4a835701440d54a0d9ee23dcc2fb8a0c8eb712243ad46998d322cd24a1c943166118fe3d286210c7e199a3b6c76d166518e604b8b250c710d0e27a8342868313d459183408c0f183430347078e0e2caa296c7a5147d05ee0bd852c94b328745964a5795ae2af252acaeb1579294e2438489063129463d68ab8949f12242458487090a0c6459c832315a2131c55d4a4d8e3a2aea2b0c561166d292e243889894933c142384a4780aa00b2522cb37129e2bac33a4a43965603443544a4195be19da51fc629143104c622d843681a7034c595412f965a04bc5af813094531b2c37a41ab818206ac451406b94522cdc3158b3480cf019c035827294772cac047836e868b13d41a24a379dda28d64c48f0109f516965328f72846335e42d28d7a80ef35e41188d7a80df01bc03b827280db01b4038827294671ed43d9831a946309fc1904a2b8042007c00c85b310c528a677184091dc90ba659982e909cb13945f586a4944f3a3c49a8e908d8b3a3c5d78e90888f1b14223459f91be167a512c13f165525664ac8b2a944736cc3168dbb1ba10fa65958cc907d1180e3018b3090c7120c43145b3853216ca510c3cf0ad6157a071c4c901c613423b0cb2b08862cac0678760943f2ce43a385b494372ccc06889268f7b065c12881fa894f19343de84a692bf256c4af831a9433257c509c64d0ccd284609d813d06d6120a30fcdd70c3e36cc6dd4a0f911621a41904a0d89d22d12406cdc7101a372202ec2510fd213542c8403f807e017407e4a0b817e030418c4a098a663d5a503c8b313f5281642e8a7b0ced280604a85b893fb14dc26449fb8a6e13424fac68f0d1a0c6a095c12916da) (ReplayFast.packedGroup 6 0x13d430c86b508b62cb44048aeb0f6e193c43c825110ee12a43de832101a617843e387bf0742280c47a8a7d1671203e3918370901308e41c7853f090a161c0c6880f1442159459c8a7d10121c6c1d285f1117e038c07c80b7068614941a6852a941f1eb442c89389283253c59b49398d4a2f7433846df9cf61b8c36f8e8f1d22250474389391312283c61acdd116452fd64008aff056117ce59580c512322d14171810702021c3c04b84490be51d4e4c48bf48e7b1d4c39e8836986705643a48466986321cc3f54c2f8c9e1fa2616c86515252556581895496872cac6648b4298573a742fa4c298d7618b42cd4c27898e08141b14c258b36183c31686ba984722c447b45bb9cf6186c5bc443d888a1f12194c43d08ae10c2085c10b065216ea36cc64f0ce910fe23e843e87170e2c36c45c390ca170a3f6c65510cd0f8e32187ec866f0cdc1f14c218cea2fdc2c84c1f84a6304a60ec3950852094c5494c0d84720e5c606871e983719243324c19847228825bbcae116ed305e316862496ef18c45bb486790ce06842b64c159dda11c2609c0c310190b3659982fd059904c60628130896b2ccc0da84b49823297474341ed807607b2607c23909261704606c4950b4d302e13c832097cf15945f34bdb96062b4446b88b10e3227245178bda97af2f5c3f64c099136148433c85b504d206825b6c1b116d9119e3d187290fa10fc61f88466936b2c0c56889b4980f09fc3374bff94462e125feccf50e1a33ca454cf5f06c911b65fb88a8814f0324053846c97f70b9412e8616901b0b740d4880c97f3083c3004bf59d0e2fce74e8b6897e33b343604bed879e10fe21f87c497533a1c74e85f50dd22ea22f3c0c50bce10b25f4c56b012a09ca5f3c56312310f0e0d483c297533a0c5b48ba31db62ea25f0c6c315192eb66cf8da70c122eb25efc85f032a1e825edc9f517a12f6645e85ac97ab1a345e8459b9b3e166435d8b650b351a862218634878f26f435043c5852e0f1c1e24b3d967a0a941dd4b219ee226c47b946d987b2226220ac6d908291b9659084148db71b6436d441996421b6a19bc33708310fc619b83f08beb17d43724b818bea3b1a5b4c5f51d890dd61ba8b68818f031c5b44b239bda2c8a5b3cd8516cd2ca628b8b288daf1b5c5994a5993de1ad450184311656031452c410385da040a0c5c2350315185630a8b32929b2e0459a4717929a1c5a404c8091675218e00f8862949708cc525486f85da21ba461c8d9118525b64b68b3082e704340b9435f917a0d7a3bcc4430ef12f4e1e787aa97a327bc4874bcf848e022413745a78112169a313ccf519e6189c4234bcd879e110c3df49b38c9e26ca5e4cef11d9a3b6a1aac3550659262e04685c68f3f21e40cb409b8c9a1e7a042c09b01091da60d487688b37262c2cd4bc786f611145a44bc59bba2e12428c7a310a12f0e6e88624878b0f142d94bc19d9a3b5a1ccc3cf06d9070e0e18398859b2ccc16b82cc977f110c23e87be8faf1be43eb4bbd8b1e18225dcc70d12150da61b48b6696d73a6c5b54bb78c5a3742406c301059d1b5e54a86d68e6719243994627800a1c32151c1f3021a16d2150cdc71b92203415182a10c4d185643c861489f713ec7b449159d1e3a444a089149743354c5978b311ace21fc5d0498f931e2daa5dac03716552ece7418ba2976321941674baf81a6034426f4bad96c60a7c6e84b9d8b1e2e725d5c03b03e52ea67788ec114923b5c23a8539946e14e25d3cdeb1645246e7b8891b1ee52e966c18b668317058c0c54ba39d322daa1e2c3c5052d2e86300858e973f09141238318973b36a41b24b9b8086010447b489d8de23bc45148a4911392d362c78da88c83163c30544ff8c8213fa35fcb4d0d7d2e667388e8297273b5c5c7ce9916d63b025c4cb59000a283a5b1cda91b66288c6dd8b62970f3b5c51b4b859bce0e625c1c58f1b5236ea042c0850d29227637c8a090faf1f5c37943c385ae09041e140dd9666037444e4b8191622b444334b7f9ee208247b9438980a203041c44b7d952a0c6c2f7811c961b1a0430e45e783561252250c5e70941114e17584531619197e06182d90cbd2dee18d83eb8c961cca1bfc37f07d61afc1dfc3bf1ccd289e5138b798d7a1afa5bbc9bd0d3104ae0958b2c96eb2cb450e864f0cd52c1e59b8a1d160d2dce35a8a170c3124ae45885f291532cdc4de892a858f090c3db82c705ae2cca21dc457087610ba1e1c30107851c5e454871696df01d418e4b6d82c62b3a560c8a90e31162e2c5858715812d666e382b11b912d5e1948320830b06140d24b53929e2cda587c37f0d7d245649c83208d8f1b1c27f453996b213ec29c8b0e86cb2d5c5ac8364875f2d4c1d789148de72d6437946bf96ae1afa0e1c3af16a6070a372cb570dc914565ab851483730ebc0dc437f875e2d4c1bf460f875e2d4c3074599875e2d4c2cc4605875e18124c5c3af16a6262a20dc3af16a6106a206c3af0819083e1d7820e8b1f2d4c2c7458d96a60ebc2c646d196a61b42005cb53001636746d8433796b20cda27fcb5909fd2dae5ab8eae96d32d4c6cd4b6796a636622facb571d6115de2bb866a894317d425084be8f8b10b45bb84348e531fcc3e2446f8cae10aa1f5cb5316ae0ebc1f586bf0d8a11ba124c2490e512d9614f8db28413246c19488b28403)))) (q (q (ReplayFast.packedGroup 6 0x19419d819316710cee245838f0c321ad43e78b2d166e250459c8ad1157612241c687770f7e11142248623134629f44588a1f091a178419d88f503360cd20c9c37716060e3c29f854d035a06f41d08c390c321ad43e78b371282019444c8c370eee0c943fc87bf089225343118b2d07ca111422483df069a1c740c9833c869b22c43118ad117de2c0457d8abb069a287c40c899e87cb2b445808afb0d06208438e834c87bf22c45688c230342176c38e8a1e86ef2c0c1bb439b93760d021bbc377165a116c1c7839b0922124c59c865708de10bc58c849514fa2c6c1ef8b2a87370e3c1cd83d907b630da1efc6b9165a2ce45e38449116213721d0c89b0a150e6e1bb8b2d071e116c21580d700ca0e2c61b4377965612141bb838f0a7e30e440583a1071e14fc2a68b190c321ad43e78377155e2a9c5f7806510320e6a1d0c87909ad0e6e1c7853f0a9a2c640de893f071630dc3bb8b9f0b7a12bc05e8c590f790dde24280d3104220f44178aaf17de2c0457d838f0a7e153458c84b70d6a0e3c29f854d035a142c44d8b370c9e224452288bd13760d04579881e869b18cc45889bb13720d043a38a3114bd0d261c786f5092d0d0e0ff819e816702cc1084065871e0192033c5b300ce0c7219ac66317ba198215ccb3914fa1d04517805e80cb0e8459b894f00ca2bac19a848b06860ae459c4343906a173c55d43358a7e30e403242b995a2253c14bc7b714a905de0c689fa81cb202418c80550955036e113831c80cb2cac07283a1166e111414b806509160e8459c8ad101b62cdc4a7817712750a5e596823b16722b444a78aeb0f6e2af211dcb03169105de11d8aeb157502e614b82770afe02a40bb817280cb01941d08b3915a22cdc4a78aeb0f6e2af2032c0e5088a2cdc4a7853f16060b2c5a481bd00ca034c3bb80b90c321ad41a6406587422c0c29f80e5059606f419a850b0a220e8c28e8b3915022c9c56880db01be1bd42228b37129e13d423f87bf085e02e435a8459186e0d0c0328061069e310c2bf8bdb06921d2c337884f033e2a9443b82b90a450d2614b858306920a721a6cb371122247c19e42b9857228c21a4c8bd11210a5e2be8296823f27fc08f434789d2138c5a24341936e12342f0839a826b1eb452b40ed946a2e4c77640df81da037c159412b967229f42f085db0efe0c6c337861d116503960728b2a823f2bec566867681cb036c59b80e508aa0e8429f834d1671039606d83a1166e253c29f812b01b60e8459b894f09ea14fc08f805706161f3c5a4845b018a039405c83e5068e0d241ef83dd014204d4241832b068104ae596805706161f3c22d80e5025602e41f2834701420dda22ac3a11606253c245893a869b13d44f78c5506262c0c4a78ad1031a0d343e087c309b2167c38e87550b1622ea189c8df06250d364a78ad115d62af21a0ca03129e2ce45688a7d0c66253424d8c40866b115456f861901721dda14bcb45052e0b84139411f823e0e8459b894f0f6e2bac55e8ad11671047e06d83a10476047c2458b37129e2bac55d8ad11671047e06d853f18aa1dec2a6850b037a047c06d86b5074214fc62a823b09ea05c208fc61901720f943bb842f035a0e845808afb04762cdc575811e801316241868008823f047c4a78b3906822b44319834d157614ac5168a2f0a4a2a5419a880e873f02a413642b3831a133a0b8cb37129e224445e8aeb10ee193c43c8b3915a22aec0c682b5145e133c54a82b3116622240fd40db8742036c59b8aeb0f6e253c5818abd15a22ce206dc17101b50dde61f83dc81b72cb459b83a115d61edc4a7837701b62ce21bbcb2d166e2bac4a787ec81b7116c29f8ad11576122c1bb80db0a9a0e7c05c81bd0cae10ba3f6c3a10f6e2ce45688abb1656122c59c8a7d08b613d43e780c50172195461b8325112613720b8cb39166e193c1d087b715d626cc43c881f129e13d429f8ad115d22af455d8afb091628b41038a810f32153454a81bd0e462cac62e861901721ddc61b842f064a1124222863306361fb4246837102e2251e4a388f498bb1ad422d87bc8fdb13d430c80b907ca1ddc3f643bd863a0ef402783b498b70c2c255452d8d1a14b262cc8bd15e5315e3438b7a98ab226c2854b7b8f4621e43a8448189022dea404c1c51011314e04380ad13390abe0c7835c85570abc155831c98a314fc26e889b0a152cf63ae867a834f09140d3431f863e0eee4638ba484472cf411183ba989f04f42394c4d9f02143a5f5c22712850e6e2d485dc81b7015c29f87c508b60e7c1cd842b076a143406d80d7016e20223f2c7e517d61f9a2d2c5a51ee1011635c80449897091c2de47cf871e1f3a1b0c34306920d82624c459085d311e40181a30d090ace2f087c7032e1e841598a9480cf023c0334c4580b2015c3324b27835a2c9a621c2ed01fd310624685e111e930fe1a483de987b2ce44b9848d11131d1c33747a990b21ea435244538a3a114a18fc60711122d9a111c223063d0cf643c833c8ab3030c2ac4c3b917a19ca072c0df01ca0ed2540ca810a1526d63db871d136930e60b6854c986f14fc49f88090a990e861d08b2a88df116c2374bdb967205740b48747146219ba404c1bd06311bd602a8736874325041d08b3917b62cda2acc1c106021bd21d0c38f0a7e0e842ac8b190a990e861c78b371282) (q (ReplayFast.packedGroup 6 0x267440686508107280c7d48f5f018a2cc459d8537166e253c76688b1035a3be4218832908be046450180c50c563e0459d85ab13762da476d8ef1149228247b487010de63de47b88f730b4a26c427485fd026e001c4ac85bf010616b432841198be619445928959022e046440684c488bb1ae45958b39166e253c45885b7165e2c0458186b916561dec46d8b3b071e0e141cb8bef16721ff423580c5166214dc59b894f116206b457d845d129e122c5758aba88bb194444d880f11fe1e045cd8623126224bc22e89bb168e2a941728663020e267409f82210ced203e59c88b111b6226c5cd82e50c2d070e59d83851cce2cbc598887f1aa626346b38d6f174a06b466483e91742031c6d68da91b82187c32f8989071e39ec00586d30db61b8c7d48537166e18ac7668395072e3e0403083e70e3e3adc0c4848902c61d6c5d4899d0ca239bc0ec873f17f636cc0e1480d83b2075430b45f389162bac55d45ad89121c7a235c0c516622cec29b8b37129e2ce445881ad155a2a9c242877f1136144c28f85b50cf20434134849b0f7e23fc47d80430ffe10c4194846108be16b43c482db1376065449282f10bfa2a1c0038a89068e11aa2d6c69d0be622f42c084e90b5911ae2358a708fff12542ae875a8ffb2cdc4de815702ba253c57587fb17ee24da3f6c1d30b21070e5978b3110fe354c4c68d671ade2e945d68b851bba03440e1462596da1c7a0e1cb2f166221fc6b38d531b3e2194305880d0c4a2cb466e888b14ce189c0e141eb965e087401d82a283a7074c0f586988f7f280c22188668eff2cec29b84850ca11dee59b86b9165e2cc459d81ad17de15a44a78b2f16621c6c2458aeb15751d56467871688bb16d433c826908b91d1659d84870e351b6646d88fc8d93166460b465f974e2c8c6ee865f16c51ae65688b388d670c6438f8b1a8cfb2cb466f88af0c0919de43985cf0d65198e0c7818d10e6173c3f5461d8d021db22e7c7fd02a9167e73385ba8b131b2436383f08aff121459d444988922caa2bec48513f9023600683d5011a1a52295cb37142e1b6206dcd791af62cc444680da8a471edc55b451d966608fc49344e38486249a26cc3cf15e112e64a78b36896f2cac04a82e5153912466648b2b165a337c457859a88df0fa43068d6f174a18042c78bad1b3e16640e18b650c49116606980d109ad115645e84c88857299c313441d966e09443ff43498d0e0d221f2ca7d184500261c78008878b1d9450743b795a20eda1dec8d717a10ee6461831a876f1c7455c40ad840e1b5a042c0850631021e0568087042d02165cf8a0b01090ed643e84a287171d1423340b381660d72157c309055d0dde0c08bea869321e44284065942e0ec2004cb3900ca2cdc5688009129e0a5a159c5150dd101965958065165a0acc1c48349069b004c00b834c8693111424a8130867f0c441f6420190f20cfa032c48505660ddc59b8065001227bc3438a170402237c4f5406580ca0e2c1a48013186d0d263bb83488763065c0fd4377929e2cda1a6c493186d0ace1598b2a8683160c48c4313835a1cac10b428185022f5c3c142b3967229f415989ef11620c4c0048b3712960d04245834d090a0d021a6cad105722ae43e184d90b3e1c621a0c2b3166e252c59c800906822b4414b4341966e2ce453e82b313de22c41898065071630dc19289b4840301941c5853f1872252c4f78b3914fa22c40048687142e27ac4058c3711ba0c94568831b04021852159cb3905662cdc568800912820a5a08fc861023d0cfe3da876c86771ddc21642b385661d742428b3900120ae455a8a2d0ae21e6458c86d70f9e2cb2159cb37167200245688941139108ee4418b130641088e42c874b0cf9064e318846682e321cc1b8412b861612e2073c797133900260048b2a817326345d28d671add00261bb819312ca00242458bef16722b4455d8aeb166d00261bb838f0a7e15340d68193166e0e8461c896516062fbc5808afb00122cb422d80c51692039c54c84451672188c45889bb136e02e442a8b050856298c44440b993762ce445880b881cf2cdc4b2833a80130ddc1c7853f0a9a24fc0c981bd08fa202c285896516062fbc0958445167208ec0b88aa5145e28b454a8009069902e65ed8340801300240d685110a3a11140de853f071e30e45bd887909ae0bb419f83b707720f141d8841d0eee0354159829d0b060a3414380b901ce023c11183bc87630ec4217433f966e193c4b2838f0a7e0ed459b86b5067e247c44843b5885e1ddc06a83b5143a31121a6cb3710f2193c50e87bc82e30ddc59c8ad103262cdc4b28bef15d62aea095c377069a2a64552880b0a7e0e3c1f28193166e0e845818bef16022bec59c88b108aa04ac0628a1d02e104ae1bb838f032614fc1a68b39145a0e845818afb16022fbc40583e5154a2a64458845512ca2ce445882b90a7e0e3c61c8b3710f2193c26b8a1d02e219cc22d88bd0caa0acc0958c5088ab14fc1c78c390e462cdc4b288790c9e207c62e842b018a28743de442b8caa2ca41b8848d0bc2251a1a6c377101614fc1c78c3907ca1c8c0c98965166e2fbc5808afb15d6193c55d8ac7143a12fc3398a45122225cc1a643e586ee064c5f786810d060f9438e8b3887cb2cdc4b2833a869b25e4424433b96722b445758aba83272cac1bb8b0317de) (ReplayFast.packedGroup 6 0x34c4f183d308861fe416e85df15a62d8456c8739148600cc4e283ee86a71214510430394fa187a167c0050e55095659580d304aa0d4c1e7848501ee06d416e88b5106a0e541cb8c1f04a60b3c18181a700d22a1a1a9c687165a1564595425584aa2ce216bc2d71761095642188dd166d03de0698768806308740268139007600c403940a78a6214f45a240a388ae10e4218406987b60954595844306a6022c3c380691486028c07b80a6947f27bc611489396760e3c584469b8d36025c07f45eb963a28fa2e9c5d30bd60472357c8cf0d5d1bce7608edd0de228a437c88930de52eb6062890a971b090c5c6461f8c3e2ce25d4ca35172f2fc47774b8d8ab62ada5c5c38f02312dee3b8876288db2cdc32389bd15d6253c2368a4496ef063c0c687e2927f2cbc3b2867a87272cec1c9893e96df2cec29b84850a112d9659d84890a992d8e58c856882330f3c08c42bb85da0aec26b4979870a2a0a3e4c0590f9117ce59584830be60c7247ccb310a6e23e231ec6210c7a199a450c1ad114124d659a815702ba12344a7869a86eb0dd46bc80c7131a354c6a88b971af50f2649a83c887bb2cd459b895307b9149644d85248f7f11143df439b87362cba1efc3df16711b26068897888df1b2423740e581ca2cc24b8c97118792ca61cb8c1c94af25445ea446b890a295a20dc41b08d51ace40486b2901b106c4064b2797b62cba592cc371675173e0b48c328b8b28542e24317862e173a225c44b16752c6e62d8b30811b091c046418183022cc2140c25705010d361a68b3a941f283c599437786ee2cc2100c20116650ef64a583bc867b0cf45964a83964e2cea04dc951013524e65bb8b34900f2afc6008ab88fd72f5c3f5411f9506047a19ac335165913962728b3287230e444034805900a2fd22d3c939166508de11b85a680a70e4c02943eb92a20faa230c44908c11f363e68ee295f30e145f64af3803a006406d4af18046007c06d45f18afe17c2566c04301fd2b1e59d854d1722142a55ac4711dda3bbc3158eb90d812a9e59d8ab90acf122c2b349f193e22cd254fc8090ad12a76195865a95332cd42b58239166a02541f783f3014a03ac0334a8989a62e2c2674a878e3e2b6a53dc38f0865298628f8a60938b059c4e2479b8f3617722e2c6b5143a17142184a7189ea0fba52fcb6f0d51295e2c38c188f9b3b9403587cc94ab33245958cdd165a163c1d78d791af6220c27e8626943f0b6c34f4a0b835a2cba4ffc117021127c619983ee93a31c3419a473d92c6258439e84c083af076c0eb80fe939b2a7c1f949c580ea2522383c1370e0d268e55080e1099d267e59a844301160fba4c8c32f06ad15be59a856f080a26424bcc2d91859251e59a856b079e0fba49bc4f507e924961578b8d0419244642f816b0f4110ce2218432827f199409f86fc92032ce43a58ad305a51ea65998b030f5a27443d448df9606257446ec297180a24ea469c7ad11772b4c55d4899967606f424982ca8977287c25d867891273de47b48a09149222365e08ef2911706b428248898bbe15ac55f44c995f21322436c51b025a2cdc25786b515d6257433946b98d7209b4055807f12852156120856b014921464e289cd168d20d60688bcc901f18ac75c480d88d62e123fecb37142a15823bdc9f10a351c067778a3489ab1ad43394351895213520bcc173068a0d440bc46b980f602644a1467796620c74395807f1339198e02a859483db07b418e465f85ca29ea32bcb310e560c740c1899c852b063418582948c3f1d2c42742199656086439584830be702444ac4213913607aa0c0c2190302084a2d9c1d9133916b6569871d158516ae04589588b1b08440c7859510f2234a283cb2b05ca00ec30b444b8a6e141a095cb310a7e015c095414b96560244225814b01f90c7e3068b311ace35bc18f45899b4e370443644fd844e2cc20c2c31d0b660612262c1410e7902ce02c80b288d70fa43068d6f174a36a42c68bb708dd117624484870eed09a67bc850f0b1104c632b898a8233110c0984083967222c43bd88db16762cdc38c894f070a1ae45978b31035a2fbc29b87fd01062cb450e811908ba2cdc5f78b31165e2cec0d686b90ef6236c1c287fd0106046429b894f08d62cdc5f78b3916622cbc59d81ad0d721dec46d8b03071e0e147c08f4916561ff404181191ebe3ea443f8d53131a359c6b78ba519ba083c5d08da9165a28744a7862b1d9a186c7338e7b072a0e5c77c80c71b5a002c44d84fd098a2a942d68881038609240c6829f16da17646ee875f06ca1ddc75b85ab04d2082a2d6cb37165a28744a788b109361e2447d85ed033a175419a864b0e3913165758aba88d719442458aeb1575117657588911576122c5178651152a226c19e890111fd09a62578674838721e440f4119966e2cb450e894f167222c45568aa70efe226c2da867904d2126c3c488fb0bda0674327833481072cac5818bef16761ae459c8f490ef61ff41c78385072e236c5978b0108d611747d48f5f018a2cc459d8537166e18ac766838f0c360e147338e7b072e2cbc0d68ef91f02354c4c680c7001621fc6b38d6f174a36b43698a0307d22e846d48dc10c3e1b6c32f86e313123a1c74e85f50dd228a404181c312b204e409b891b0df21bcc7bc8f69141229247788edb16d23adc23e81890912))) (q (q (ReplayFast.packedGroup 6 0xc0c26b8901114e1d940df81bb032e119a0e6c2fd04a637743d68d6706ea2d5c42c85a1039a2cdc4b083c519be083c18f8c6b0dca2e9c6368b5d199116865ab85a1135e130459b47a993c61ea2129cb3916622cec1c28c7503820bf456989130ad214dc5978b4110b21d2c18188a711e6259c33d8aa712d2094a63ac48b0f310bf659d8b311666034417e831f041e29cc66e47a98f522d5a4b3cb2f10b2259a5a8cd6706ea0c7c6358ddd16a231c25aecd6716622cb466f88af16b929561f48a5496af359c1ba836918d637743728ba716ae31b25f2c4c1166d0bf66ef8b331ace0dd45988c6b1b5a1b945d38bd905fa2f922eec4fd0bb92d7e3698b5e98e731b46358c71974e1b925afcb5f0dc9094e4b2825298df083c3064c6d9b5a36a45aa4bd99b6618b45ec4c6b801636b43694c69965a337c45781b898cf0dd46cf800b1b561b4a490c921165d282e0048a0a9853253c59b45998b3230a2632ce7b1d06263a277c4ef166d262e1e8898a8d631ac45974c63965611443544925871e2d22046c01301191a8e5988309031e24921e0c3c10d45318635a89df133711141c2842e8ef702542b5899a825b04b435a877a933709144cd4497870a125a62fc0af0b5d055643d815495171b0c5454c5b9042020a62ccad11671315618482fd0ed931460048b348f3f2cb454a879e845f2cc4117885796620c2c42b492b95c224aa541cb3b0a6e2a0a553c7c3064a2cec1c2816d16622a9c29b8b03107a20ac1658a530e6e0e2402c8b2d070a111422e842f166e1ad457b4c49929e2bac28c417d82c205f42498696988b0e3c6244c418c9e285c3394b979d721b0c5cb489f9666030c44f45ab96561ddc2d546698c621fd44de8668975b2eb45954a6d9ee23dcc53684eb0f0e2cbc61fc87f166130f63c2886697bf24cc5ef4b6b864a1c7a1b6c013001a11f41b646bd8ad61506242855e88c72e8c5b586c50d790fb6231854107d930de35d8c3395e62c4c5c4444d966a11345cf49939662015c2a289929863258c46e4c2f85720c6a468c44911a22caa616c64f0d3d225e2208003112d2486490868498430c0416b44418b2e2cda200cb3b035a2dba0aac155186212fa014c0350052250a098c39502621c7a1fdc40107f6087a19cc57505ce110419c450d870a143260ec8b9166d27c60d68023003e006c29b86568b930b942e544c7812a17220a1caeb098e2ada093cb2f0286049c53e85db127d244e59d8385122504d64a7813484d32824134444d889a27c260dc1390076042239cc7391665305e4028c0195d630ba5fdc48b0e352ed618086c886f711141bd8b4896bf16245d344a390b22ed459743079662128c2ca8301060d05c63f5887b02e1154e2458a5b0aa6146254ecb5f1671123e54e87cc834f123c0d346e188860cea36ec6dd0dc21b147434855943a2cda37ecb3b0a7e21522c9c3e90c010c5e3278a1d0df90556498892f062e164c0aa429194b60a424c9cb31031a264a5fac71f0c31149e107852697e335bc5d24bc5965a2a5460d831a94472e9c1208ddc8cf319e459c430794462f1217bc30705be0bdc5a3469b966a15b4501869a97db022c34a4beb965604fc3544a01812e28025f2c23305b219b25f1cb35129615b25edca15117219ca5eccdbf1ba929a65318a69168d2f5e440853c976739ec30d8bb28d171a2c59c478796261e1a52ac60114a92afe3db8abe9367177c5b083ee8d1704344e58c050d150a460c782911365019659688790c9e01925e8cb3b0a6a2f422b8cb3b071e15c25eac64f142e12a25e8c38f0a991e4e08681630cf51d6643c864f04a105460a880fc830f061c3ac4355865e0d52110c2210f262cba4f8cb35012a15ac4f846798cf22f8c345473b9606257439d4bc780b225b2048c14d012203f25dbc7b713652ec653e866e9423284427084e712310aae185818d12850a9e12c82790fa10a9615582a705560a9405342a7814e0a9c18e4827958e209c2a645e997b224a20f4c1e90bd206bc19049678e9624fa3d4c96712d22ccc3b287a896af0fa45d043c5878a2cca134cf690df609a25a8cd6706ea0c7c6d68b551b5221145d0492197ca19fa179c92105e624a258ecb31038a014458d4a519aa635440ed81e30349290e5968a1d067927164a78b3692df110c23c48cd90ca29e21f2c5db07c90bd617a85fc9117253c16a8b3490ab2cec32c854c8f0f220c5ab80da8e730904466465d98422cda29ec65b00061f32298c679135a226c4458b2e85ff01a4598424b8cba0bfc125871f11890f0e38e8a50876f025442a42dd929e0eda12ac71d15a6201a0ffc4430be501a612a8b39108601a446e8b368357307c07bc397035501a603483c3165901a60da8b390ed201a459a88b101ee20e45688531167214f40ff82dc8a7b28bc2da4531952a28b459b88350e2d0b7659b8aeb136509560348b35129e2cda129c38516a101a659c8255166e14c412a89e30a7a296c59c825501ee034c0da83d30e7216143b4878716560b7445a8395072e094c60f8b2d00d21c7c193875b152a043445382b70b6914c64f1853107a62cac45a8395072e094c1a9453195d61ce42988b2a906b236c2b44787906a2caa3b4c89b0efd1ce659b81cd1072210c55f8961091628bc38e8a950f320c8c5968b2b072a0c04364453d9656095459c853192de) (ReplayFast.packedGroup 6 0x2cac59a83cf0886078459788590b8a1d2c0938a7d18e22bac56987a300b2160459680c5145e2cec5958b35079e110c2e28aeb0f4614dc5568a2d15661c74192864d0952077c39481bd055d077e59d87a302f21634543414b81662cd42218b2f14fa1d2c2da809518d902ce59d84850a6e2cac02c8401158e06b46468395029602cc0ef414b8b2a2cac22181d103b207540a5458d93ea11922c0c8790c9e1d643ca8321115a22dc50f866e86a7034c5e641e183be161c05941df86a62cea0a5c75b08f502ce59d8537090a2b1c1ca84010a3e144c0d68aeb0f462cac22185810b0a02cc59680c5123225640458c2d03121a5c0ef81e10e1d02ce02c88790c9e0a442f6875901661f243ca858d0642232410e81d903aa00140a5831c922318a44a889b908cd1a8e5ef8ae100b212344a8831b02d624443f785fb0c8e1a8a4a8c62912a21a62286c1ad0a1932361cb872e871705640b4838a96bb2cbc6a8888316b9322e0fc87d099130e3c28b4c8780b2063c108463f8c7e0c6a642c4631d81320e6b78a56990320f441b47f18fe21faa63fc607118e2d3263ec16302bd31ee27a836e98f30e3c5d84c779d722fca1c3c017002a0e1c21f4a7197462622398c6790bbe29c21c0c3810e610cfe2c2845f067d238660888e096af39bc5ab44818bde1202639cb4d177931c60cc81950cfd2d5e4b48b5698db13d44a346f39d721bca258cb3b090a12c2635cb3b12da05e260fc87f19be31bc6b78ba5165a2e9c61a8ddd1b76307c5a68cc70c091ee61c187b898c313fc7c084768a372cb404f81370a35290642e8a4091ab235438c49939662282c4c9498b98522b0a470cbf311c2262a627c29f075109a676d86ed1de228a452482689883367c56e4a8b951628d2464c5850b022d12426cb2b1192110c621436f812a2132083cb2b06de041c63180431845109e2138ef8987f2f646cf858897632cec29f8ac6925739bc4954a5997622ce234ec09718c51676581859c8adb2cdc34e857316561ad450a8a59165a1eac2b64c2d8e3e2a7a610cb37143a2242308ce710c212f6e0ca88fa95172a2c5cb4bbb89962eec2674bd5864a1c722b1c5810ac615023b3c4e50fce1d9a5d0c87915452e3624582cb0a6e2cea1cfc0af073d21ae59980c310d52e1618c847d06ad1c6645387188fcf071c59846a38fd21a8c3f34b81870a10f2511c8af0372295c5d38c35144637746dd8c131aa2181a5b4cf7114d63dca286c5210a192d9e26088dc96bf032c4624b5d97f219025abcbf313161b1474142af8fd20abc3f2417996761c7c2b4403d863a00f401d81788b632cac22185b081e736ec1f48da681e303cc07843e987d22d9c6b3859296a31ad4217426b966e193c530426584ca09ac07f4aa19542038426543fb96620d742ca830d07f61caa4b7c09512dd1e6e2f0879a8f271e4c0af4b238d76036c3204add977a0ea44688aa7853e281254dc3f30066252252bcba5118e083a166c641118e182a0d4c1a9059922fe243835b117d259e29a8a88878f2cdc32283c691331cd438d87991136259c5994685967614dc44c436b965e29f452b42798e8e09e4342422384462cba078c36b01e2313a4e3c9c706411af62c382390d79298659b8a1d017929762c9864094af176c4b34a55916227bc47f4a059b6619022cecb330d0e1672189c537062527c66dd8c3493a7296c2c388d28eab1d5418d420f841e2d9c6b38bf89367181c5a68c3f1aa11b463688b5e935f182444586d317b231c20dccc6f0371262e74f8b6893133a7c5c045f59d3e17d24bcce9d17011b7652e86dc92d32974744495b93121b72495c9891d11243e6e98b2291a3374c5c2437586ea36aa005c3750015031e0638daa9117031c6d64609818e002a1d7c3af0c11182e1d7860a8c0f0ebc6d443e987d2181a306c3e90c19083e10786068497030c12547bb93a623423d4c1a9184101960328b368b5700542d546af8d6a30b2237c1490d5d106e20d846e898b1eec26247a591ae295a399c92b166905f60de817c8e43310459b470792b62f6a155c2ab16611b965ea8b368cd32b444d946018e0e2caa2d0cadd1409163e4ae888a85cf0b9c530430386062ce22bbc9791675135e06b898a886b15dc59643c58c8e19a218fc9f116610bf632487b50e41061e11a81868577122c5c6425381a60aea04dc7a5013507366ee83e90c1a031c18f8c6b0dca2e9c5ae8c6c837f235c48741bb83760bf41298cc9160637746b3837507d20c7c63586e5174e31b45ae868716a106ee0dd82531bba2cec1c2844516620f140e680d318c210b45418d51086a0e241f48b371ace0dd4598831f18d61b945d38c6d15d606fa21acd6706ea33741078a55063e31ca1e2cb3b070a2cc45418b2e839b06ec1298ddd16760e142228d6706ea2cc40e682fd0376094c1e2885910f2135c3b7877116722b4c3a58a7d114a1ccc59a83cf154d0f161298ddd16760e146b38375166210f466e820f063e31ac3728ba718da29545418d50839b2cb466f8389018a10f4107842f063e2cdc35a8c6b0dca2e9c6368aeb037f0e1429b8a831aa218042c7888316261fec59a83cd07a211fc4048b648377094c6ee82fd16760e142228d6706ea25943d481cd15562a6c216843d086a034c5968cdd0d6a083c59c831f18d61b945d38c6d10f22e8442c874b14fa)) (q (ReplayFast.packedGroup 6 0x2bbc1088743152e35bc66e8ddd043a0e0c1508b7f091e0824664860d1116359c75c8b350c122cac7af8365169a0abc30284cb012a038442342db80b22cec0cd8b1b1659057e0cd80b3166e057c59782d1165a2cec02c85ef179612ac16d83c309162a9438e864b0ce622f4146829c87872bac46942d19676016458d415f889a02cc59b8b3b0a6e01645958c8d033617bc2ca815f0f5a22c41f583c30e3a234c3aa830301062074168415f82be2cd2226cb2d00b2066c58d8b3a86a72b4c3d68b0312ba2bac55e42db8f5a0f0c3408c5509550a1659a8095126e0c0a0f0c61b17e5057e1428aeb03c2057a168c7430fc21a420cdc19b10f22b4c3d685ed0bde2f2c1a98b3703862bac327878b064222dc25484bd1556130416882db0e861aaa1eac71d18910d4e0cd85ef0166095459b419b81662cac596819b06a62cac59680c501660c1c59b4353965e2cdc59d88df18a2031422d838f0a2d0c1e575858f167631e40f0c48b11a5066e664860d165631a41c1888b17b22cb44578cdf0c1236cc31686d5016607840598353089a2cdc59d819b1d722bac77c8e7b1f52016429b81d50c363d7c59d85370aee399c5958443165a031418f830702b2000c29e85f307aa00845904307967614dc2bb8e671656110c5968917060e0f520f0cd510c0e36ec61a8415166e237c06284b1165e3be4575862d1b6636ec61a8b3b0e96216473d8fa900b214dc0ea81e115d62cbc3a5885915a6253c624813515d2122c57d86511136049c38e809b0c52193425b41e19d72183c733861b14fa049c36f8b3f18e214545f9891704aa07846ee8bff1cde3a0c5d18f811ebe1bcc7a442558f5a30c412a460f8e6e140423f44b7907a0e2c1cd865c89632cbc59d874b10b22b4c59a8c4909162e3429b854d0ca2236c093885b12221c72183c48f012a141a0cdc35316563b3459b8ef910fe39ec664860d18d20e0c0598ad31f520164236862b18922cec7c08f5f09162fec5c688b10a6e236c73386511e92186c44d819b122e332430686091b6618b436a888b17b21b6c3718b2b165a22bc66f8d670cfa2d346dd8c35167e30ac3748a290fae28245248ef11db625e45d18e831cde0c1c5e181dd1aa6183a226c3531df239ec0598ad31f52016459a8eb7167622c459b862b15d631247af848b17f62e3429b88db1cce19440ea861b1136066c48b83d5999218343048db30c5a1b545958c690706222c5ec86db0dc614547a48f8110fe359c33e8b4d1b7630d459f8bf30dda28a43eb8a0914923bc47668eda86a702cc46f8b36832b39bc25b8e66816702cc11c8194848f282c3a88353166906560ca80b3179617b412388791676090c59b83d50ea2034c5958243089a193c43c83ba889b2cd43b58ada87ab2cec059876b0ad10eee6148aeb08390e0e1dd83e881b72bfc06d42478166065459d8c570ed615a20cacb2b01662cb40ca80c51676091c0598b3b090a1dac38d4247965e21643a58a7d024e31c41238b350ed62b6a123c0c5166e22b453e874b0e3a017a0cac19501662cac4848a7d166a1d2c42c8b2d16760e0c59d8537090a065459a8909165a01640d684010e36079c0ee81e5133a06241234383818a096c3b5896f1679091e5958443191a0e5423d4199966a09141ea844c832b2cdc484852d03322cac0598b2d12121ee459d8389166e14b44a58ae1142a1d2c42c84b10d0a121429b87e7162206542338247173e18c41c180010642226454088f3164d066646b89ef07ca26d20cac199032a1c5a3dccb3b07122cec12282470b821ee2484cb2f167602cc0d6876b0ad122b6570874b10b20c944888245150d16864f985a08feb3dc47b985a5122e29ac38543e38fea0f8a048c091165518f631e83208e2f2cbc42c894502da12c2387cf4906c91a8e5a68d670c091a5e5d08b2c8cab2bc4313463f8cb628da2d1c199032a25122c6cb03141d160629b84850a190ed646d865486bb27bc5f142af85220a341ae41d58f46191c3fa82ae83a3257c31f415f9656110c2a68651072a07540e881d902be11ea0f0c537165e21643d1883301860704180884106ba01f41da813316ed05ae25b859e8297226c5b740b3966e05ac0a58b2f0e9629f44588ae10b6a052c57080b302d62cbc42c874b14fa31c448881270e39077e1ed871f16c505ae59b87a3029622c459d85370aee100444d8485158e236c0cd8893035a02cc570805902d6052c4588b3b0a6e15dc200889b090a2b1c46d819b01662b840ef8587129e12940bb89390b01077e7af814b0c5618b44588b3b0a6e15dc200889b090a2b1c46d819b1126186c7a48e671cf621fc0598eb71f0233243068b2b1b6630a438c8aad145e24e42408917165a337c63488af1826295c6ee81cd11161b8c5ec851514462cfc5f986ed03c228540ef41e19df228a437c81e117fe39bc7418ba31d823b747788a4914123da47bc850f0a920fc427f84771eea3d947a98a351dda3b3476b416b8b6a1e1438b8743091a12044a88b2d15d61d540b587a1163624243514581917a22cc3b9848d0642126c2d141e1969a359c30241df93ea1bda0cdc19b17b502ce0a58b2b03be02cc59b41df965e216453e874b18e2049c59b8443079e17143a58a7d10b222c457085b515d62b844a7871d0ff618a42e7414b966e2cd45698b2b02962cd41e78b3b0d7a) (ReplayFast.packedGroup 6 0x9a67af8b21095a2274001831f0f99088e46d806d12ca0f441e6851910120576245854c809b066c59788590e96049c53e8b03166a2cdc0f58f8115a62bac7d485371df23324059804d12ca0f441e685191012122c38e854d0c9a0e5c38f8bb5031237740ae8b2f10b21e8c128899d105621f20aec25b1d7235444c683e911162f645d384b10c3639ec3168db30c121b5473386db0dc614545978a7d0e96216476688af0436287466f860717fe39bc5d982851e91013675c819b0c3639ec3168db31aa2263430486d51cce33241f4888b17b21b6c3718515016607ac59a8b2f012a29f43a5885916063b342218b371f022bac7d480c5115e14dc7af8ef90f561fe42e28397072a2ed46ee8ba709623b6c1118f4904d205740ab81d50cb601345bf889c84d33ae430d8e7b0c5a36cc6a8898d0c121b541f4888b17b21b6c3718515165e29f43a588590f460a145d98e6f17fe181c66f81c304d1096e0ab81650c42119a111c1c7101219ec0218479020a096c08885bc843712b4355899c83d7066c0f588b115c2088c200851f0a2614dc0d688350ed203dc19f80c516062cdc059853916022bec5578aad0606213c49c87850cf230f422c810d09361efc4fc87ff0f42217c2e2832900860bc4494821b0e2e22f44648347163d14e61118b030aee2f4a0f5c223090a1c6c1ca8537035a1da407b8b35079e110c5698aad0a72069c172836f012a15ac04284f507e607ac07586568aef110c1e780c5034e2a1c2d58111189514e659a8443079e0c0c27a836e850b3b6c3788a291d723d7c76086f3111a3b5c5908a4900d614e2111cb0304461ad45e98b35165e1d2c53e8aad00bd088e1118b03018a2cd456d8395079e110c036819b165e2cdc0598aeb155e2ab404a82850aee191c4e7865c8aef2cdc38c8aad155e2b4c5758b35079e2cbc53e874b10b2121429b87a303762a5c18189010aee13d451888f111ce0fbc41587650cfe08a42a7864d0c1e17a444b865c8aef2bac59788590f462a5c4808a3110561d943c1864d093617fc339426990f212b40cf8691107a0c5a0c9c1650325088e5978a7d0e962ab402f41bb966e1c6459788590e96049c53e81c71012088c0cf8325095a093441b419b818a22bc29b8f5f16063be43d18b37070a06ec1c48b8113363b3435a87371f522bac569857712ca3e0455d8b2f1aa23d242458a2d145e31d45c688590e962a0461c898d1bba06f40cd819f08fe337c59a8eb7041e18ac23687fb1116245c4418bd91ace33245d3880d04d11cde1c28b628e632cbc2428537070a209c52c8b1114610e9659a8443079e12141c28735074a0dba38bc7a30fe11bae1b3870b09591b9e7378bb31d810fb634388790ed90c462c2831107d905ae6648c2502d51b7e575895d0b591b364d184828d572cbc2f087ae8d232cbc2f087748c7b2bac3ca87590959183e0c18227133917ce53686408b4b1cc4344424f849e31f22d1cdb30c5a27c22d0c257152d0c4e44d850885c7083c5a68d6717f10a8e026831284372cbc10d82e30545146e18781ad0a6e05dc328851f1421087e0d682f9043e23e2280c5a516d20d9c3fa44b19cce39ec30d875288b32064041444d999219f21e1c05909550e7657e85a08707202428040db91062c4c06d41ff8042007c00c8b2b018a07fa1bbc5a516d22d1a134c6dd03c2145413441e19cf630440f0419587d2164c5a68bff165a0654632435389ea2e6a168ce711d06263a157c61b161d08be6e488011b8d03860ab8159122902ce59587ad01c202cc4b28b3b0fce06b40e08b2f10b21d2c4e28b35012a110c11785a7155629f433d8043060613d41f7826510f21162142cb3508860a12117c0b31656038459d81ad165e271459a822f088602543f388590e9606f44b28b2d018a1f143d5871f14fa19ec0218479020a044412d8bec845f257459b40b381c21eb402c8b3b0fce06b40e08b2f10b21d2c2d182af031a08bc50780b3145a28bc5528a950ea20c2437586e7128612a453e812710fa18f438e40b381662cdc57588d2855729f402f422f966e0abc0c680e1167606b43f38b2f10b2168c3a581c5172a06f45698b2b00b22cb418580c50a360b442458a7d024e1ac438e822f06ee0aac192831d10fa1c7c16d80df17090b6e59a848d12a10b460598b3715d6234a157c0b3166e3d7c070815f1df233243068b3b035a35441f4888b165e1d2c42c81c11bba07143f381bd1f021eb47d48b2b135e2f645758ba711a628b4517819b165a337c45780c50c0e2ffc36e82af08fa1fe438f812717a90abe7668b2f10b2168c59a8eb7001218ac28a8e7b0dd211b4608891703c23b6c7788a4908ea1f5c5048f48833721e454a875082bf2cec56987ad1606119455c839d145e27d2070ccc90c1a03846a883e911162cbc42c8b370166057c4b089630eca168c4a78b35165602542218eb912ca066c1a98ef91f022cec76687ad1f52182402c853705a22cb466e8f4909562bbc2ca83091bba116431b858f07ae1d343668e7b1cce0a845bf848f19ea186c30388a881c302cc59b815f129e2cd44b28b2b06a62cec29b80e1071e1d145b286e081c302cc59b8b3b0a6e15dc7338f490336063416d887f1656057c4a78b350886258c4b283531df23e047668ad30f5a3ea430680591cf617b42f7861b0f92130438e8d671636))))) (q (q (q (ReplayFast.packedGroup 6 0x193c29b804d0f462cbc42c874b00da236c53e80b30cc21a4431e406d90b21e8c61c83490d962b6a005c0b3166e013459a8443018a01b409f83850c36399c46d8ecd1df222bc73d8eb90f46026c0058105016a2cd4036857717a504167d4825518622bac38c8f810d061e2c1b58cc919be21fc17f860d0372295c6ee81cd1e92222c35186e317b2168c5ff8515096239bc5d98284816b2cdc59a8443079e1714036800b009a031409f88db0ab22cbc42c874b14fa14dc3d18b370ce2071c57587190f161d94326825116ee086a005cb37009a2cd422180c500da04fc04d83850c36399c46d8ecd1df222bc29b8f5f1cf63ae4316830910f220c46b38cdf1bba002c6378d6f14ae222c0b58b37009a2cd422180c500da04fc04d881710520c2405a8b3500da2f4c5978a7d0e9619ec02183cf018a110c04a8105022e04444b68c4b150d05ae7d4825518621c647c0836b199207fc0d6831f058619f463f891b0f9a1c3a09fc7c515b60f4c46e409b813601343d188db072e0e141ca813f05de21fc30d8e6708ca01b47668ef9018a39ec59b8f811e9205ac59a88db013604fc0368bd30aed05ae7d4825516f605ac18082d682d7354c4c686091ebe3ae459a862d1bba07fc5488d67063e0da448d85930f9a222c5ce413f8f46013459b8b2f16f61db42ac825481372cdc04d831f0f46013423283090a6e0b0c3e6887f1d720e1430d8e7b0c5a36cc6b3800b0daa399c43c8cdf18de35bc52b888b17b21b6c371851511b62cd40368ecd1df23d7c7c08f4902d6026c59a87a3009a1194184853705860e541cb8443079e15ac04a836f034e021409f83f282d73ea412a8b7b1aa60b8c2d184b11db6227448d81fe827f03ac32b40b5966a01b42bb8bd281372cdc02688db165e2dec12a8559165e216402684e50ede2cdc46d8b7b04aa1e8c232877f166a110c1e785c5018a01b41948bd3061214dc57584c1012a16b4192864d150e31ac3398189022e22f44ce86a90afa03ec05a82eb119101b60598b3711be1214036871b00da2cdc46f804d165e2164242874b024e1e8c3cc87670d1a1b7a036cb37009a1e8c036868f0d1a1b7a036c16b166e237c200809b009a2cd40d68a15018a14dc22187a305de2a44575806d0c9e04fc5bb85b3020101b659b831f0f9a01b20b5cb2f10b21d2c093809b166e01343d1816b0d1a1b7a0b5c7a3165e216459b88df009a1a9c18082d91651026e59b8537061221e404d81ad0586180c3e6806d9e922cdc46f84011f023ae40368397115e359c1ca862d19be31bc6b78a5711162f646d98c1f0962186c73d800b0daa399c36d86e30a2a1bb40d58ddd166a06b443f85371ebe110c026816b03ca079c0ee899d031211ea0b5cd5303fe05ac0ca891b1d862e5c76e888d08e2104c50486f91ed23de42878549066e13fc23b8f751eca3d4c20f8ecd0d81026e59788590e96049c3d1804d166e026c34686de81372cbc42c874b024e29f4439887b11ae0e7459a8b3711be0f3c50a8537088601343d1846501361dbc4af89eb13da2b4c38c86df03a20c9438f8189133a1aac2568a6918f619ba04dcb2f10b22cdc46f804d0ab21392036cb37074a237a026cb03166e01341c7806d165a020c59a8ae100122cbc04d8b03009a01b45968083166a282c2b8409b97f63122041c879071e14dc3d18b37010621e43d18485048e2f42041caeb15a6020c3a8854d08ba122c16a8aba8107034c340868305aa026a036c38f166e031422d8517166a00245978b09060d013659b804d165a020c0268b2d16062cdc0f588d9068e236c22180d30d022b6c0cd806c868f290c05941eb809a2cb443c8b370c9e28743d180b314860cd4340868315d62b4c5808afb03861c6438e87950af21fa45e284ad10be1fdc3a1836714ea0bc43444083966a0fac0f588210d061c743aa8083057108660d7821884d32cb43278a1d0f2a15e4256821990061e820f5cb37148602ca0eacb2d14861a040698a1d0c9e0cd443c87a30f2a15e4256892910061c4c45c8b7d12b20c9c0458a8683370f4c575809b8e3a234a026c53716061e8c59b80c5033607ac5758ad3009a2c5c2458a2f03aa2cdc46d88cf158e0e842a6882701362cbc0e281bd10421d2c462819f122107560598a2f145a122c59b894f11622bec5808ad315d6031429b87a303aa06b4284831308ce122c29b8b3715d62b4c5808afb129e28b451781d5035a0c4c45887a3088609a422c834708da110c2458537035a0c4c07b8b37129e22c457580c509361e8447f89770cba193438e85d50f120c842e2800508fa08640c4899c88cf119c3a487f30cde298c12b878302e220ac22c882f12a21d8c41b4467966e253c49c8a2f145a22c4569849b0f42010c2338b3710b6175418d8c5b0135119e24682e50d350d1e3a482810cdd075659788590e9629f4093831b0c9a026c31484b6809b2cdc0f58537018a2bac5698b350886088c02680f7035a07541e8847d14a6062428485b103b22672134c09503ce079430b41d58c5a36cc664860d0c121b5429b80c503d62cdc5758ad3166a110c111804d03fe02cc7a480f7035a2c0c7668eb91f023ea40cd861b1cce39ec7af8ef90f561fe42e2839505ca025428387a90d52246c6ee811b022e106466f8c6903aa1b8c52b851511162f645d384b11db62274134832b0f99) (q (ReplayFast.packedGroup 6 0x2a540598a4280c32cdc38c8b2d143a2b4c59780610eca258c3258681016619944158aeb1579018659b8b2d143a2b4c597874b10b202cc0308645066a07d46454061965e216453e874b033e1ac459b8719143a2b4c29b8127037612b4593879110fa1e3c13f824d120613d42d28551106e283c1fa84c10c962c0457d8aa500c1020e61c87990a9a16340e281bd016611f44628b5f17ea034c35a833c80c3214432e404d879e1af2018ca1d1251001e59b804d0106039c3d68119009a039c59b8ae1000e122c62440078016020c0d6800700b22c6a003cb370016020c003810501ee0e540c680c50d6a287409780a10ebd001e01888bd0016020c0828395031a03dc062800708222564030875e800f0e3c041804d01ce2cdc3d688db125224cc179800b0a6e06b41898651061e253c4588ae1018a026c49c84ad0ee605dc52d858312aa04d42b6832916022bec00383708063002c0418b3701ce01343d68105035a14dc328851f0a260404189838f072a236c018830f129e22c457080c515120a7457587730b0625543df81310246115c19480f112b2025c1f380610d320f744df83e108e60f2c1e441318a3e144c10f411997f62bac58b4007800e16fa082c1ad0a6e194428f8513061e0d0428d40e78016020c07380f7181d039e073871b0105039e041800b049e3032041c04d165e045c245804d020a2cbc3a58859024e2cdc3d681170e3a18a429b8a7d15c2039c0268105166e14dc597874b10b2049c53e88b115c20e141658c3905722c9c041819f05b62292073c119072a0e5c0058b370f5a063429b894f165e1d2c42c812714fa22c457080c5057219bc45283250c521cfc40487d10ef2098c1338aeb05f611e409a867f09ba2c0407382f4823330e42a686b1033e020c15382da822f1d2c1554105820a2cbc3a58859024e01340058b3702321d745978a7d10b21d2c0cf8127166e045a08cca7d1162236c24c81178e962b8429b85f114fa22c4155871d0ee611ac16d41058afe2cdc062804d165e00242228385020a29f43a58859001614dc3ae84a50cf602cc45e88ef11ca24a2082ca1516a104061c28a82816b296c61d8a888107110c062800b038a06f423e8083026210b2041cb3712ba057a026c08301ee06b459b8b35009a237c0628537016a002c0418b35031a03dc1ca810107a2294c3af410180162cd408084890261040659a800b010606b404d40b596ca2312018c1ad061600c204dc18b0261020e59b8b35009a2bac46f84430a6e02d459b8b35009a2bac0628083165e1d2c42c812704aa2b4c22185370446002c0c6839701360e5c00581bd08fa04c204dc10107a611f4469871d0136002c0c68537165e29f43a580c5133a2b3c131822112de248204dc25b165e29f43a580c5159e098c4b7809b0fdd04061ca8397018a2cd422185370016063404a84d7026217645298acf02fe098c4d184830d5102d63e283d107a60f34404815d11a5026e355899c81072cdc0268aeb11be03141c2838917020e1c1b683d310122e34469404d879e1af4005cb370016020c1c78a0b009a15a404d4083966e0134005809b01062cb450e88790c9e2b843d18537090a02d40d688b10b020c4c41a80b30cc208640808b2d10f21e8c59b8749050219ba080c4ad04d21c241f18a5b15da2b940c7857d117a24a417984bf0bfa290205acb37009a002c04d8083165a287443c864f15c21e8c59788590e9602cc3308a7d0d22064c05a88790f46207c59b40b5895a236c41a875d038219c204dcaeb0269020e59b800b15c2026c45880830c6224d2041c083166e1e8c0058ae1116206b43b480b3016a2174080892f10a6126c3a4866f050221ec534410185da06b42c08835018a1e8447f804308a2194c0808b6f027606b441a80f70a6e0cfc24280c50a26147c50888c90bd227ec2308189092902d6005809b010622c42c081ad106a1da405a8b37018a04140058083116206b43b48b3701ee031457087a30e921fcc2e78097034e12540d381ad090a1c6c0bc876b0cde1a54575825715e9041608b83c5137a18c45128733034e0b942288107020a179a08bc00b010616040d688350ed222c424d88ff08a21e8402181ad034e1cb40bc410581121c7a05acae10f462cdc4a589ef073a0d743888a5510ce24c42fd874902e2095c4bf4083965e21643a58a7d0106236c3ae819f0169020e0058083165e29f44588499016b2cdc575800b165e1d2c59b8ae1013621644888127009a1e8c4a785ac81072cbc53e874b10b203145708b37088a0e143ae819f032602d44a58a15010502d65c08b5112a6020a04dc443079e01b4005809b116206b43b480b517a615da05ac0c513de2e6c2d8409b966e110c1e785c500162b8402687a3165e21643a588b114fa049c04d8b2f0e96216459b81270a5a26d204dcaf9093202cc0c984ad07162bac4a786290b59020e5978a7d11621cc2005cb37166a002c04d8b2d0106237c62b857081370e3c22189250232237a036c8db11ae1f12005c04d166e002c596809b00162cdc5968b350886013403681ad106a02d434380d30d060bfc059810510362cb43d18aeb03860752082cb2d143a21e4327866108861e8c3388719178a0c9c1028a870fd60f8c2d587f30e2612b205acb37148602ca04dc2550bde1a0c521406d890a2cdc5968a1d10f2) (ReplayFast.packedGroup 6 0x14621b3c7a711750d9611889c304750d7657587a705cd0d2619982e2809b01345984347890e1e62132c32704ca1d6a183cb311ace0c1a17ac71f05e90d06620887f05410ce64588ad10a610c1e43f8a5c85cf0b9c55b430383b2321a070cb7f1236038449e86be8547007415142ff86022a4a17dcad118910bd6529879885e306f45b242ef96620c2c26b812b01c90b9e6028abc85c70f341c642db966a2b4431742d792c2309c26042d190fe2cba161ca37101e1b0c5d442af978206a212cc259180d035e06b820a850b24f414242ab9b3e35446d9860b165e30dc2cd42a380320a8a0e6cb37143a25840e641d184f60a0c13a405d95d6130402e81d084ff115c13f4185804613f40c242a78882102a150cd9f1aa20fa46d38b2f01e210341d4893d1b3e2b741d4828590d2036a140cb0308b6322213fc439086d09e661a8aa7121d09a656883d484cf0b447604265821a2472131c71d1315096e6cf8a6d122e190443486ba84ab39ec157424f9ebe1bfa126c4c10c9a197202ec16502ae2cdc57584c10c8e212c5fb805c84930e141cc424795d6253c55e4245942e2a8a11ac90b14762652111c367064107760ee83e8843f273c590421b800e1ce210ccb37137213ba0e1c6c1038507fe75c8b35146e1c047718ee500d61b042018b230b3d07d63ed87dd0ce507ae18483010ce107a61fe8b4483cb0d6c5444061821a01820eec8c717e1013610788c7009906ae7a981aa800f001c59c41d59cf6186c37141d189520c820e6c8b91121071e73386e683873bb420f41bb8e0a3dda0dcca090df506ae5048f6a83533b74779419f9db61bba0cdc6090da9065630486d283273ea4381418b9f521b1a0bfc0970ccd05f61dd8b3682e308d43c9416b953e2cea0afc01316bd057663c8b3a82930dbc59a413f8f362cba09ac279165d04c65b18b3a825f051c23741238292131208cc59d1665045e1e68380822706a459941058a062cea080c24502f903c605083ae81cf147c19c40b58e0e2cda059c8e103c102861f48606813702d4268408187a20202045c0db1019020e1d6890a800f001c59d404d83722e92018c5150dd9002e224844507c9001e026800700162cdc570848b1891002e242804c800f2cd4221804d0916001c5968b370a6e1214244845d0f461cec569880700160e3c462842f038a0e4435a8a4716822cbc02184a30e960c0c33d80b3114e026c3b2400b809a2cdc59a87a30e76117424480830202020c0d6804d166a117424484870016063429b84430916001c5968b3711b60e5c38f871908fa0c9404580e7006201642f7831b153a13d417385d907ea02741fd4031801601340418485166e236c38c84890e3e122c59a87a30886001c596803101421d0c54a8a4281432cdc192871915a62a5c05088b7165a287412b8a4317ba03c42d540a195a6201c5968a430d063202018c04d166e020c46d84890e3e001c5968a1d166a110c018892d01421d2424d864513a216aa050cb370f46013424288db000e2cb4245803115a602844034101918a1d82073c00b009a121c04183970492377459b87a3090a1cec080861b1cce06b443f8e7b1df23e047a48fa90a6e3d7c75c800719ba31bc3048b2d14fa354c1b4888b01ce01642f685951ace08745fc848f16fe0a845a68ecd06c9039e59b8b350f460134242808311b61c6400584890e3e001c5968a1d09162b4c4038443020a2cdc3d1804d090a236c38c84890e3e0c940038b2d143a122c5698807125a23b407380a0820b00c445b8a4317ba2a5441e85ab0d6e03c43a185a081e32cb438687df0cc1039e59687430e922a545be882b03d102865808afb094224cc59b8719165a2874569848b152e02845ee8a95104220f43e886b7111e095c25640a194862cda041cb37000e2cb450e804d090a122c59a87a315a6201c57d8b010e76117424484870016063429b8b2f10b21d2c1818a7d152e13d44538083165e29f43a58859166a110c1cb871f08fa0c944cf893f00860992041c6e1118a0f4c0e2804b13a6146457180b30106238c33d809b127d020e04188a7165e29f43a58859126623ac25088e90fa224fc27886210fdd026e41e882b15ed020e5968a1d0062217c45e89a705e2132c19a836704110136026871b01062cdc0038b2d009a06b429b83131162236c56080a107d617bc04d848081432cb459b83eb116206b429b83131582290c3418a9501371c7454e40838016013438d8397035a2cd4041804d166e1c6c46d8719000e2cb43a18a9501ce02ca041c083031611f2041c00b009a2cdc041871b000e2cb463c8a1d11b606b429b8ad306261e8c059809b117a2a2414e80a1100e2a5c4e98b0115f629945378a6b134a1bac19a409b966e2cb450e8395072e236c5698b350f46002c0c68443035a0bcc04d8b370e322cb450e8b350016063429b8443035a28bc54a818b0ebe0b9404a85d90eee14ec4d1809d0b5600cc089831d0612060204dc8070b6a2c0457d84f503161d7c04a83f70eee14ec2578335097a026c42840e7966e001c52140a18e322cb45178a951485026e38a85aa8107002c59a8587183101360038b2d009a2cdc1f58b2f10b21d2c093871d022d0186358819f1815013659a853708862cbc0038b2d00162cdc04a8083166e2cb459a804d0f46236c1c78397072a1c64030847d064e))) (q (q (ReplayFast.packedGroup 6 0xb9416c8b2f00f20aec43c8b2b00c22cec1c7854500aa004400b8487118a209c129405585761edc43c8b2b00c22cec1c7815f16722cdc327844316920b9417680550306151400d832b09de2c9440484c308ba294c5a082d50a2e291c35a8043076220f433d8945021a089c0c281a3182e069203cc0b10b4e1a040e6876480c313bc3db805505762cac0038095098a01e459d838f02be057443c8b370c9e2cdc5958b3b071e057c05d8b2f0886001c04a81830a8a3004156819116760e3c0af80bb000e02542a2848b090e1174232880905aa145c2ef8b410d6a3174136884b095220f4410806083232f441c98b25037a23141ad82e3079a034c26784f5119613b41cf8c5d0bbe2aac4d6415d96760e3c5958007012a0a64143827304ea177c054815d09161174232415d8a8a079459240bb96760e44043ca5302b901e65958007012a015426282bb0f6e13bc25b896500f2222459c848b056e28bc59d880b152a1b5c53d8b3716ce064452140799656001c04a80a5010e01e415d84430f6e015426284b712ca13bc24585e507de02ec3bb82d4810f01545958007012a02941438087073e1edc43c8545098a12dc15d8183099e0d6c59b8c01055a06940b0877705a913162a78557014912de27782e716710aee5958007012a060c2a288790f6e13bc581868701620aec4ae8b3685771c8445e82bb073e2ce42b582e685772eec267848b156d02c617682d90d4d021e04c84c480ab13bc02a88bd166e021c4ae8720810f01541ad8b2b16760e3c043815f1649021e59584ef117a0d6c59b864f010e122c22e848505aa24ea043cb2b16062cec1c7815f164a117428b82d509a901565958007012a060c2a287b709de1324265848b09c2139c15d8b031676110c22e8485071e12dc2438c45118a2b7c232815f101201542ef8087073e02c43a742bb815e02a424580950f6e13bc444839f04e20bb417282d90576169c59787710ede2f92277caeb166d0b465758b3684f30a14168827889a3233459944c5815609b2251cb3513de128a25fcb03113d12de29b84891355129666e8b2d1b3e0fec1d48605085708bc21542859b3e30d4142827889472ce44588c3c894339ec216449f96762cac3fc845d0e35012e1cb81c50095127615083fb15e2211a247cb3316060e2a1eac3e90f622e0c6cf83d50b25066e0cd81950c5a367c063415180760542224c13900760b944c3890b089216da216ce670dc610b2240c08f026e1aa21eec0c508861aa21eac0071ac90df60f08b5706fa399a1e4c0a918bd0d9e59a8443029106ee1ea83dd03760f22116c09505d615d41394225845a0892003c0cd000e2cca090c11502420d9a23dc8d516710efe05986c517e50e8653883bf074111de0668b33000e2cc2239c4fb08ed0f261e4847285870b0c59b4477809221d41e48f7508e731841f8447197320fb41df8b8e88df27bc4ae89f5037d07264ae81c8885b221430d82b3096220542164467967228b446044659576127c0e4c9650ff103360668b30810307240e580d1118a020438f446396761444297850a86cf03d45a242238e16088a1b2c70d09390d764de869a84bb3adc59a86c3035229242998a8d086d09163278aeb1059086e1ee8f5f10e908265fc83fa81bb082427b40cd9676070400380dd01a2147453c825d047a1c7c59d8b3515ae070429b879916822ce42458a531162187c02f8323153a2cbc3e589570c6a033206ecb3b0382001c06e8395072e233206ecb3901ba034459d853704361fe43be83d306ca2cda06ecb3704362ce41ae89e912ba03745968aeb0dca2ce410d800701a22cec27180dd165a2bac3278367072a0e5c3648309151e091439444578c0a115a1b3c95d06ce122c3cc435d92ba0d7222dccdd1aa22fe45ae845688b3165c357436589160d9a118c23106c9115e66e8b2d0c82195416640dd9676001c0e080dc83ff186c75c8b9303fd0d9e5758366866f0fb41578ed7149211d419b8a2705850896112831c87d739ec60883ea88a3186c5c744398c362e3a216ca49171e10e219bc4fb0dfe064c216833688733b5c51b8475086f13ec37f819307e210b60c5841f87ba3d2443a41bb9e9206ea206c3a918660fea205ca4908072d3c02443fb98e60fd66278a0511a10e66766839887c72054157862b07c50e661cc82af1dae2ad21f5c61b07710e9673d8b9907d50286306804d11160e9446380a087db184464243af875e2c541e242679cf6099a1f5c61b14e10f9e30d839887cb186c5c743e39d722e3a045c60d009a222c0ca80a10db62e9c4ad82b307763b8c772806b16ae273c0454231938208c20c2c01b003e06120afc00d02bd077630681dd16610f865988c6f19050f767bd8c4c80933de4626404580920112023c04700890f567aa8f64879739c44b441939f02064a1e4cf810c25067e615819e878b17d40cf43bb8a2a067a1dccc2b0dd10ebe2fa86ec814302845aa43a5969a2d521d0c46313110e762318ec287332e8c761438d85da0b643524381959a2caa02ec05d166d0dfe1bf825486730ce459c434187020d02122c24516590e2e1f68b32859b0b34598438780220e1a19fc543067d048e0a28122870301344d940f1809a359c30289b301e22cc20eac41503a90dc636881d481e32ef446380f086df17cc070436b91aa0ee21b4c961145a) (ReplayFast.packedGroup 6 0x228a04bc0430212025c35040f7818a117c45540e7836e033c451409f846e189200fc01f166d012e067804a80cf1cac17281ad0426019a03cc0c51835019e17281ad03e207b200fc1ad1656257458184ef0f6e007c59680c500ce27644f3868d0d1e2ce446f89b50e3a2cd44e484d9088616c4334876906a5019e59c8b0300ce2cac003895d1606007c59688df14020314172844301ce0f3c2b58c1b037e0f744ed813d0906059c13682a500f1019e1de8b34803f2c0c50b8687003e2ce446f80070f6e21e4600807102320a2c2778bb70c2a08141c5875912ba235c4f589f310de21c42a38378803f2ce400f8243047225745818aeb05cd007e59582e5035a019c46d8385084a105c2148b39003e001c500838100662a640a58a3e803f019c59c8429082e109400f800716562c0c29b818d12ba0b9450085cb00660c7415d809f1542154c4d1409f91aa235c50a86f708de1e9434787c105b9019e00f8b2b000e0b940d68b3916da14dc0c6871b15062d04245845d12ba235c50085cb00ce2cd456884a280cf0b9422187610b6200cc23e8227063a2a8415d8552803f001c5958b3905ca0064010801f00ce0a6c04f8b2b142a1a1c13983970e5e03dc02c833c813f2cb404f82950a9e237a14bcb3500ea26fc31986a885230a6c0478b2d10c626fc2b042738522001c59582e5120e058c581895d0032008400f80670bbe09ca148c00716560b94483816312ba063400c8021003e019c50a871f14a60a444fe88bd11210a46581895d0bbe2fec2c542738196027424a829684bf2cdc24683c10641088616c82e884072cb466f88af009907ee4a78b3682670ae4461895680bb2cc4595829100ba090c41d8a1a80bb01c402e820309160b44099805d129e2cda099cabb15a22ce202ec87f165e2c4c6bd8d7904422cac16c829115e22cd459d81c101a2292c16881fb04be04cc12f81fb16762cac5258b35088603440e0887f165e2b141398b2b166a034416c896f167607041ca839709a215ec02e427385a22cac45a8ad512ca1ad444880bd10960afc11d4133965a0c044358a9310662cdc11e823f0e3e1b3c0e488c510960144099823a84bf2cac06882911076138a0fdcb3b16560b44068887f165e07045898d7b1af2088414889e913ba27841718b2d158a07ea101cb3b04062cac16c80d104e62cd44b7825f0af6017212fcb2b01a20b645968301152608f411f871f0f31017643f8b2f11862cac1488a4b106620ec4128b131af635e41108b370c9e0d8c02e84b304bd09ce59580d105b20d9443f8b2f162635ec6bc822104e60c421b2cb2d06022a4c11e823f0e3e1e62139ca1d166d080e139800f04050c4659b864f091a2912139c1c11656080c00b88cc840707041398b2b1af2034438f82c904061df2139cb2b002609ca171cb2b097e0a461488b3085772b6407586688483090412184ef05cd0526075814885230a4459d42b7870223ea156c94f160d0a4643f8b2f162635ec6bc822115e20ab45958b370522122c15b823d047e1c7c3cc42b794960b440688b3705b2070453c8a930f6e0c241808b2d143a193c5db820711860172148c071000e0b4459a844301a2025416c81c105220f4c0e48397072a134443287b7111207ac1f742ad96560ab44a78b36855b21fc59782d1162635ec6bc8221055a0e5c1ca8bb5160e2cb2156c0d100e20a44245879882672cdc09984a885230b4455b80b109c50a1e0038d9f19ba0f843d884a511a221fc22d42798e8a2cc213ac8d1075210ac3054273801a00542e14093966a024c20483f2844f010c0208a3e83d70fcc019806f1291079666e83e10f6231bc0638589165a30d44878a670c4e041a0d2cd9f04f1041e66e8456812f025c0834191965a2cdc327879f146610720b6c7a1076a23d209dcc2905b501a60348b3a817b2cdc327852b14fe19d2038cb3b00d32cac066824105b203440348b35079e15ac2218be9012a0edc2f5836700e22a6a034cb31166e253c5958a4b02762cb459b8a1d0c9e01a40b6819102762cb459b8a1d1656193c39c88390f6a1ecc5218ab115d602f20c8caeb083906165b781791136272c3ad406996562cc439c816d02762cb459b864f030a04ec5958b310e722cb40348a1d0d2d06162f68a1d1486068c41f8b39032e200c411894482db2cac12082d901a20c245498b3082772cac09d8b3a82bb11b4443413b8ab22cc205fc13b17ce23242a040bb98e60a12058c4ef0a4502be30d8bf2815714d45b240a989de2afa04ccad112ae293203fc09916b501ee596864f0cc20d9202ac0551661018614884ce80af01fc03d826c80ab001c02a8b3a800f001c5954055965614fc0308b0300aa2cb402b87b7012a02ec2b580a9020214fc02b80bf0182034c32c85c101622ec459740a982da060c2428311030a0bb417582e10152155c055815c815312140c1856b0a7e22fc4fd80a9015e139c2708a1118a616bc227890b004e2e7a0c2c39f098a13320b6c1010ad62cbc17281670cbe06b45e7855b0df902ee03080ba8157026405585ae82bb26744a1816d03d502ee59c88df166d02c63db899700fb1ae403e816d071901e6011801f00360b940b381ad0cee09b2030cb3b00c2015459687b709de0e3c5958b8b086625941738b3880c301545968b3b05020314595405590f21edc595806105da)) (q (ReplayFast.packedGroup 6 0x2cbc53e82b9119e0c6c3ec85db0ff61d1c12c8920816b2cac03e81191661022e59c8b31000e367c00a807116662cd459b8cc90c1a031c192846d0c563adc03e8ef9165622bc7668ddd1cf636cc04586811ebe337c050804d05423d246a88c3f0c162e9c1b881e107d620545148a49169e1bfc08c8e670c3622145c78ed7146e11cc0b38b21088e0064070408b966a2b4459b8071166630a4277864d0cba0c942368b2b00fa03143db8b310cce25d44bd808b155a028459780f70169038607086c08233031407bc3890d0a125a05aca7d011a12ea050c4850e36069c38f408d94fa04aa045cb3700e22ccc59a8c29002a13bc326865d0f6e199c4bd897515a226ec192846d16623d2404588db072a0e143b5871f1012069c0c28769165e068447f876d023e095c0aa408b96622cdc0388b33166a051c29b8c2915a200543db84ef1586122c7af864d0cba26dc4dc8cc9028a11b43158eb700fa3be459588af1d9a37740038d9f1b662fec0988827165e35445c084e509be1b5c11d8b4307aa359c733828910c221ec66f841b092202840d2808b0b762d5c1bb826714521b0c40a86f9182a046203ecb31166e257459584bf01ee06fc59b895d142a13bc03e8673117a19740388b330f6e2cac5988007097e03dc19f80c50a6e12144fb808d064a28640bf8975166a15ac1e7809307e6101c0b783ff016a0e3417582e10fce2d140bc82250766267205ac13b0d3902360388b2b1662001c25f801501ee007c5978b3309de01f405a876509ca088459b8a15167227544fb895d0ce622f4254865d0f6e1db4439887b018a14dc242808d031e2eec4fe85570aaa04742a783c9012a0f744bb86cc823b27bc59a41199d9a2cdc08c8472811b2cbc430876505be13bc3f2855103fa0c1418d8b050ba629dc190813514d2010c4b8884d166901f659880071b3e00546d9801f1aa201c459987b7165e123c66f820f0f6226340638c3f165612fc07b876d1ace2fe41428e7b1bba10346088371132e031429b84851ebe2cdc50a895d115e3b3427784af0c8e19343ea8dc911ae27ac4fb808d166e193400f8b2f00e22cac07b8b310a6e12144ae8007097e2ccc4fb811d13aa27dc2ef807116661edc5958b31000e12fc07b801f165e1db4439887b132e123c0628537166e28544d0897305ee2cd41798095079e01644a383f310da01f40758482823b1ff445e88b90eca088408e85df012a0f3c4c283dd128e0fcc075813a823b27bc59a408d95862ce438e83230ee2174c11089171992120415580db074a2e641bf83c507ce3b5c0d48ab508ea1be47a48473023215ac04a808d07ba0e0408e8059025201f44b6842109060c641978b848277120c26284c880cb2cdc596868700c904ae2f084dc811b032c04640df801e00441cb86e0816f2cc4095830b01c900562c3848501be005405b8893165d037e60c8b34816f00540388b3300122cc200ac015166102760fc843480cf2ce459a8c29057229f409d894d119e0f7a02fcb3914fa017a00ac015166e28545958739160603dc4ae8a4b003e2cbc2428587053a22f43db81f50ed90056595846b166a019c58580151702066200ac067002a005c5958b0b17ea1ad40088b39090a08e42c385d10aca02dc1ca832d117a158c2358b3518b20d5c29b816b14fa2b1c2428587165611ac59a8c290e6a1d7459c8b37047214dc0bb80f90a4a14a420780df155219cc257809d09ee0a643278295165905ae29b8485158e2cba06fcb2b0e722cd408f8b39116230a459b83390f0a2994535809d097a19cc4db8ae7160a0e6a04ecb3503a626c4327829080cf11ac59a8b2b166e06dc0338385036a05aa033c06708d62cd46148b37047214dc2c384850026061c3ad81bd165e043459c831300be2b444588aa901be06143ec8177117a29bc459848d0fd9019e3bb806716561ddc2358b350e720274192808907b6171c5968b3905720daa04ec80902f1019e59781ad167222c456881791656001c59782e508d62cd411c818d0a6e161c242808907b6171c2de809d01be172c59684af117a29840718aa900ce0c720dbc46b166a2cdc41a847b11b206b44048b2f064a30ba0dacb2b001a004c0658496816f161c2428c190a6e161c24280b681bf161c242829c816f0a7406f80b706c20d7a0cccc290b0e1214596829d117a3082097cc1d025d0196596875900c904f651c8a3d146103de07b824301a61edc4938b3081ef13bc4f480d3003e2cbc09e8385088a06d459a81b707162cb40dd83cf04fe03dc22983671662121423183890e6a06641d180bf121506ee4f189e905ce2ce20dbc9e313d201c41738b38836b2cc409e838513c627a40da8b390ad20b9a0dac1c116661a3c34689e903662ce209ec9e913c604f41738b3883672b4413141678dfe06ea09ecb37003e2cbc09e8b35079e0d9c221856b012a0fcc07589e713b213d4424892d00e22ccc3438b2d1266278c4ef80d302ce110c021890b09060cac19084410c8e19d20b3c8f714fa2ce209ecb37003e01c45998b2f08f627d415c4119966a3adc31581c2803f007c4ae8b36803f007c5998b2b036a29e411e823f0e3e01c425a84ef01a20b1c44a83091226041444d8b3905ce275c4f2827909a20c8c3b08b350b720b6c4a688b115a207dc604825103661c7200fc01f166100de0db803713fe) (ReplayFast.packedGroup 6 0x4c659b8ecd022900c61dd8b15006104ae52d845481070eac041403d9d6e00f2094c8bd0539049e20980f48243001c598411f80be2204024411d9dae0b0a08cca71013904561dc819f0c5631da088c1b901b1043675c8ecd0775042e0038b3081cf354459783e90b26039a084c03314bd03b6085853d01d9041e3278a1d17d5040659b89bb15ca197207bc2e5043a2eaa070ca2901c103d637c80f481c31be407040f58806017a073c7b1081902be53880af110a3ae40048e7a81c3102c02f40d98092017a06bc16d1655035659580c5089103364a78a1d0489020616c80810495017e02f8001032503260b2815b02d21ad43c440c184be2cd201bc0c1006d02fe11a8b2a8177041c59540b5855a2cda058cb61057502ae0558b3a814f054459540a586822cc2050c39701cd02761f18b36812f11c41334093965a28745dc8334810b367c05d407d8fa62b12030c06109a5018e59c806307b2024c59987b7079a2cd406a80d901a6108c4b28b2b1676031404b807d0109025e59b8b2d0c9e2ccc43c87b716760bec51784ef165e2cc439a8b770a6e025c59685ef1485025e44d84cf0132290c50e846d0cba0bf42f683b111661d1c4bf409381a22caa031c42300c62cac3bb8b3b1662202429b8b6481171d1c5378a5880bf017c1f840859cce034459980c5165a21e466e8ddd019e034c21189651662359c036806f000e0f8420c8d9f0b122e9c0458b0115f602145978d5117f2001c6cf8b3b09de109c21189651ebe14dc2a681bd08fa2cd475b8b371d9a0024315864f1cf6197430d842d137608c41fd408b966602c43b68bfb165d0216211871a80fb1174211852111422cc2038cb33102229e2037cd671662001c633406d9ace2cc40038d9f06e9019e0668b2a80cb11dc595405f8002062a029c7c3161900f65c78015802a2cda00fcb2d0c8602743f4400180022cea00acecd0c562e1a000c015003e00f4032801f165a00f4000806700a62cd40da832518522cdc0e68a1d01c100060298b3500ce2cbc01e8b31003e2cb4461805f1012000442a8c29002a21e427782b9032101a65968ac9166d017e01e8053166a2cc40338b2f0a6e1214038801f165a01a459c8a7d0a9a05e43b583270eb60434461805f08ce09945568a95040101a659c801509de2cc400f8b2d007a21e43db83db1656032c62584af04a2014c59a8067165e06d441a801318522b443b488b110ce12643dd87fa80cf2cc429b84851656014c59a8c29003e2cb400a803d10f21edc27781ad034e2ce456886510142077c0658c4b095e09443f18089035a2ce429b84850a1a052c59a88b1034e0b9441a88670f7e1eec15b849b0e5a0c0c2fc405396560254029856b002a00f43db801f165a13bc0338069007a005400f806480d32f3422183cf071e2cdc06983f30c321d6450e8a430d2e247c22c40658f6e13bc59b895d00c9019e033801f165a005401e88790f6e13bc0388b370c9e287452187bd0bde2abc16b84de80cf0254029856b003e2cb401e80d30d0e092456d83950ed6121422183cf06ce157c1f9806d0862161407a80c908d20d3c1a24053803e2cb400a803d10f21edc2778c29166e0194327875916560f3c583865d143a1f1c401897712fa1ef406983d70db22b6a01ec0691665007e595803d1662227c0338b3500122cbc00f803d1662227c0338b3500122cbc02987cf071e0d3424a406d82920fca033cb8b007b01c45998b37165601f406280670492110c1e785c508f6022c01e8c2900de00f4614808b166e01f40388b2b018a019c124847b15b61dac22183cf0b8a01b404a856b1666021459881bd00262cbc08f801508da30a459b847b08860f3c2e287b709de13d459c80e10fb22b44326878902fa197443d8873136e29a40c2408587f226fc522864d01c101be543832501c100f60458b3700fa01c459580c500ce11ec598800715b61dac1ca83cf01be110c04a856b166613bc1f9803d0126021403785e3064e0bb40868b39024e093418d403d80fa019c1e78b2b08862cc400380950ad60fbc0628adb0ed600f408081eb166201f403383cf1656110c04a856b07de0fcc075803d018a2b6c3b58493144204540de80a317a60bac1708121014e08940c4899c807b01f403383cf1656110c5988007012a15ac1f783f301d613d40458b2f166e03141248adb0ed6171403684ef150e035c2578537012e000c0388b2b166e01f403380c515b60f3c0518443049211ec0458b2f150e0c943b580d717a6044401e82ed16661d9404a856b07de0fcc07583950ac62eb40218b39068a29f41a584f306b20a9a04bc31d16720cac0c183c90fb211045dd88bd0d3d00f61e784431662001c04a856b07de0fcc075876b072a031413780a5021200f2045c07d1662001c59580c500ce2b6c3b58395079e037c22180950ad60b943bd8c1b014a021418e89cd1662001c5958067012a01f40628adb0ed62ce41e7844305ca306c2b580a5072a037c3bd8085063a0aec12480a31852121404b4067966a01c459580b5090a2cdc03e847b011611b461480c516662cc459c8ad11162019c59c8b310aba15541ed8b19014205e441a8185165e06243ec8a0680cf0ca404b8b2f01c211840334097867e031438d840105ca147c05088db0ed6226c2898089017e318c04b8c2281c32ce44588ad109de)))) (q (q (ReplayFast.packedGroup 6 0x39c07940d7822a30fc3d88ba701ae2cfc11788810752047206bce7b0c361b8c7668b371666066477c865b01ae3ae41598a29021104764428118822b337c6b383e081af2cac53e8b3711aa0314277846d097222c4246849b06421974064864d0f1a035a084c61b1666066477c8ddd0386042443483a8821f2cac59981991df239ec30d86e31cce2cfc08a8a291662055c0ac80c505ca0c7c29e81091d7206ac0a688db17f5042630d8b3303323be46ee84b1038620541d48a49127a01d2083cb330332000459680bb166103ce5958d671666066477c8b2d018a3b341408e7b1cce2cfc0b68a491ebe2cdc30d8cdf18de066c6ee84190dc6045423a816f110a0194248811c81cf337c10780651b3e37742068d6717f102ee5958537070a0e24178843e810f2cac59b85910d3e25942e2407996560f846ee83a9081a2e245fc8d5105ca01e2030cb2b0022005c1ca88c4806717bc0b3400196562ccc0cc80611676021c598800100662cec1c2800080672e041c3838902be0e0c23e400196562ccc59d8537010e000403080c5050213bc7af860d00ca367c0638095166e2edc0c787b70eb23b3401984431bba36cc6b381dd187e2e9c05680e7035a075c4ce40ad9cf618340cd8ddd1cce106430d86e31d7212c41dd8b3f1ace01946cf8b3303323be444281c302da14f4524831f14ce11d40b78d510b2607fa043cb2b16661edc2778b370eb23b340198eb9000201846648b3b03323be46ee8db31662359c036800703ba0a1c6cf81e50da21b740568b2b199237746d98b311ace0a1c03681dd000e367c3688b330f6e13bc59b875903ca1b7476680331d72018459d81991df20e3c02a815f0a7a077c0588e6716ae3d2440a8a29149205ac0768611010e052a056c1e1077603cc1c2861b1ebe02b405d81c281e72cac59b8a1d039a39ec6d98b330f6e13bc3ac80071b3e33240f28ddd050e14dc7668eb903323be40798b2b0332057c29b8b370c9e1edc2778759176e21e422e8a53039207143b084a900d2212c5a0883d10422a541a1832081e71c6c2a6814b038a06f45cc817d04ce23145248ed701a611d47a486970c7e05aa05dccf519e61c4c32d40b196560e3c1a48b250dea294a043c761010d02b65958f5f1cce01946cf8e7b1666066477c8ddd1b660a1c05d888508a20abc5248b3908ea05bc545859f0d7624f44348f4900eb2c8407a4033966e2cac4a7864f16661edc2778759176e01842218879039a02d432e85ed1306260404a82fd03221d941038a9502ce18dc06282ed020d00060308b330f6e13bc4228b37176e00040bd894f0352081c4c08a95056a15ca000cb2b1666211434186810066034c0308b3700aa1edc2778057012a110c59c8b2b166621e43db84ef036a1c744b282d700020fcc2d380b105da0422019cb330f6e211434080330b4e07343b2403389de2ccc3db8061108a1a0c3408057033a00cc0d98b3880af222438e8b3880672cac0308b33108a206c056809508860fcc5958b33108a034c030810b012a066422182ed0d5201d40198c431cf636cc664860d0336377473384190c361b8c0878d9f1df210c41f7811b01d63374158831d03ea0e7c02b8ba71e923dc45288b3f01e609d4442815c815b2ccc3db84ef09b22cdc0e680ad176d06760ce8b2b1666018404a88450d021a0c06984430f6e13bc6218b39036606d438e896511120e9c1f7419d9666211434187b70b4e1dbc59c81a5166d05767af8118821f2ccc3db8147166d01860308b3082031a0c340809880c32cac5998b3b166a2ce40fb884516022bec00387b709de21e40cc8b3708da09ac5db81470eb2193c0d5894f143a052445e88b70a6e063c10383790cba040424580690bda01844fe8757136e031418b810f062a16a40ce828f044606bc4098a7714ca0aa4356890d02ba0e144cd843b0e6a117c2e641f78d061a040d38b3683eb31bc06385891ace0f8208ccecd02620464070411f9e922ce4766809d149205ac5a780ed0dfe047a0f6c3a1074907ae0da8b3883332ce40cc8b3683a70f2c1d281d3077d077e15983eb03a7002475c416182c21d6a0bec3e507960efc15740979d72025c5cc82af15160e640be40a994e205fa000c0010151026600080988387000425041bf800209720ddc001086d06e60008336836f00041b441b580020b9a0d5c00105f506a60008246834f000413441a580022d9a0d0c0011891050e0008142833f000461841998002237a0c9c00111b90646000851882f700042f2417580022aea0b9c17b02e501160b981750089062e7af80f4823b2de408e418992b624ac098403d807a2cd204ececd013906167a480f482ff0ebc086417d88ea05ba0bcc44d165505de2cf8a8a81b3093c06c409d8c36027208ec39d023905be27d86ff083e017a0b6ce7b1cce186c442811882d706ac127821b00bd05a615780e082ab399c30883ed073a3ae4004859e829f359c1f08b2f1aa6055205fcf711ee6246c50684eb09da0b840a780be826b04d459b40e781ce001c59840e79b3e039a0b3cb2d152a290a095c87702560f1a0b2c0a5110a10e20a5cdb31b3e116c0a541559662359c43f820882a3359c0ee414d916224cc3c08a03056d052e66e8b2d0d7610ac155414989de1edc3ac80cc81e736cc079414790f2300209dc137029a10d209ac62b1791) (q (ReplayFast.packedGroup 6 0x7ec59a402196762cac0008021088603444b2802307ae22d421880df00c2236c35a8b3712c625845988b2b166e000443280950886034416c84ef03822ed40f78b2d0f6e21e43ac864f028e0d8c5bb80ff0a6e26640248b2b0002019c16c85ed0bde321c402831b00fe09dc19381cf0089012603d85f902b612b2011c95d166d0086010895d166d008659580d105a9007e5958c0305a900565998b3b071e2cbc3db84ef15a22fec4a081748007122c29b86508003359c5958cc900ca367c59d80011aa6164c00a802301a60314001802100922cdc5958db30002354c5978cdd16662cb443c87b709de007c1838ddd131a0fa44458c3f174e39ec608819b082a1b7417281991df2290c3ac85ed122a2cc45c4814910fe07c435d862717320e9412a80a91ebe025a024c02100022cec597838f166206b4082402196562ccc0cc8023018a3374596806301a637740008d53131a33241f4888b187e2e9c6d9819b082a164c03280150dba2cec6cf8b2f1df21edc27785211e92399c495804901d207646798d79059a008430881ed02fe28a403c805f166e3b3404e8b351d721d64524805501da05aa024cb2b1bba00046a9898d07d2222c61f8ba70b26019400a8b2f16761484733892b1e922ce40018b330332008c062806316e2034c6d9819b082a1b741728d9f1df2029c0248b3716562ccc59688790f6e13bc00f8001165e193c2e28759032e04ec19082cf1661012607e8095166a3adc02f83bf006228a47af8048814f2cac0008b2f1722032c17281f302c61ddc38f8745166101e67338b2d10f2066477c87b709de167c00f839d055e29240b58b371516290c3ac8eb90bda0332001cb2b1666066401180c5165a21e40318b710196034c0008b3b165e0b9401d80791656000c59980c5165a21e406987b709de007c0a48b3680f32cd404a80a701fa016c03c8b9103e6058c5fa86b50cd6193c59b407996562cb443c8b2f03321a4c0d88bf50d6a19ac3278b3680bf2cac596887903321edc277838f1282186435a806880472cac5998ddd0002354c4c683e9111630fc5d38db3033610542c98065002a1b7459d8b2f03323be4277805f000600ec2d88b351d6e3d7c59c8f4900f2008c1c2837d038e00c415781bf145229242cf8b4f04b6036202fcb331bba00046a9898d07d2222c61f8ba71b66066c20a859300ca005436e8b3b1b3e2cbc0cc8ef916723d2402f8b351d721d844828e6716ae04345148b2b166606647af8049071e2efc0d880aa8093399c59981991df2377473d81c7055e29240dd8b4f00922a2a02fcf5f165600046a9859300ca00546ee898d07d2222c61f8ba709de2ccc3db8b2f16762ce40118e7b182206644588f491b66066c20a86dd05ca367c77c807911b60e14733861b110a02a45388a2900be3adc2218095070204645688f7316fe24cc0a688fd147225ac0ba405f9cce39ec59981991df237740e382af149206ec5a78be10093093c02f836f009101e65998b3900f200045978bfb166101e60d58b3680472b441c78b530322122c29a8ac680432cac35d842b184900566cf80011aa60fa45978ddd166221fc1fd40018002337c6d98b31000e367c00a87b11ace0f8200acb31000e367c00a80011bba0ea449e886901b60fd46b38178802b008459a8b3915a22ccc3db84ef002a008c1b9817517f62cc2011cb2b16762ccc0cc8b3900422cd44588ad11e923adc6d9800119be31bc0cd8b2d1df2377446d8385071e399c73d80651992186c20c88850fb2367c10184b90dc62e3c06a80c70f6230fc5c48b7f186a3d7c1be8022802b2cac6ee800119be31bc6a8820f111600840908d9f0da230fc5d386dd166a2ce45688b330f6e13bc7a48b3b1d6e066459680c51df20dcc0ba8f5f002a11141bd899b03c211b409a80c9006229245148b4f049e017c0248f73164204dc0478103166204f43f38b8c802b2cac0108b35166606640008b2d1ebe377466f8c6f1aa2083c44581211b3e1b4461f8ba70dba3d2459d8eb7115e3be47338b5719922d0c5988031001228a473d8165055e292400a81ba804700c40b4402196762cac599819900022cb459b8ecd00f2042c6cf80ad1bba337c63780c7187e2e9c59c87b709de06d44b28a7b06e2035c733894f1d7212c430d8021021a39ec59f8db30f623be47af8023027204dc5ac891b0752221408c8f4880472cac6648095166606642218b2d018a22bc66f8ef91bba25641508d67055606e2010c7b709de06d44a7810d03323be400e802300421f3448d881514923d7c23a86f900be01245a78f4881af2cac0008079165a2ccc0cc87b709de2ce40da8965070a10f2056ccdf1ace0f8203ccb3916562ccc06b876f028a05040008cdf18de2cb40cc80c5050201946cf80c7012a3b3459b84431bba36cc09181a71662359c7af8eb901760f8461f87b10da229f45d38079015a039c6a88f49021d02b65998199166202ec7668b37015901e630d8ddd18de01946cf80c707c21b447668b371666066477c865b00f2070a06bcb2b0002337c6378b2d16660664062828100ca367c0638e7b1b66066c77c8ddd1ebe2ce47a481071cce186c20c86e301ae2cac0008b2d1666031414081071b66337c637819b1bba399c20c8b3914fa2cdc7a48f5f00ca367c06380951d9a2c4c6b383e1187e1ec45d3810f1aa2) (ReplayFast.packedGroup 6 0x2e9c60881c7031205b476b8a29149205ac51b87cd0b920a0c0c04011802a001c0068b9904ce05f4524817702d5003e0318b311ebe007c59580150002001c0068ecd01a237740628cdd18de031c00780110b122e9c6088f4916722cec29b8b3708ba0dc436887e7019e032c75c82cb0a9a399c1ca871f0c3622142ec816103862f5c08c4063803e00dc0008b2b16622cec0628b2d166e287422e8cdd001e1f9c0688ddd01a6053c2778a430c9e1dbc3b883c309820a340948672801f00dc59580c5165a21e459c80651656000401b80cf1676018c59880cb001e2cd412985d9098e20243bb80d1018a2fbc0698b2d08ba2db429b8651165e1c8c59b803700ca000459580c5165a2cec5b68b2f11862cc429b832701a62cd450e8a4316ea1a5c1b584c100b22f1c5098595061a09ec2a580fb045a18e417c81530c760cc427c8724801f001c00f80051656019401b8015001a03446ee80c519ba31bc0638b3b00c6359c1f08589174e0dc45988bef16022bec0698b2d166a0e541e686191e921ad459b8f5f093e11746a8899117f233240078c1114862dd434b85ef0a02019c59584ef166a0f342218333022e0fdc45e8c210e7a1162033ce670c360472031cb2b175e1edc01b405f806e13bc3db81b480ab008c0008b2b003e31bc063820f0b122e9c61a8ddd00ba292c2938c7280a329240868126809f001c00a800d18223b3459b8e670212186c4428ee31dca01ac10f811880972cac00082e5012a135c00b4003965600040d68b6d0005011e5d3802189620082001cbfb00061c7c04f841103ce1cb201bcb2b00022ccc1198b31058a2cea011c29f0001007e0328d9e802b39ec003c0071661004e56884ef0f6e290c0d08a2f02010026524803d02d5001e0008b2b000e004c59c8b3b14962ccc59b858f0325001e00280011656005459d8a4b16662cbc0048b350026001c04a853f071e007c0af8061164a02c4404848b09121414072802301f613bc02a828304f6064411685df0a4a05cc138402380022cec29f88090cc60c62009cb2b0002034c06780cb00262ce400a8b3b14962ccc0118b2f00122cd422180370a7e0e3c59b845d01622c942858827079a0d6c5b9835510f2193c02a869704a619ac18e856f0122011c4b3840f01f20372009cb2b0002004c5958001000a014400a8b3b14962ccc597800900c22cd2009c051002a2cec5258b33165e002459a804b009e0254221853f0e9a16540de847d002501460288b2b16761174065838f164901465958001001a00545978d511676292c599802319ba083c6ee8af3000e367c6b38bf907f6002459a801b003a211c30d8f49131a031c2c48ba70da23ae459b83491cce06245ab8cc91452166c3088f5f023d0056595800100a22cd40898b3b1496002400a8b3880a32cec5958005071e0e440af853f14a62b1a009cb3b16620e3c028801309122c92028c00516562cec1c78443067501265958049011e246a024c00116562cd4568894f05ca03140248b2b166a2b444a782e5018a26fc14b86230a0e246a024ca2b12362c8401d835c808b1f0c30e4023800a2cac0008b3b004629ec1e683d1016d008e59d8023166900de59d8b2d006e008c59a4037967600140008b2b165a29ec1e682ee806302cc010402393260002010c00d006204d40704017800a2cac062806108861c7c18c80370a2d00466b383e0801f2cac6cf849c801b3be4002cb3b165600040cc8b3314962cc2000cb3b165600040028b2d01a201f42778b370c9e003c006801100be0944600839700422cc4595815b0002003c006801100be2cdc0028b2d01a201f4277864f04a20e5c00b8b3508862a142f6807a804300842218b2b166e0014596800101a201f4006801100be13bc3278251016a2cd2010c005165a2cdc327802109de02f45428350802f0034008805f072e00040e58b39004213bc568856702e9003e000800f16622cac00b80d10a3a0bd2007cb2b166e00040028b2d01a201f401084ef0f6e2edc50e81cd00d2210c3418a95040e050a002cb2b00022cec0028b31001e2ed2002cb391656004459d8023001a017c1cb80050002030c01082d909de06d40228b35012a110c56a8037165e29f423c8b3103960c0453985370306014441288410bba085a022c02100222cec006805f09de0e5c0008ad102ea122c3cc8b308047066459d8023166100160028b3a80472cac00080c303820c041644005965600140008b31176a003e1ca83470001001659580450092120c5988b2b00a20004180800503960044007800d00be028453986b300862cdc23680631066209442080231671018e01084ef03d5012659b8b31008a2cac028800106020034061802109de012429b88b9149e0e5c3be4049804213bc024405f9656090c3db8070809330840964045965601142418b350bd60002022c04500020084024824116710126595800101862cdc024830116610126595800100420b643368193167101165958b3b0002030c16c804505fe2cc2022cb2b166e00140008b35012a2cec061802105b213bc121823d047e01140cc82c1104a210441982bd00c2110c38f88650d9e175c425803712de008c59c404596562cec44f8b3080472cbc19184ef11aa29f4114867b16620c843a08051027e0c6c10a818f094d005e5958013002e08f403840218042))) (q (q (ReplayFast.packedGroup 6 0x3dcc2fb891b088618042748a2b05c20bac0f4400b831a0002004c001031a0004004800b061626a2005cb2b004600540068037003e2ce400780011cce292c6ee860d018e05442c48ba7167e359c00e801b108e2bcc00c8cc90572186c0ca84190dc63d245968cdd118603c41d48885015e02a4514800b17de00442cc84ef1aa202640c38b6b0e3500460068037001e2ce409982b91e9200b2005c61b165a002400583090052250c015853700460054006801f165600047a48e671496377430680c702a216245d38b3f032a10643718cc9003a006c423885719ba03c41d48885015228a40088059006e2ce40078b2d00262cda008c0010046007c595803714963774664801d0036211c42b8cdd01e20ea430680c702a216245d38d6715e63d24108820d00e61f9c0d683091aa216640088eb7088602544858253007d002e59580371672003c00082b9149604cc46180450e3a04bc18d40099656000400a801f001a00dc0078b391cce292c6ee860d018e05442c48ba7167e359c00e801b108e2bcc00c8cc90572186c0ca84190dc63d2410e803500b635442c983fb110a02bc0548a29001200dc595800f1672230c46c8b2d00162eb2004c957005e003c595800d175a04d42218008805f2cb466e8599005b05541578a49166e0dac7af805300e9009e59c8ad1001d00960038015001e2e9c0ea8030802f007c00780070b120dc4023400f9656000459d800f1bba292c598400f802e003c43f8b30801f00dc00b8b2f004a2bec5808005165600040078b3b166a018459884ef012a110c59b80271af635e43cb879d11062c4c26d89c70461009e0138001165601946bd8d79166208ac03b8b3b166a193c3238b2d01b60a6c51583fd080a2c741878b450bb208b2013c65d010e259445b853701be1e1c0c689a31542294c1498726804b2cac002803711062c4c02e87b709de003c59a809508862ce402f896508620094002800116562cd42218b3b001e017c4b284311af635e4598822b00ee2bc4579809509ae028c22f818d0a6e2c7452989a309060c745158405168a0bac3544025965a21e442280450d06015c1f983ef01d62cdc3c388b708b1005e016801f002a001c75c8017166e009401383fb00da16241b88ba70166043459c8015001a3ae45cc817d149211d47a48007002a003475c8b9902fa2924133800d02d63b3476b8a371dc63b9403589cf16423d7c07a402d805e00b46a98b2b0002019459d8b31035a0b940078b35012a110c07f81e303b6074447c402f9aa2359c2c9402d80022cec59a8d6717f233745b6804a804f00040328b2b16762cd46b383e1017233746a88acb02c6012a012cf5f000a001c000801f00ca00dc00a800d166e2cd42ef80170f6e13bc0078b3b00c22cc4036806f004a0c944b1880902ea122c5c6818d0a6e1534733859f072e186c20c875f165e354405c858907f602140e98189012d00960138d67002e00b4003801f006e0054002800d167601b46b38b351e922ce42ef801709de003c75c8025006e00140008b2b1676003c59a80611662135c404883d104202542218537163a0c645298313159e05c41308478804b2cb466e868307c21c742c4837107f606445d3896501660f5c0868024805b00bc01681dc805f00dc003801f002a0034013806d1ace2c0457d8f4916722cdc00b8eb9165a337443c83e116ea16241b883fb0a022e9c5cc80b302fa0142016c007003e0054006806d16623d2475c858906e20fec5d380b3021a019c0124027800a000401b8065003e001c00a800d16562cdc76685df09de2cd459c81b71e9215d400b87b7001e110c59d8eb9033e222402f871d145e25941918431004e22bc18780a3010200b466f8c6f018e332402680a50b120dc45cc8267174e05f476b80b31492043423a816f002203d451b806b017d00b601b80010f6e049436b87e71635009e01b8033165900965148010802f2cdc59c802500022cec58e801f00ca005c6a8898d018e2cbc7af80b90b120fec6398085002a00040028b2b000e007c006898d018e2cd459d808101720dc475c80b3021a1b447a48a29009e019c5984025965a287400f80171aa23d7c66e820f07f600940138d51005a2cac00f8cdd01de33246798d670b31009e020803a804b005400f8b2b000e003400080371aa226340638cdd041e0dc475c8b3b00aa02cc0868b2d0c9e21e4597800f166a025422180ff0086018c01c802f004e00940e38a7d055e29242558475050609ec49189211e92068c5a78b7f0221019e0028b3b01762cd2016c03716562cec1cb8b2d0c9e2cbc0078b350886235459881c5005a01640b3876f0246024c45b81c91841018e01d80419662001459d8385001e2cd41b68061070611fa01dc015003e001c00680371aa226340638cdd041e0dc475c8b3b00aa02cc0868b2d10f22cbc0e388d511860abc5248475007600dc002806516562cbc6b38a7d165a193c43c8cdd1aa213bc0078b35012a110c193876f024628bc3a0847d188e10c4664859b17fa22dc169845915b100ee54a81a516ea2bec58085010309005e595800f166a025422182e500762cac0008b3b16da2cd4172809509ae005a01dccdd01fe007c00a8007001a0194595800118de031c0ca80411cce106430d803b16762cd47a480951d722cc46b381ad0a6e0f84766858907f6) (ReplayFast.packedGroup 4 0x22bc1078589000e001459680bb0005001e75b800716562cb406283851ee23dcc27684eb0906142c0414007804a0a846644003801e2cac000801f002a2ce4458861b149637747a48e670c1a031c0ca84190dc6000c5978d53030e00245968cdf061601547af818d0546012c59c8007001e2cdc75b8049004100260078009129e2cda004c00f1672000c59781ad116214dc328889b0012007c5958b39001e00040018b2f035a14dc328889b031a3d7c0c382e51aa618340638a4b1bba3d2438d8b370016236c1ca83970e3e28743bb85d9011205344598917013612bc00640099ee61a2c0008b2b00062cbc0d680f7001214dc0c681871aa6292c6ee8bfb003e019459580011ebe0b9430680c71e920e541cb871f0eee17640448b4b04ee172418e80e304fa00361f4820b1d6e005a005c00f0af604aa004c037004e13bc0c8400389de000c29b800b006e003c00080271672230c09981910e3a192417e88b1166e308432e8a1d116e260c4ba809b011a022c060400380022cac00a800f001a00dc013801f00ca0024664861b1cce292c6ee860d018e065420c86e31e922cb466f8203115e12e42c48ba7167e04c451484ef0322004400182a08023003c00a8037001a00045958b370c563b3418780c51e9222140578815149205ac0c5803d1ee2)) (q (ReplayFast.packedGroup 2 0x6ac59b40018002003c0138b39006e000c1c2844b000a2cbc0038133057214dc0c688b1166e002c46a8a1d06d62a54325809b0432022c34b8320800b000c0038537165600140628385088a142c21783ad0236242a003cb2b0002007c0328003070a112c6a8898d018e065429b8f5f149637747a48b2d19be) (ReplayFast.packedGroup 0 0x59d8b31167200dc00780010916))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804400000a000008040001000000004000090084000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804400000a000008040001000000004000090084000000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804400000a000008040001000000004000090084000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 86, 91, 100, 103, 122, 156, 174, 183, 205, 207, 230, 234, 243] 0x804400000a000008040001000000004000090084000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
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

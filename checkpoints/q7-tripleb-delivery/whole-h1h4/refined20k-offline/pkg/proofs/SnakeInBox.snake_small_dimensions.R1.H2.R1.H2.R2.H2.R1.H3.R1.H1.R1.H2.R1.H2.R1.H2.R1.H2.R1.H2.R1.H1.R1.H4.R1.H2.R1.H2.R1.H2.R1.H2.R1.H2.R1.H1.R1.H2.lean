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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11de09b8139065511d64a68951065111ce5188b3888e32cd44c982df132d11be233846d87a20f341934467870a0eba1dec3b7077a0caa231cfe51fe90e8e1d18e2a88a70e8c71444518746389a226c3a31c49112e1d18e2286ab0d546a0444786aa34fa212c3551a7910861aa8d3a883f0d5469c436786ce34ca20dc3671a61105e1b38d2e882b0d9c696441386ce34aa1b5c36b1a2910461b58d12881f0dac688440d86d6343a205c36b1a190fb60058d0487cf0ddc65643e386ee32aa1f0c37719510f5e1bb8ca687ab0da4645436f86de31ea1e5c36f18f10dc61b88c6c873b0dc4635436598ba0e741b28c4e87930e7462543c3965217ca1afcb2706bd0d16591834486872c8c1a14173964605ca02dcb2700b50116591804487830df428543b3929e2cda1d7c43f08590e9e3878711168d0e960968b2c8747387c0008e208707082c59843739906321404cc63501322cd21b6c651166d0dae68483371a150d9e6938d29031f063c59843639a2e2e0c68c435d9a8635141acc1c316610d5669a833b1a6d037e33f80df1665047667a8cf3198e2dea086ccdd021a337a005c00b19de337466f815900160dd41bb8cef023a32746568cbf00160ddc1b48cef023a33c466a8cd7198e32ec65583a3193505666588b791965047666f8cdd19262dac64a400b874a04741bb8caf06ea32841b98c9106de32040ac835906ba0d8c1b3835500163fcc7f88c108017002c60f435586aa30b21b3c36b186d0d8e1b38c4486bb0d8c62a435986b231920acc36d18e504761bb837506d20dbc1b88cc3198a32c46598cad193a327c6498c95191a31ec636811d06ca0d746268c4f189230f40ac8c3a823b317462b8c59023a0e0a1d2c37706ea0da466c8cdb198e0e8465f8cad193e0e8e6458c8316ca32121d0ccc719622dcc659439d873a30e41988c3a873b0d7461e43838dba2cb21bbcca3067232921bac36906e6323a1b4c37506ee0da41b2835d18be318462c8c4d189e312461e815718750dde1b88c6e86eb0dbc63e437386e60dc41b68c7086e70dbc63f437198ce000c634436f98ea0cd463b436d86b20da4631435986c60d64629436386ce0d8c621436786d60d9c61a436b86d60db47f88fef181d0db60058c1c86d70d54615436986b20d94628435986c60d64620436386ce0d8c619436786ce0da47f78fed18190da60058c1a86cf0d54614436586b20d7461f435986c60d64618436386c60d947f68feb18150d960058c1886c70d54613435d86b230bc1ae83631fd23f9c6034363801630521aec35518450d661ac835d1fd63fa4604435d8016305a1accc2506ab2c9c610400b9646304a004c0091786002a1a9c0091782002a1a5c009177e002a19fc009177a002a19ec0091766002a003c0091742002a002c00516ae001a19dc00516aa001a19cc00516a6001a001c00516a2001a000c001169e000a19bc001169a000a19ac0011696000a198c0011692000a197cb29164a2d0a195cb2716462d02194cb2516522cfa193cb23164e2cf2192c00b163a0022191cb0b00150c86584800a863b2bcc005431b95e2002a18cca9500150c5e548800a860f2a3c00542f99452002a179ca2700150bc6468800685df233c00342ed919a001a171c8cb000d0b7e464800685ab231c00342b9918a001a157c8c3000d0aae4608006851f22fc003428b913e000a140c89d000509fe44d800284fb22640014279912e000a135c88d0015099e3b6800684cb1dac00342638ed2001a130c767000d09763b2800684b71d8c00342598ec2001a12bc75f000d09363ae800684131d6c00342078e6a000a102c73300050806398800283ff1cbc00141fb8e56000a0fcc729000507de333800683eb199400341e58cc6001a0efc661000d068e32f800683431974003419f8cb6001a0cec657000d066e32a80068333184c00141978c1e001a0cac60d000d064e305800683231824003417f8c0e001a0b8c605000d05b6301800682d7180400341698bfe001a0b2c5fd000d05762e5800282b7172400141598b8a000a0abc5c30005055600385c10009054e00385bf0009054600385bd0009053e00385bb0009053600385b90009052e00385b70009050e00185b5000104fe00185b30001048e00185b10001046600185af0001044e00185ad0001043e00185ab0001041e2d28008820b167c00441038b3a0022080c591001103fe2a5800881fb152400440f988de002207bc375000903d61b7800481e70db400240f186d60012077c369000903a61b3800481a70d9400240bb8656000205cc329000102de1938000816b0c9400040b386460002058c321000102be18b8008815b068c00240ab83420012054c19f0009029e0ce8004812f066c00240918332001203fc197000901f60ca800480f7064c00240798322001203bc15d000101d60ab800080e302ec002406f816a0012036c0ad000901ae054800480d301fc000406780fa0002032c0770001018e034800480c3019c002405f80c60012023c05f000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2564313861c8b8b19ac336832889c73dc42718f728b87264459a45c1956e2ff455f45bf80e201bc13843c1967614d41e045bd95aa2ce22ddc785165d0d661ac87731665067659686f5033a16e6380832e8b6f08d411b83268b6b037421745b395a22ce22d8c5110a3a2d122d7cb2f035a2cbc0b3821903e116b614c816704ed16ae084885f00822cba2d4c237010116960628b2c80b3016459840cd8192033419345798926124419345538a26147c5a244d78ad22cb226acb35116227bc4aa8ad1096d130659a899717ea26620cecb2d0dea067437844b793262cd225aca5516710bc659b89b305e226a2258c29b065512a61388b6104e904ce099832f000a11da1bfc7210e462d1a182c7990f2a2d1a16fc7970f3a2d1a164c8dd06510b1e59988790f6e212a14fc85f108d04864e789c9065d01865c38210806b26b459b4033890223e2018cd7f1b2900be6e3829f1b9100ae50e8b36804f00c459784a900c600c40148061004e009401a812105be00cc2bc813100560b243278b36805700d4013802b005e0b7c25a8063006200a40308025024215e40988b2f06fe12e426a888110da2ccc16387bf096d0b265988b2f0592082426b84c1060a13d2164c85f10da2ccc16483011102154a019c027004a018409082df026200ac017803300622cbc0318035000600a42bc84b110be21b459982c705921efc44084b68aa71a8c34b85530b3f2f2c37d44b7804e0094030812105be04c4001802b06622cdc32784b6896312d425c84b1166e15c43278aeb143a26ba098c131165915ee59d84850a6a16522a0c99b1669145659d84850a1f14dc2ca449d93662f5c4d84473858e2cca16fc031165e12a42bd8063006200a40308027004a00d40908b310066000c198847316660b7c24e44f5966208545c4848c899b14dc59d42df8ad22ccc5978b3715d6193c266886d058e0b241218881024e1fa427a87e309de095c27f850f095e0b7c26d44cd966e193c5758b31099a082426b84c10fce0c143df82c4899b15a426644d78a822cba266cb370c9e2cbc28a888109ae133426384bb840212ea266cb3715d6125c4d789a9065e22e40fb84d90fd112765968301026511ce2bd87b700622cbc42f8063006a000c014802506622cdc57584730ad219bc43c864f0b421f8c0c78215024e1bdc37f832f092e133426344738af62cdc598812100c200940138b2d02660c4c59d8537006a00c4597885f0f6e2bac2d08b3b166200cc0318003005200ac0128331001e0844280818f08e62ce424e86470c9a120419788ad0b3e23ea2d0cb2f041215043f5459f91aa0ca42cec76f0b2f1d0439c45958a022cea2c9cf9f067e3e822c8cb011625163e5ce82c685e3067c178457b8052009403185788a2b145459d4579966206341088537167515de0998b2c897f217c25f457395762fbc560456d885e2ec421545239d663b2225bc573096d0db6795833d1e590a267df856c825b22c459c4121804e0094014806300c20484096828906da2cea144c289004e0484012802900c601840968a1d166d0db659883050a290a2659d83310006009c012802b0052018c0308121025a2cc41b684b70a2a0bf4291412d96622cb4096849f06020c4c5998b3b166e2cc41448537042115ce59b849515d628545fb87e9085610bc12b8965176226b423c8b34896f2cdc25b857192ba2594215434b86963f222b6c34b1f8d0c1643f8305166515a65118b368acf2ccc1648b9b0589156642f866f0d81154e34b86a30ded15463b784f28a9722d459c4549965e1e1412d87828a331464597412182422cea258c1df09611506131825d0f01048609080250052018c2a044b189620cba104c209165d15061988b3714462cc41b685150a460bf418284d7031e14dc10844d7966e135c3dd84948a470db428a8b3716622ccc43f82890a6e084228dc66b0c39146613282610f0112c625882ed11e9145e45b89b082432cb4090806300520094598848d0a6e2cea258c1df0961145659885370919143e480890f11f113fe47b8bf911e913764e58b4686973f0c1a58fc4896f2cdc57584b7135e125c26e44ef89de2cb226bcb37098e2bac26b4209841209343c044fd8f861f0419444c792c6131a27acb2d0d3e1ab437b44f390922fbc42744f1926229e447c44ef8de22f6437944dd89b212543f4825709b707dc19744d98f7a1eec19444d78fc626a43de87bb11720ca2144c18f0512127226ac85f0cde1afa259c9f5096513363b784bb83f21e0a1bfc4b50976217c1bf44c792c20ca210ac215166113063f68bed0fc912fe599886d04820b1a25ec92f12622d1a25dcb3305920e9443684b98d7e2f6435e44b7966e22e44d444b5940e27d421741f583ea0cba259ca01140e2cd41e7842c89630b7c19744af966e26c460089aa85e30bc419744ad8a6e085a255c92317f22482254ca7d1671129e4588ad114a912961648b3288e311c459a42c5858a2cca251ca7d167112863a68b38893f194c59b449d8f6e12521bfc37f074a10bc3378a070d7d0dfe4fa867d0d7d0de61bf8379064d126e1978481116e24a224ccb31031a14dc1c1449793520abc4d7449595d61f8a246c20f1661120e55f8c0315751206499892d065d11fe2f0893311f511e64dc847888fb1114216847b87b20f6c193447188e2265c23cc9bd065d) (ReplayFast.packedGroup 6 0x107e6b4841383723552205ccf9073906e62fd81b9083e104c68d8cf7081506e60dc8d468bf73384231ccb519950dce624837287cf311c1b943e388c60f8c1f38fda87c70f8c7f1446388c617ec1f38fd88bf70f8c7f045938b263e742fd8f928b27164c7d346038c063e6c2fd8f908c07164c7d245d38ba63e642fd8f8e8ba7164c7d1445388a615a4794445386da3cda228c4510ad23c9a228c36d1e69113622685691e4511361b68f30884b109422685f51c9111362ff8e56884b17f47324421884210942fa8e46884b17fc72a44218bfa398a20bc417084217d472244218bfe394a20bc5fd1cc1105620a84170bea390a20bc5ff1ca110562fe8e5e87470e8c20a85f11c1d10563008e1c881b114c20685f11c1910363008e1a87af11441eb85f11c150f5e3008e18879711341e585f11c110f2e3008e1687930f2421280c71a3e105a1e4c1b91a950e761ce8421082a103468e439d837235221b9c3d70ba60dcc1e5839d0792180a372cf950a723e5a371ca2f0e861ebc34846e1943e2cda099c64f165a127c32381328b530cd405085a882bf0cdc0de818702bd183e221860e8c47110c59a8ad10c1d187619a86230c39135e19a808901011186370846109ad1b864e984308dbf0cd405f80a10101171e19a85c68dbb037412482ff03920b3a2cbc3370b2d1b6619a85a88b230cdc0dd818902bd002600485908daf0cd428d45a795a628b455c437586ea2cea29dc53b001211642d342cb8d822f3c36341ef966611cc5c982ca83db2cbc0f68b7f03dd12ee25d8b2e892f125c59b44f389e62cca05ec33901791b5600388928da71e2c59743ef87de2cd2368c00111411b3e19f8a968b47295c59c435386a6168a366c84b16651b2e4238b328cd30ce433446b793622cda356c9ab166d1a964d98b368d47265459a40a3893e2c9c051432d80020cb234fc9971669184600186108d370cf45154699866e057a1f8c3f116690fce1f98b3487ef0fdc59a43f587ea2cd234bc33501011a56198802c8423084459841a5867606922a6c33f0a9908361068b3083e707cc5974073800601ca0f4c1e9165d1a4e0f78b2e83e307c459745098a122cea281c5031675141e2838b3a8a0b141459d4691866e1ce218fc007063d142e2858b3a8cff296c59c466d8f0e2cba335c781165d199e3c48b2e8ccb1e0c597466394ba2ce2330c3531619197e4d78b368cbb26a459b465b909a2cca32cca53167104ae0958b2c825304a4596465785962cca166c2cd1665195637b8b2c8ca70cd430e46518df62cb231fc6f11659185637c8b2c8bd31bcc59644e5909e2cca26fc6f51659103e4248b3287c3211459943718012169a0acc4df09ca2d12021c0430bd22cba063c40f018e33f408e8cf319ea33fc3838b2d19be338c66683711962037c65940c78c2a0f8466f8cdd02b20f8466e8615018e0dc46678cb507ae174c1b983cb073a180c1e48c4716ba31220acccc7199a05641b840c79962031c659463b846618e617f82ce8c6f3b8c0908ee483d707ac5974635871a0e4c193462b81b6035c1934449889227bc217461b966206f40c383828ab3178c2ac44a7894e2ce2097c12f165918662848b3a8c07180c62d43e187c2339a2fcc5f91f71185e2fc8fb68c2b0f84674437386e6321a2e9c5d3192d184e59a88b11406264a307cb3508921836458899a877f3a3c1df8e9084170cd41e8820a8c17371c3fc8dc88c133b8c4df8ee48c0f23f42f34605800a0caa2f8ce050612380a2e8cdd51b8e2e7c6e445cf9d1e24d4748450188562dc421a44a190b2211a22ec47b0abd016602c85f116590fb659d848907ab14dc1ba43a18902173c197437781ba0b3a109c21316610dd62848ba90a010dae4dd89b7168d0da659981b505ae0b321b3c64f09290c4e2ed88f686130c241b3831316610d9e43f8b2c86132ccc184888116590d8e22d845d165a0d7632786f086ab06d4239416f880626fc59a410d86621742085c16f09422cba005c3630c0a0d541b3836f1a4a0dac1ea835d00160da41ba83771a0a33cc6838cb10742042c6598cf5190a1a4a085cc8b193e04346598cb119ea33cc6498c9502161b2c596410d995a326c6558cc119aa0434675435d86ba32ec1f6811d19a10f561f6811d07aa3354676800b1a0d18160dc8d4e86c7358c6b086051aa20d8c6a9460586de348420d8447082306e46a6436f882218141f08ced06de0f5466b46059a060f846738cdd19be340467a8b7d19e50f861b78cd319a20e841b8c365196d0dbe1b2835d19790d961f086050c0e0dbc1b8860306c9181e1b98c888c0b174c64c46038c062cb462b85f118b1180e62b805918b1180670880071c2517fe72580051c9917f672c88db1cb515a62b48b2d1e3a118478f45699e3a15a478f45fb96723e3453f8f8a8bf32ce47da8ad51f650f9e7ea83531fad0f8e7ee80091fbd0f561ae8cc107ce174c1ba8c9c86bb0f8c1ae837307a90d762e98c9a8373350c0dc8d4306ba2ccc3b98d4483732cbc6a281b9167517d659b8e3d117a38fa2f9c1830432084a2eacb31043a013424642b39b8e0acc6e445d39926127c64a420f99e633d438f871b065d082e046808080f72cc4105807b041d0ae62f189f509fd0a3e59c82b9051e294a2e7c8ab11fd17364ff89f9168d172e3fa87f30901172631687d08b8f))) (q (q (ReplayFast.packedGroup 6 0x13ba384c70b0e122d1a460cb3305ba06d425248138902204c19748bf89020cbc45688fe86430c8447f409d8bb61bd2040c0a10101020e04e808290972ccc17e884a916b2cdc575864f0cb922ce6bc822f1af522ae0c787ea873b371c4008dc886cb359c2a3411d86ca04741ce48a39cde3a0a450cd790f2635ea44fcf7114de3dca44ecd79044235ea0fbc1f7166d226e4de86450cbd22667a98f64912f20141974347966a22cc5918346912b104422348939b3e369a448c3010949223e6e388051b91095e3f482570fc522362a081df096d1b4645286d091170e441c58326849309241258326911308f411f8326910f027c05e4885924a2fdc49348838bda2492440ceb91d8121fe716854b1c5d206640c8b3683ef191c32f81f70fd121c6575864f06ce095c3f447f78fe21fda190cbc911f909ae1358321168d1a46348832890df0cbc23c88b7136921ae1ac8b2e8fef1fdc5a348639db63bc2041c0830d2d217659d838f0f51213e22d8b2c909b2ccc180884b83820b12424c5350a15211e02a871482e305c40b285e890332064418c4790cbd206e240832f116e24aa40ccb3717ae191c3524815888610b2409c8ad11f505fe332817f0ccd11fe53e847e901f3da47bc480b83822cc2404c45b0a01201e0b7832a90071c64301834b0e3610441448446832b05b40ca85e88fff1fd419747fd88622eac21647fb9b4e36ea3f7c79b0cd51c7638e8b3a8fc323e45f888fa8fbf18a432947d9967614dc3d741f5966e2cb4327865f092e07d432a47d78bb60ca23eac7f50c8e1fa2352cb3708f20cbc45b86a48fa7189432947cf896a098433147cd96660b145c786568f9722c40c8c8f7032223fa362c5df0e021b123e4cb2d0dfe191432a47c7966a22c457084b68f531ea459d47c58bc629f447b47bf8c96194a3d8ca010bc618cc43486be8f5f2cec0e085948f53070429f8594850b0a0c14283828f43032c06783268f3f1d2453786588f2306b4287478f87c22f94366478b848e091437b47898bb204323c3c2fd059d1e1628a8b308f071dc43b783288f03176c086477d864e16dc3b9477b82c61de60c486988ee7058c0d386988b2f1dbc2cb476d9672198c33f88ad0e920cba171c67f05c612d23b5c8a70da11da60e081ad165e21641ac84e48e1f0bac5a2463d81a21c3a30ec63d0c391d9e0e081ad165e0d6414f47658916121459c8ad3157100fe597821d007e07b2030cb3100c21232391c385019e1bea38ec503172a142a38bc87510aa13ca38ac037019e06ac34a4713830e1a620f4c1e9171a07aa388c219043a0caa387c2fd05ba06a4167470d81121b6237dc039038a1a5237cc6810ca51bde1ca8397064d1bd65168a2f06511bce51686f191721b42375cf4f1ec1113679f8f1308991b9e7748efc8c033af476c45ff9d7a3b4a2fece951d5517ee7358e7e8bf339ac74245f18be217f22fbcdcd1bc517d66e68de88b3b11946db459b9b4636da2cccda31b79107e20f8d94837306e46b8458d9aae35c22b4c1b91ad5151e6ab8d6a8897105438b8f62882b112c20a87151e81112e2b48f50882b105422687131e2910561e587111dfd0f2e1e5870f1dd50f2e1e5870d1da90f2e1e586fb1d7d0f2e1e586f91d590f2e1e586011d2d0f2e1e585ff1d010f2e2a383cb082a112c71a45478bea39b21e5c54707961bdc6fd45478a4e1bd46f2452789421bcc6e744a188ca1bc46dc446588ca1bac6d24465883e1b9c6cb441f8826107c6c044138372104c6b641b9881606e46ac437983822ccc0d681c709422cba016c00f001a0cc4029837900590326370846481030cd4064808b0496020228dc9630c4a0cd43d8864b0a3511ae19b8a2f0f82167218acb070bed05ee18a817a86a311ac1a840a588d602921a7c547069d05de2a38176869b16341a641758b1a05d227cc59b09f1118e2cc8526869316641a4436586ca1c8a1cec36519c60e742fd8cfa88170d94205846319c9164e2c985f88e331c6438e47639ede3dfa3b0cf6d1efd1d7e7b78f7c8ebb3db47be475b9e8e3d723accf471eb51d5e78484528eab3b8477b47519dbe3bda3a7cee11de91d3676f8ef48e773acc76547399d163a8239bce8d1d411cd67458ea28e673a347514731884a39da1d1cdef07451cbe6f883a28e5b37146ec472b9b863762394cdc51bb51c9e6ce8dae8017002c6c647258016362a391cce308150d96391836519711c8e65a8cce87c73f341f144479f960f8a20dcfcd1fa110467e58fd0818f031c6ba43c9818e35ca005c0c7001635da1b7c3c91ab5031e3918411088e106c063836f1a451c8e1e48d5e8e430f246ae43e39f9e0f8a1a5cfc1069517e67d885f88e3b3ebc2fc46179f5a185a38dcfab0c2d164e7c485928e333e1c2c946039f0a180a2e9cf830ba51c5e7a685698e2a3cf2229cf1b08a5114678c845086db3c5c1b685691e490db61b68f328e2b1c4c38a8f110ad23c8238ac36d1e5d1c4e77d87119dce1c3e768870d9d761bee75486f99d26180673e85ff8bea39a2212ce3b0849108671c8420882f38dc20b45fd9c6610522fac44b0bfa17fc71885f51c8117fe2ff8e4e8bfb17f472e43a39c020e8a206cdff08190f5e6fe83d68be337e41e5444b8dee112c3008df70be2381a300c6011c291bde6f086f59b961bce6da86f19b421bae6c986e79afa) (ReplayFast.packedGroup 6 0x6f44b847918cde21d438184de8f0b0d643c2477b8f222cea379c9610de51c5e3d586290df1069e0d3877a8df71c5c599438987121bea2bec5bd0af90e361c68a7e835701440d544e39ee23dcc2718a1e8ef312243bc469f8d3e2cd23c7c96d166116363c78b328687152c1a143418a962c8c1a0452d8e42163221bc7a5086d05ee0bd852c95232b5c55e4a8f95d62af2546c48709120c9a545c4890916121c242832716720cc456884d915752a1e3198a869513177c47e4a8791622b844ce4a858dea2aea24ec49d166d29fe24388c494f33c142284a7780aa1a52539c2db05a22d12538cb37129e2bac32f4a5f81c60c9a52ec0d102111b5e31386d68f8b2b5c3d389de886f18a40ac40d988b610da06ac0d501b20c9a098c8b10f8904be596812f16be04c23abc7570eb106ae06081ab11d129365268b370c122cd2035c06b00da09ca1a2c54b0689296e7768a59930a3c041b64a5790be292252aca651ee50b7e6bc82df1af508c66bc82311af505060a08707165901be037807104e5294e43c88508f671ed43d9832894a309941974a4f8042007c00c84b1110d293677184091dc9292e67a8cf3028225145964937926e180a524c40f17d61b2a523c64f166d291674789351d211b9e7478baf1d211136373844c8593237c1644a0d966207045064a41966621cc42b86cc947f10fc59a4a3796660f845ed865a8fa71e9432687d28cef19dc31287a502b128d66d9860b1b763742493cb2f0bc6249a519c0e10ded28c637a8b388be717cc598488788ee221a258c299096128ae1e7856b0abd03be26480ef09a128a659c87470969289e59980d11291257e473825703e9125632687bd092905664af864d0ca504f609d813d02b211da2e8cdd70ba236cc6dd4a258ade0fca511c5d7021928861ce888f065d287e2748b44943727d42f186c0901b371c4068dc89433095c3f484db006902fe05f80c1064d284e4c18f56941f23bc4fc4a0d8a7e0e0a505c09509a92826317832e93f714dc26449f98a6e1342347c68f0d1a0ca24f9c12916da04aa4f6c49f0cb91de60de877893cf042c32c49df95d62b0a14fcb330f060a7a19ec33d168d272608c810f13922cca4edc8790fc526ce4d98b3893b3217c0b18b2e93a7216c31986be93a323bc001832a939321643c186ca935326a459849b38b462f8433149b1831213224d7cb3104222d7c10949ad82c60b9413748bb91761322023c063008e08424d5cb3306121edc3c748eb96720ca437a88ea935301344d2c30b0705267e36683090429266e04983f29333173c74c42ed88860f4c3fe419191fe0644176832e91832ccc06888c0932f231c28245b98dfe16e24cacb2d09be2f4c30a409784de025c1394993827604f45a2499188da20524c7c6830ee217bc3c0498b8ad60fba481cb310306086410848e393fa28145a34803966a238c35143e787ce3dac3b1893710050dbe2f38d6716622cbc6a9889d06de35bc6c146e587ce200a225c9030dca0dcc43f85e708951d5e4818756889b1b94481844c8ba70f9c2e944158bce1b94481837310fe10547b3436d92060db2390c5e70e4117c643f85f0882f21fc20b45278bce0dcc2938de8884321fc210473190fe1cc21e4c5e7079126262f3836e83730dcc2f381b8818f179c063459d8bce0dcc2ce44a18bce0dcc250456986e6179c2b4498786e6179c2938de2883f179c1b9841e8827179c1b984128817179c1b9840a823b179c1b9811c88cb179c1b984651b791c9e00587268e330f9c38c459387ce164a301c3e70c051d6e372875a8eb31b943ac445192061142229c9031e16114a4c2c6e51e85260e3728f44930319d433c8328861f281433041bf8b1214cc22f830f06e1062e0c58698837706ec0df8326902307240e58326901b2044406832e8d3f1a8c5f8869e92af255c4ac832892e314dc0c4838292df2cbc3698be10b7525b61068b95042925ae59d853f038a16521c3cdc7056237221c0c381070e0c9a4b4c7b715d62ada4b3c6470069252659982d903dd251667a870719e5250e6588cb30ce524fe085874b04ed211659987b716660b1c43c8be5108924f637a88f3065124ee59981c105fa0b3249bcf7b1ebe3d92495cb2f0bae249e4348664924b3dc44778f7292470dcc2f38d67083d246e29081b50a07140c5dc850487770ee41dd8b44922f28544f5489b91362cda283cb3b0a4206b4283491596620bf4489c18d04250efe1df8e831cce39ba3f2c7e517ce1f8a487c8d511b20ca2486c7f50c861f9a484c0d105b207ba483c4350ffa0e2c3d048f396722b4445484b48e4b1b8450a856c8017179c39289071aca2414479800a920f0f240054905913a3542372cb3b1e72122c79d45e79a2e042c68c43e78dca2cea1b9c3730bce0f9a481cf0f1e1a281a479c36f018d23c6068881491df29bc536832e8f3f1e7c59c48ed888610da475c8a709690aae17682ab0d59014e02988e9806e1a520b5c16b032617a2473c65502d218fa362c7010bbe1b145e686c091cb1c0c3828b4691c72f3c2a048dd965a0cbc2f6819c91a72cb437f86430ca9012e013804b0d29234629b850c919f23f447f85e7118e07aa466c6490dad232e59981c111930c042b348c794fe2ce216ac8f905aa23da0d9c5e70bc61a540d98b2e918b0d6c19648c3965a17b4385cb2d0c9e)) (q (ReplayFast.packedGroup 6 0x2e962fd85fc974726f434f49f393e62cb2533cb2d143a193c32a42ff85fe03741624a6194c2299c5a34b858bba1c041654b21966e2874590484d9666037442642d185ea0b441664967966e26f44b348dd8f6a2372578c2430f6e11cc16b8b328877115c21d842e91bb1934578437786020dda260c4790c5e1302469c66f0cfa2e12454ca0713e210ba378c8a90de11f1e31987c681db280445888f681d703b4075471b8b26185c38d41eb91a62372075c0eb03d52e8631388cc973f22c425b4b0d82c62c325cec8a90de5162e2c58587158119460a981510b7219445e588d29737371c1588dc896d72f543284b6982c61a621d0c7e10bbe0e82593c339065d06160c281a4962f253c59b495392720cba38dc34b051222521f3c71b05110db65b5842507ce2c9a06fc95316d2037c1b643a392a62dac1d1492396d2037c49146e596d61b92225cb6901be254c58b844a882b254c5b480df162e10522fec9530bf9149e06f8b690a4d1cee4a9873a8a47254c29141b981be06e22cec0df16d21672250c0df16d212822b4c0df0ad1261e06f8b69130d107e06f8b69083d104e06f8412823b037c08e403196d200c2232cb6901be1192393cb690e4d002e5b4800b1b3a36c21a5cb6b06950a265b582889733254c7574b9596d2366a5c9cb691b312e3e4a98eb08f8f28043e34b89965a21e42dc859f8b3e19525c3c66f0b721b225c2cb2d08b610aa5c1c42d16ef2ddc21a47ff88b60374215412b8fe61ffa04fc09f02552e06315842a8c7b2cb43378a1d0f922372124c2490c792df60178db296f72cfc19c88ee96f3374c6cf859a96e72b4404a8b3496e31d0c35f4b6f85522d122fac5f507ad03de07b80ad06552db6054827692ab255454846e78dce39ea5b5cfbb10da3ef24a9cea516d63a9459b89531d4d2dae59a83d31d4d17466e085d08d8f0c2415f86cc8d871b0c5e386c6909f1a24337884f0ad90ac615882ad06552da66c782431b211ee659d85210e39090e12187b916652d465008b509437284c7b4486791ca219c50d4b678bf62d962fb85f08f9b2ccc17f80dd0f9908ee11d8bef16792d8e22d80c5085d10ce22d80c508652d864638504947f25944ae894f147e10ca5afc9f5140e10d24a1c0df165a33744a284128817102c06fccb11966250c06f8b2c96bb26147434b5b966a280431985c296af110c0628430854f0ef415383ba8817102c08e894519bd2d5659a842f0856280c4b2854096a70cd41944b518bb223f256fc5210a091e1e0e08786904f0c24413856690ff06f40e2847a8bcf115421e842e881b2ccc16b8b3304820d521e5c3d71ba2379a1b9c23305990db658b836d0bce21fc1b983cb1e050f5e58b83d687472c5c3948dc1074637543988deb0e72103429189850e9a3a1c3ab8e9d0eba3ac456f86e48be32c5c2f84b4f962e1032397cb170e5d2d3658b83a2969719c44fa89ea96932ccc17e82c49687036c028869484cf19fc1718267065d277e4ae89de836701540d94b4185ae1e1a574cad7129e2aea4bdc6091d9d224e6ea85d10c16224a4bac7b716022ba455e41df83be25ec4ba8190967f13ac276832a8917122c59d4b3d966624ec5b7884a965735e43cd8d7a96532cdc45b89b90939250674789411d212c9e7a48f5293a313b44e84a5182fe2944333497f92fe25ec32c4b25802e004423d4b23967621245c8857a8da71b4c5e486669643226c3524b1f90aa21845a3447188e22cd258ec005065d274627589d0954301fc2694a0985d20c241664471941211c2527c08f149d27ee59a89b915410a760c689fa852f0a7414b8b449637063c3484b1996620bf40e08498962f37d41748df2818f031c6b38d6e962b19e43c446918dea1a42589c3cf102918ee16b80dd036a18ea588c5bd15a20fca587c0d10ad92c3611a848903152c2e597804305ca07ca584c64f12bd2c1e18488790acd2c1645c85ef06512bf632788e681d3034c07483f495ef03dc07a83f495eb03cc1f7435786ae0cb2424c4851091014e0db80528cff2ce42d18bf30cfd2bce34086830651087e10f821b16892bc6313865295df2cdc32e8bfb0d592bb64f288db08592b960e082ce95bf3b147bc8edb1ed23bc453c8a1295bb35942a3458f9666034416e8b330b1e129256dc45b111615b23c3c2330f0d2b6643c866f0ca92b5618482fd0fd12b3e337885095933bb477786091d9e17fa066cb3305b2033423944dd9386137255aca1715671b8421748bd917a2cda551c09504dd25964b28b36954322bc4014a9f96660b640688472952f121c24489aa952b2cb450e870a84eb09d45b3827695272ccc06e88ca950f371c1568dc887ef2cd41fa8b6707ed29fe2ba83528e5b21e41f047298e5a1ca46e38dc91b7e2e7c6d946bf96722b4c25a41a18d82068435f4a5f85b20904167498395722fb4560475b960611ca3acc0d10d121b2a229c4530eb5105e229875887af0f5c20b43c98792361a063c0c71b111d6e4c1875a884b260c7ac4421884221fc2128e78943f108473a4985884239ca1b6c36d1309114678384509357038452f467381be19cc596486d95de2cda345c0df0d162cb2174c2e9165e21b2344c0df0d122cb2443c021110d24f649e8b3892e30b6406881c10f0d25b65008a868f8b253c3e2491b860226aa029c0c100a521d648d8b3a8f57) (ReplayFast.packedGroup 6 0x14fc2ca87b70ecd04a659681c5037a0c9c315812898d712141c7854b0a7e1654285887f118e31ac1c787a910be14fc2ca835910fe234c43c84f298d72cb45c18a07073e178c27f4b8188b62e02616cb3902a205543a38a510cb130760de83268e4701543914a5f83820c0452f4b778df60daa0cbc799060a064c0cb836b183928864a78b3692831b2c5ee865a9273216c33e86ca8e6b39ec39c87351d1e3a444a08e871272261451083ab9ba22d3a158c801163a0ac21cccc2d07320eac5bb4c2d87320eac2164753930a30b239ec7530e7a1a42634c14d0e92111a4e9c67913a5319e383810898cb193c3f441eb965a21e40f54c6198c22cea631c2210c21318629b8b3097f7222457249559606255229cc53916752d6e5fd8b5a98bf3a7439d4bb1998e2cb466e8bb1128a31765b2860b0be1316e26c820106cd16762f8859d0c162d9262cc8c70a42315e45888f698ab39ec2e78ba498a711145c1443d887a115c2184c519402176427f4c258c9e197a5c7c46d18490e2e1c58b8e989f1e9c57440cd911203321f1ca2100062e6a1a5c34b07c5313632f8bf700692ed67378b671d06174c5e68bb51ee91b7e11c83970dbe1bda625c2391455051e0a38cf497472b845d14c498c1617d25d1c6311745223644681910a81311e6d98cc70816151c018859b0bea310c1eb4c459dda11423dcc3850f710dce59982fd06e5310e1ce820e9883031406c458f966606d42c74c3f943e3a1a0f6c03b03d930f67778450987708e424985790dbf11ec36f4207840e12d2610c263065d2f5e2b28c208fdb2f5c3f64c3983622da25ccc8c70a42198c25a826103210dfe67a837f19e518be31789bd13392c360d88b0c96eb2ccc0da840d16ea2e62223c7a302561f42208c411088d11ce06a8472896f189c25b49df96062b444ef4c3784ca196261aca35176530ce50088dd11ee176419449d3940217644e9496797ee259a618c005173530be08e8546985b3a1c615ce9d172930a676685fe984f0f3c612c43f17051bae7aa8f651ef6180c2c984110dd6111a1b6ce871d3a1cec3a6836c984715ac04a82729843158c4c9437783520dda1b6ce83172a2f3476d836c8dd72d9c2e98f771e921baa35bce670d6d2ee66cf8da70b322ee260fcedd1de130762e6869a8d6f17e42e78bcc85133dd414445f19b3e12845b28b7d0be1184e2218612878f26f435b43c5852e0f1c1e242a7854e0a941dd48dd8cea23725b7cdc71b920acc5b74c1b9ee227447b94b8f87b22312328c65116591cbe5998241153d10863978420969b2d3421047318e5e1cc220dcb4d0e610d2e1a5841a88230d2c208473b971e1cea5eacb8f1d8d2e565c78ec487930f245ca40c7818e2e525a7cded169d2e4e6c28b9296ab15b45aa414982922cca5e9cbd31665234e34488d28b570ba42d54bab97aa2cca0c5c23503152e7e5cf8b34929b2eac59a46f1929a1bc2427c67d109d21264248b3a825b1484463812d09fd2b6656c8b2c910f007c4434971846625c2396c72d16651f1e3e38b348d8f1a24363498f80b20c2408a84de8f5723644c747918f562cc21afc7911659016e02c805a82e7042c0b940f7917a0d7a038c07101ed306601d8139043a01340394c17879e2d5a60ac247011209ba36fc0890dbd304e1e784430ff9276e32789da98233bc47668eda825302840944c0f811a16a2606c87911cd1f7e32687de98172cb443c863c9683035c042c09b0109261e0d48b408be3261c2f8409f965a050404f4c099bba2eca603c7a310a12ffe6e885f497fb3b341d143c5878a12c25fccecd1dad2fd6085826e8a4f0f3c1d743d78a4e0f5a1b9cb3305ae0dca5f8c30917312fb60ae832897332ccc16b824105992dae221846d0ff91b5e32586d696b32cb42dc8b6b03391b963ae86e4912b00c42cc471b8c06174c38d469383e22d64349436f86de2e4a406ce9b17311cb6337887917a9185e3058dd08c0b3d4c3018f650b263dd41a58894828b33d40a28cf28513164c2e9834b0c2e106c14483e288e70c04167414995e61cb20a3ccf3028e05220f9c1f3021612d2151c2e908e50a866e38dc9101a0a8c150860497d310947b443c380b20f0a169c2d3059d254e7478e911282254a4cac5ed13292f2e6a98b2f1662359c44e8bca933326645cc4be79d062f325f1c889059d2ee65dc802f1ba12f8624088f497bf00ec0f9436d9de23b0453c8ed708a6296c1b64bdb9bd62d3a59fcf71167e3dca5eac7a310b61b325e9c7b310f228da5e8cd83172517de2fb85f08317058c0c54bcd9d322e621e2c3c5052d2f2e2a38030901f09141238326874328041d047558eaa3bc43ab8a79101d2dfe1388b7f04e52f260188da8978b2cb466e894508c92f0e018859a8ca3190c3284895912a174c5b3c617051117f65b385fc97833b5c5dfce9917323b025cfcad1173d2ef65cd8005144117de6d98cc7165a33745d88945130e17dc3058d9e977336a45bc4bb7800a083a5bccdb3146a36ec5bc4bb59eca3b047a98ed714b52ece6f383d6810b021434b4bb1998e2cb466e89450b3905260a48b44975f26ac167480f8eba284c372c80f0dc90dde16b824106ed232659980dd11910e8624083a0975b177c47c4bab91622b444464ba99ee22dec7b9438980a203041c4410d95e60ca42f7810c974f0ca438bc64b0e2d)))) (q (q (q (ReplayFast.packedGroup 6 0x2cdc4b288790c9e21c464a838b018a28744af438b88922d541b584790bc2251a1a4c2f110ba14fc1c78c6f069a1bec0328965166e2fbc5808afb15d6193c55d8ac7143a12f432e8a71122225cc1a4434d85e201945f786810d060d3437a8b38869b2cdc4b28346869325e4190434796722b445758aba80cb01941788bef09162ce45688b37129e2bac55d406597de217442f838f11a614fc63784e50b2a06f45818065118a2e0443c8b2c832322c45688c570322176c37a8a2885e32c0c178431393760c12178c2f1165a116c1c7853f062612442498b390c562e04217887f08f629f45a185e511520d1c1d48504868f2ce445884fe86270e3c18983d907b631b2098ca0102610d0e463850a86270bc4596838f08b610ac06b8065071631b2178c4850cde217c5f7838f0a7e31bc42e887909c901961c78064859718545ee85e8852f28042f184fe845f217c117412990be2b3a078cb3914fa1d0451784a680cb31ac59b894f00ca2bac094848b052e03c459c4297906a16cc55d41298a7e31bc03240f195a2253c059c7b7151d027e0c689f8813b3074193805509310196059806501e202746358b37129e027c6358b370166253c094848b12d1027e04f848b12d1027e29f8c6b1672034c0c6894f15d6027a117c9810d95027e596845b0616015c568885f0a7e2b0455e8507145e28b44c084fd0bae25bc165809f0f1e08bc147c227065504a642f87b710ba2502059c06501e2027459b8c6b17de253c59c8ad10166122c5758aba81672ce4568853f15be217c4a7854b06ea1ea46388c2d0252217c2a580b30666234c6498802825304a443c8c9882ef0c2417e8c9882532cb402b830b08b604a2032c0f118d62cdc222828f00ca122c6358b3915a2027459b894f02ee25a2147cb2d04762ce4568894f15d61edc55e423b96062d8a0bbc23b15d62aea034c29704ee15fc053817702e501960328c6b16722b4459b894f15d61edc55e406581e2111459b894f0a7e2c0c1ba8b63037a019434487a101661404370834680cb31ac581853f01e20dd40de834d0a16144428e8b3918e22b7c568809d01a61c8c2228b37129e152c23787fd085e02cc370845918da0d0c0348065069e217c2bf8c2d06261d2c32c86bf02fe2a9444d828f05e10c4e14b858306260a721a3cb37116a247c1ae428f851e2942189c8bd11690a5e2be8296820727fc0814305936e11e42f08304859323645a842238f5a2a4207ac2231689034e07a80d304f904d659c8a7d0bc2176c3bf83290cb2187447740f181e2178c500809d0a9614fc16480b5026a2cb402b830b08b604a44cb84fe859328042f1854b0a7e323c27f4135891628042ac85e314022ce45688a7d136628a447a82ef0b71040e57d8acd0cc103c604e8b3701e20c4c635853f05922ce2078c09d18d62cdc4a7853f073602746358b37129e152c29f810300ae0c2c4048b6308b6031407880b307ca0d1c1a483df07ba028409a847706760f021cdcb2d00ae0c2c404845b01e227cc05983e5068e02841cd431398d62c0c4a7848b12d10b262a589ef191e0c4c581894f15a2063429587c10f8613f416486f50ed6162c45d431391be0c4a295c94f15a22bac55e43c19406253c59c8ad114fa183c4a6848118f50d3622a85e70a0202cc3d04297968a0a5c17082728207040c6358b37129e1edc5758abd15a22ce2081c09d18d608ec081848b166e253c5758abb15a22ce2081c09d0a7e323c3d485950a1606f4081809d0dc231ac29f8c8f0476152c13c41038a0202cc1f287a1085e06b46358b0115f608ec59b8aeb02050d062c4830d0a75040e081894f16720d04568860f069a2aec2958a2d145e1494579833f16ed0e7e053826c84fb06342674279966e253c45a88bd15d6226c327887916722b4455d818d04fa28bc2678af304f223bc63b81f4813b31ac04e8b3715d61edc4a78b03157a2b4459c409d992e02721cdcc7907b902765968b3718d62bac3db894f013a0e6c59c409d965a2cdc575894f01390e6e22d853f15a22aec24583c1073616541cf80b3037a18ac217409d98d61edc2a58b3915a229f455d848b145a28bc3bd8be109162ce453e845b0a96202406280b3089231b419a809d09fd2f8642f85e31402260461681a117c1325e64b8b389933217c33784f2992f2cdc63587b715d6276c43c894f15a22aec2458a2d040a1f6457984f310bd251e4a388f4992b1b8422d895e877b0cac1de804f0769324e2ee84788d1b0c2c24c44378d1a10da648c6871919323e463850a991b1e8c43c8768974f11d45d34c1d838a3072645c07f015626ba644c18f070531d629f84ff118e142a1ddc245034d0d961b2890517a10a9e1538c750775321e7c086028bbb1774165819312dd0c1618285ba8737015c29f8b8308b60e7c1cd842b076a143406d80d70162307252aca551ee101162f28044990b091c26b4809871e20221b0c34306920d82641c24304821392640c459085d09e62f0819511ce1f8413c8af298ff016402b863e95bf06b456f4c7d848a091c31a4c7b88f2178447a4c7986920f7a63bc7470cb10a96152831e86cb14b41b28b9298eb088c18f435d90f20d7252fc0c314bd31ce45e865c81e3034c07883b498e32a0428549df8f6e1bd44ef4c6f86b21652636c53f12d630742ca4c6b890a31ac33e8b03071e) (ReplayFast.packedGroup 6 0x2cea3f6cabf18022ae23f5c7ed0fd5040e541810285970b2c596480594922cca1c8c391108d0ac640282b09283250459940538726014a46ec95111b91c5e4a8871688c3281c2304807900e3b8a552c385184d2a8e00e8019051d187e011801f051d0f7630f83dc95432cec2ca8b910a1507a60f48b2e8a1f122c28746bd87fe1af254ccc1d0a292a4619d863687d3152c1f48bf509692a3e2a584fe89a7134c5c584ce95131bdc5894a81871e10ca53fc51f14fd28a64998610840308045f6479b8f3616ea501c4410872087a4ffc6e1143a169421849f98b0e312a403cee5149a201a4f9cb2d0b720cbc322861493df06b459749ed8f5a2b4c55f4117822e042239fcb2f0e7e249a4e2cb31035a0c9c20e805103b213d24cdcaf507e51ffe1c787fe932f2bdc07484ce8d8b1b1419748fb978e23ea4bccb350ade10144cd494780b21c2a2cbc5970e82063c2f28911844226ba473c2d917f5237e59a856b079e0fba469c34d041b2e341064433888610ca462cb390e962b4c17148bb96062574459c0b3180a25a2454c7ad114b2b4c55d489387da1072430cb3b037a124c1ba4855835a141241ac5bd0ad62afa2bbca8116710ed61da8b3689932a84264407d8aee0e9459b849f0dc22bac4ae865c80f301e413680a900fa1e3a418c2d90ad60904551480f848215ac04b47fd938a27345a347c18b3a310c5b2477f8c123ae23b5c46517651d9e59b8a1509391cf64f685768d7f3bbc52c44db8dc219721a8c49709b505e60b9834506a205e235ec4070b6101e603c80910f1d1a4e02a806083db07b4195466785ca2a8a330cb310e220cac0c189ae852b063418582948ca71d2c35f4219918e07ca0c0c2190302084a320cad30dea2b0a0f8c10b0e9607c2283c5370a0d04d6598853f00ae04d2317c09300de0fe21b2c7211662359c6b783648c47369c6e088928c3b089c59844b18c6628044ce4185865612c40c2461b82261cf230bc94f166d119620587211ade2f446d484650c2e00c2307c489090e1e822f4c62b181d17962f18a7d0f1916ce2218c408b1721e44384589833e00d22bfca010c5d07ce597821d007607ca0cfc19b033e1a7a2becb3b0a6e121430c4459921e1bc2130c45904c22fbc2be8589165e2cc459c857f15762bac59b45898afa098422c8bef16622cbc2c48aeb166d162655d848b0ef515fe59d85371162236c1c281ad091628b45178619118e30cc59b457d929e2cda29dcb3b090e1dea130ca01167222c422c8aaf04c218bc59b4261955a11645978b31167606b459c88b11676145429b848511b60e1430c88c7096a198c13083a08a5724cc544451d91b623f2288c4a1189112463498b2e88b32b4459c442b88be115c10f441d864e1bdc5a1440f8dee1f621f2c6810b190f7e7338c5487bb190432943d7966e285c612428f9af235ec59888b3051d0f163db8ab687832ccc11f8948877b090c4a443b9871e213a1dbc94f166d00c620587211ade2f442a380311772367c25083d716fa17d21dac6e108b61f221d8c68901a213ca1d4c8bd09910e6e59b825710610d263438348805b0e3c016438b9402178c35e40ab95a202aa1b8c1c10a090a063d5832883ff28042f181ff114a0a020ffc67510be1e0c4c081ff0cc90a0614088f681571bd455c4085810a0c9a03fc0ab00fe085a042c80f017e02121a6c30919110d2643c8c0680cb285c1a3402d967200b459b8ad100ca253c059412990f21edc09443058a461d32016c305090a00b4032853f06922fac3b38594869314fc637802d10be01943d4840e805b14fc344866f0cfa2cb4469845b10fe0f6c21785950af200b41d485048683004c00b834086230c441b842a790f20a9a1a3c8e703e90d062498c6c860b2ce453e88b11402178c27f42f18b06264a081c86102050a9e3da858c84fb1e84216427991422cac197423b90b21d2c33341358616186a034c797135d0196178806512ca2fbc59c8ad100d2122c55d8aeb166d01a61788b3915a201a442f806512ca2fbc1c7853f18de0d0c4b585950ef606f42368b3715d62aec5178a2d1302177409a85d711ba1bd209ac5490cca11e4521880281cf26245e88d671add01a6178806512ca01a42458bef16722b4455d8aeb166d01a6178838f0a7e16540d68065166e0d0c637896516062fbc5808afb00d22cb422d80c516c604d454c84451672188c45889bb136e039c42a8b1f0716298c63b40e793762ce445880e6826b2cdc4b2834680d30bc41c7853f0b2a25ac03281bd08da2174285896516062fbc09a8445167208ec13c8aa5145e28b457980690691039e616830480d30d040d685110a3a11140de853f071e31bc646887909e60ba41a683b707720f141cd841d0f4202dc13e829d0b060a34143806901ce023c15383bc87370ec4217434d966e193c4b2838f0a7e0d3459b86e106c6247c45a434d885e1e8405b83b5143a31fa1a4cb3710f2193c50e895e84f30bc459c8ad100ca2cdc4b28bef15d62aea09ac2f106922a64552885d0a7e0e3c1a68065166e0d0c5818bef16022bec59c88b1073604d40628a1d04f104d6178838f00ca14fc1a48b39145a0d0c5818afb16022fbc42e834d154a2a64458839b12ca2ce445880f10a7e0e3c6378b3710f2193c2798a1d04f2197422d88bd089209f409a8c74873714fc1c78c6f0df6)) (q (ReplayFast.packedGroup 6 0x1b9c2fd4c7796ca31d65518b2b1779269659880570a8a26925d7c96311652e8600a8013175d1ef63de8ba097472cc459983011746159a636c0f1065114ae500852a98d729f440948558c9e1ab2336c8550cd931a61e88ad1166931961808986989b048459b4c49967606b457a45e9872a17a437b444188020fec10f43538aea0b9c2208352988f0e142864c4391722cda620c1ad0046007c00d85370cc12da62498b6894af2ccc33e8a5698670b942d6411995d6136455b410f965e04640878a7d0bb625aa43acb3b070a21d22d1c48b0b4530c64a78222841b08341c14139827200ec08446398c722cca616c88909ad30a61588c2795d631925ecc48b0ef5198e18088e68a6711141bd8b628637188c5ed42f786160c0418d42d385ee0b4a297c52f0a662d1212ecb3904ce0974508866297472cc45ec80d496e32dc459c4a919522201a39bcb2f0bae25ba247cba31dc50eee24783ba84fb110c13e47338e661cdc3738e86984b287459b46dd967614fc36e45478816151a604cc7d16451bf63278a1d0df922fe42d863315c22b021cec9f511ae0e722e5c7f30b9622fa1cec39d111e2eb624088bf975a22fa4d2cb31031a2692484c52b1266177c4844add8dee140251ac11d15b90c8e6b78bd0863728d460442f386460bcc18d8b468fff25944ae87fe941702645054c07942a22e432e4c019b7e3752531ca6314d22d1a5fdc14517792fd644f853097cf39ec2e78be697db0afc59b45798af22cea5cbc78302511a5e59586968af315e442e4b27952e2f8a364c6330d9107460e88b30861f219457d830e8427084c59d4abf9ace2cc45978d53172d103e2dc840e8e271edc55f47058b7a2dcc1f742138a7e0df452441d18312084c0e88698830f061c38981d10425103e42d8b9085df0bbc47d42bf8d121c1406e882301c20afc59d8b27081e2cc25f5c8ad11f526d64da8b2e80cb2cb443c864f00c92f8e59d853517c515ee59d838f0af52f963278a17092d2f8e1c7859497c3042c0b1866497bb21e4327825697b3015c59881890a8a0e0a5e5cb2f0bc619aa440c60911011dce0c38772977308843c98b2e941b01640c78a0c942322b41974705952e2cea32acb2d0e0a284432a478d8e961e323b2cb0312ba1d9226fc05909bd2e8e3fe8ee4972f22740184b918c5a1b0a5c6cb2f0f062de653e874b124d2c9e02c879094a7292c4508bb7051d08a61148b448f7f258c3df4a478f6e276a39fcb2f0ede1cfa4dac5e30cc9264e59686e1148e2b62490ca7d0cb104f609e84e109ce264a131c25b04c61f42435caa110d61652484cbf311f10a9617d82a490ab2f94335431792420c5c494483f95a23ae241ccb31038a0144346444f889e29fa411cb2d143a0d722e6c889153d0e2e3d888690c662f641c5431986321732407c94f05da2cd23f5cb3b0c6a1ea2378c647137a26d236ecb3b0c6a165234bc8a1164e0a3a31cc241121117d63db8a528be7117c4c9453d989a2cda298c6370006201a1bbc6631366231c42a8b2e86db2cdc23c88b712961d9a125c6390dba092c37b899086cb025440740ab929e02aa04dc6f515a61fb2043c08701361a5a0fcc3651672210c0fc88b3166d0b761cb81aa83f307e41bb8b2c83f306d459c857d05ba2cd4458853110722b4429e8b390be607e41b645f3945e12d229ecaf3145a2cdc2cb86f086db2cdc57589da86cb0b7459a894f166d0b7659c85310a6e227441c88230d1220fc0da853d166e3b344f18ef907a6119c73385f31f52253c57589611f023ae41b682dd180a2b4c6cf866f077226045968cdf1cf60c042e783648be719bc1bb8b2c8b2f236c28a457d918e15f21b6cb371072210c55f8961145e26021b2ccc708161c84063800b1b561ca46d98d6706ca17542f9836d0b2e2cc21b6c6231b4e201c6a98bcb0e622de42cd8739169e26141b68e6f188e30c42fa4473831e1faa16ec2dd0d1206d44f183d3102a0e541cb8961130219bc19b888908e62cb2329ca7d0ca52e2e5f988fc8a7b14f43378377165914f629e8b38930f0b5c5f1453d908622cc59b45318d12261a22bc5310a7a2d1221cc457087210c2441c93311052df659d838f16451b4648786d08c7f2cb4184864f0c7d2dde5bb82c49687090c5a14b7786122a52329c65316712d5652c8b5198523bba5a1c55b156d259e1c785b28f031dc43c047e3966e191c4de8aeb129e259c5384141831e06343f140bd828202f24b5cb2f0f0619921c9cb3b072625aa57acb3b0a6e12142844adf967612242ca49f990fe14522d9c3cf0b650aee17482bb09e5244e1c28a489207016448148ff966214dc48948fb91f623fa468c04b064d1e260d688d08eeb23643c446a3966a052c0a88479129e1a8a1e4c3c91af2031c4c48d531aa22e5c6bd452596622cbc0d7877487d7231c2924045808a2cba189c313165d06460c88b3887d30fac1f441978f2a065a473c0d111cd14462888030813b027459845dd8bba2cba467c321119d119624289f8883f107c232441d983a10723b5c41f0ed507fe0ff8b2e845f08bc5994acf985a2cba566cc6d16752b060aa8c6893ff28544ff45078a0e2cea346c68d166106060c08b3086e30dc459d434186822cea153c2a716650d761ae8b2c95073264599493992722cca524cadf16751f7e4a887de908f2e8c59a47b98f72) (ReplayFast.packedGroup 6 0x3d245698b3b035a2bac320815709163d7c29b87910932121424384f5041a234c03d89db1f52313c3f688a9043a0884262860b165a3ae441989651f02201c4ce8f71122637746a98e67185e2f241d18e7b071e2e02320caeb0cf219d4417864082af0c2402c8b3716722cec66081ad1e92342c77c889d0b9e3b346b3800b0dda328c6b78cb1180e1ca442d8f5f0a6e126427a88d300f636cc600821d04421b8c3058ca5100e26744878d530de630bc1948bc90662055c2f58dbb17520eac2108f8117c61ee42848cff1cf6399c46381d50e722d740768c5f1d721d3461587571db61d747788a7914263da43728f791f52180c5b485931bba104461a8bb48c83190468084c69a2314c42264d0d9d7230aa1c0c017002a0e045c745c98b920cba660cb371982343459c4d0f979a2f52686cb2f10b633ec569882b02ba1dbc57584c7157924be4fe892f11f133065978cc114fa2ce2660c73f166e2cec1848059198220ac0ae8cd515d6343459c4cc1965e249c6604d0d898e190419a86c89a1719f4684cb0319f10c462c2845f06210efe61f83be9a0f3b8c2038ee49a0b22841074cc39cde330a529cbc914a614b25d3c5ef174d08a67718ee51522101c1ff82289a072f2444a46ed99be1bb466e4cc398ba330a680c6e30a6e234a67fcb3b0f222a3437b877a99fb1d2c5698a7d1582204c0a9844699f733ec59743d5967612141ea4cfb8e962e4a364cb3b0f2205e20b4c16902ca1b224cec74b0bc9189e46a86f28b8f171c31389a3133933e64ae8ce2996b2cc44f789a4972b32d47a943bf98560efc5ca4cf7805e0f2a678cd9f197126f64de8a5899df16142c08b44931702544c54427884e3be2676ca4b051d33ae6008d9f0c4533a659d853f154131067378c408d93216c364492192422ce2673cb37143a22d2672c785150500ce0d0803299c727d448b4ce190f62eaa564c30910f20b124decac913792eee2658bbb099d336e2c085631019336643c8afc99af122c1ba853716750e7e056839e91232ccc06188908de7229c3794cd5838e2cc20cecb2d0cde06725cfca01173d334e1c28c52807f2cbc0d68521007d33467b88a6b1ee5311e2908c46999f131c4594ccd92c225a2665cc5f0dce1cea455cb310baa087418488ab135d33260658990998b30bc5e14cc398562e54373c6e71d0525660da82d7059d12de59a8959096d017e59881c1122a017c58c4cc18e962ce25c9cb2f14fa26d20bccb3b0dee145201ec32b007a00ec0bc440b88162e4c6b3854695ef2ccc06e8301058908361068b3081d32bdc07484ca997f2cc41c18061061a11043884cbd965a042433787070b3d1e6e2f0879a97c32f840af4cbb96ca0a3c5e14cb9912a0f2c5d98cb7805e326a65aca590a623bb2659cb2d19ba25142b44cb197a2241408e4645978624142cd437383520dca1e3cb370c8a0f1a430cb3b0a6e2182656ccad16651e4e3c9866c847708ec59749c7938e0cba657c587047231e2577cb37143a2bba656c78314ad326e6d98bc29913178c4fa88f898cb36ec1d54b5b90da161c454445988b20ca208ec11d1726359c61747278e4e2cd25a6c52d179232246a8472791622b845ad87c686371c9c18d47f592462f943948c011699172e3fa85ca8373328c0dc4b959d3e2e525eace9f17a91cee74f873a943f3a745ea4733943e1cca62eca1f1d1126164c28732988326147444b4f9ba62d3a5d9cdd317650f261e48daa980f0f246d6400b8792002a063c0c71b552f960638dac9247031c0054599924616622cdc9230b3514b64918da88817102c296472188161c8208ec11d0a59061e0c38b308497030c1254ba183523192032c065166d215606e8c5c8da31b8442a451182861b4220fc41f0a21186e3dd861a93932724599417d837a05f25a8cb51166d2da612a8ba0968706c45b4495b92b6301a53fcbe5166d1c1656887049327116c4c9436d82aa0db2407c95d101d0b9e1738a7e8ca7194c59c444f85d6113a489c913167518fe180863e8f7b035c64d459f8b3e2cb2318c6470c611ed64ac87bc8df3310459846498c921ed437c4773846a1dca3efc48b16850aee34482ba8f4b1e943ef491791ae245a4e4c679139132ae3378cde9953122c3ec4ca7898e2cda652c9630fa516ee30e85ba86371ca418d4b4d97b62d3218dc31b1699328e08e8720980336cc3058c00994311dc0844c9f8792367c0058dab0e5119b63368b2e93df00b44f74c9d929e2cda62ecb330d120a7a250c4a118b9145e28b8b3699370f4460746d38da62cba3ccc38f16c51e563ca879906d5234e5988309031e234a4d6c445070a10ba39ec0950ad626b21d2c3a50dc21cf24d6c245135911f61c2847c97172a1c2984b0b812a26b2254cb0b025a12420d1c0ad0951066e0cd81a30fd1112e2408b8b1759105620a844b1eed2b263008ac899332b4459c4c97805a2cd2606cb2d15e63032524cb3b0a6e292234cc94f15d615ca0bec16102fa124c34c4c81871e32025a8c64f142e19724deceb90c022d42334cb330186232a318c6310fea26f43344c9389160dd20d0c5e30341323e1ac8498991b3dc47b98a6d09d61a5c5978c89913a2cc22accb5f0ab131f63e7888c88eb11d42bf4c7b9662087c0d689ae875f004c006846d075d2e1e42d8633170d31e62b5880d890a157a2fdcbcd101a))) (q (q (ReplayFast.packedGroup 6 0x1da4411859515be016430789910e2a146c5c6421b827a086c5968879166e193c50e87a30cde2b643e486ab0d62162c2254265966a1c5c12f86830dea116413080f084bf2cd45708b2d10f22cdc3278a1d10a2167c35386ab0d6222fc5c384790b85086e5968879166e193c29b8b030f460e1410d86890d021a0c2338b1303e5086e3b489130b16335c5b08b2f118a2e220f9c3d315d607c637a88a8827b14dc58187a3166e031410d81f315d62b4c09e8ae9091628bc0f88b3711b6243c55083430b2a21ac3d28b2f038a06f4410874b132205fc3b141f18262098209ecb3703e63e045698aeb1f52086c2e78e67018a39ec29b8f5f16063be43d1860b166a3ae42218ecd0ca6188444e81ad05ba3d2442d825f10b614dc06281f3166e2bac5698b350886194c31081ad15f62c0410d8ce917e604f43a48ac10b461a9c35986b504ca29a447e86d5097904f659b8b35088614dc06281f315d62b4c329862105ba06b410d8ce9091211b44ff87a309162aec53e8b0115f60b9446385af14ea216c29881f11d72086c2e78e7b1cce2cdc29b81f316022bec0628aeb15a62cd422186530c4206b416e8ce9090e2e846ee860b1b6629f46a9898912461cac20d87390a462c0c244846d16ae117c21e844f05ca3d247668f811f523d7c77c87a300b2055c1b78be518022f6c3a98edb0eaa1bb409e41f183e2052c0a987d5040e20ac3a18b15098d07c6240849b1212177c35886b513fa18443fb822103e21f4212fc269029a227c2c587f31582359c66f88ab0d661ad40058ca3152213fc6b7854b1962097c5f283d1079a11b45468ba1031214246ee89af074607746a98ce084d3216c59b8537018a2bac5698b350886194c37987a3091a052c0a987d5040e20ac41781570e862c54134448d85ba06b459b8537018a2bac5698b350886194c5818bad09021ae435886a111f6204c652854b04be2594236857303121bd44d785eb18c509a6652832884bf2cd404a844f035a110c062853716ae20541f7825f04d215bc3bc842b0dee135c24f811f0919194e46d8aed12ca0f441e68573183a18c624585948c432cbc53e874b166e1bcc4938b8d107a3292239c14b02a61884223431f89361fbc4d741f384360c7c0d685970afa2cdc0f9833d98fa03b4355863083e70c7c242877b072a14dc0d6857d05ba2cd41e7844315a62ab419e83bb05ca262c04a856b010a152c1f981f301e6198219ecb3508860f3c329854b13150c7e18f8b2f14fa1d2c0628b37166a0f3c2218aed124e20f455787d30de62e3218fcb2f14fa1d2c55684a68437031429b8b030f462cdc1c2838919a626b4370821b15d62b4c489896515762cbc2458cd710b21d2c6388c6f037a05fc2378b35103222fa10dc38513f104f67b8833d027a0bec10d831f0fe21fe42394be79cde2f9c7604cff8d0e21e42c647e593ea2eb219eca5519a20cf4271448d842212340c783090fc91fbe59785e10fdd33d66468bc282bf093c0af4cf38bda1c0437e4c659b66182c6324ce9918e1422670c11d1792359c6174a238ee2288a66cc1bf035a14dc04f86190a3e04f2384ca5519a20e9c38447539cce39ec2e78752998b21e433788bf0ca20e82660ce6f17cd31f645f83a0989f016424c4c19926a24cc60c8b7a988f2ce453e876f0ee223aa603cc1d07d91cfe59c874b15a6216c53e810f0e7e23aa5eacb0d0bd12ed60c78c7a915f2c0467045c3915e170a469c8a11656234a1e1c66f02a20f0a373ca1f0dce2f5238fccf50e3e33ca1bfc37f0b392e0652a8cd1168d2d0673d8c3f1681234644588d0933339c4741899896d337244008dc69573052c0a689528d3f29f4253468f966a11e434f45a796762b4c3d68b0306f22ae42d38a2f0d1d2d9e56987ad160625745758abc9683173c6154b1d8dea1a6252ccaeb101e2cec320848b115125463d68baf01351dde4f787690eee2cd2471cc9d15d60e6a469cb1d051d214e37a8c7c82db399c35b85f917a905960b6816511e91c267b88f7314aa2494535870890a3336459647f18a6e06b410b478d8a6e1214364444991b61122148c85914fa1e32106c28d0522083236ac85310e61fc436a415b82ba056c42847b9918e2bd23c8c3db0dee27e23bbc68918251d8e314869f1372111a34fc62912a21a7a376c00709c51b260d68c468a73016429c820c8ba72cbc6a888a1198917261c7856c8b2701640c782108a4b178c635445199aa06b467d440f9ade32c21e1c153081d0c5602c81dd00c1057e0b1815e840f04ac2e441fb8a96262a0d7c2fd057e0b3a0b4c60b0755055e3d18b3702ae20ac414815d02d2329404d8b3882d32cec6608157035e05744148ecd166e1bb4184805909ea21e42288a0102d20f0c18a877715ea231c0ee8b390a4a22c457081fb040d114618481af093221e4596853700f613d410e8807105a37746b38ca31ade32c46038c0117b61fd42428829113a173c59a8eb9079e3e045f1877b15ea0f543648e7b03ba399c7a4873916ba354c2918c2b185e1d3476d8bc91de230d420b8e6f1d062f347608ed71dda11445098f5f1ed21d8c6848ef914b23d4c7b28f7b0c06164c2088b670ba61e2c5a08b3f1ee91b967b88f7314aa29ac4714641871e33a20abccc1113a173c7668b371ace1bb46518d6f1962301c005830910b601646858ef91672) (ReplayFast.packedGroup 6 0x97c38b85ef03162e9a12fcb2d166e1c5c45881ad0a6e33a45ce88230d062bcc0c5c6f516e1057e005812f0ef60e5c0d68b3502be062c236415f825e1dec003815f072a0e5c59b8b2d143a2cd4005818d0a6e110c0d6818b0efa02542db87a10db2265c041849f0e2213bc18488fe82bf002c0978b3702be1dec1cb8395049237743208007165a28742e781ad0a6e142428f85131e9239ec7c08fa90436399c59a8f5f1d72227466e8ca3124601645b385ed189e3be418a81570cde359c030830d1aa60dbc3e48c2f043a08a45f2892517920a845fe41f1960221f4366415f80162cd42c38c4a82b72874255413d8da605fc610412f8a6e2cbc42c8007025e236c59b86f3165a2cbc09e87830a3504f6597885919f504be6378cfa81431ff429e4069943a24a2003cb37027a01a40ad87ad04ca04f40ad8b3715c2001c2458698800f002c03481ad000e01643464007966e002c034800702be0b741ca818d018a1b8450e812f01421df2003c25f117a002c0348b37072a063416e80070e4e0f443be4007871e01a409e815b166e1eb446d892912660c5c0058537035a33a430c81bf129e22c457080c503e2211c24d879f013e21b42c18955186212c421e8b0115f6001c1b5425f801601a459b813d035a14dc10d8ce911b6253c4588ae109a60a743cf8b5b145e097a132cbd915d62ba212fcc5108ea0e82003c0070aa5057e0d685370c32147c28981bf05e233620adc00b00d2056c16e8c3a82b7056c3bd806882b701a4005815f0dbd01a609e8b2f04ca122c09e825f165e1d2c42c810f166e1eb413286f50c5214dc53e8ae100d204f412f8b370a6e2cbc3a58859021e29f44588ae1070a0dd463780f1159e056c0bf868f11d501a6134839500162cdc3d6818d0a6e2cbc3a58859021e29f44588ae101e2196447583350c5230743e88aeb063a178c618866b09fe2c04034831884d331bc2ca86d302fe056c131868e84cb1d2c34f425f966e1c9c00584850b0e312a10dc385149107ee4368c7309a5056e22180c5001607140de846d02b617a4216415b966e25742d3413d82b60b740d68b37166a04f445d80c50a6e07ec005815b166a063416e839504360f44546877c8437002c59a821b091217a210dcb350016056c0d681f083f72b7c4c841f3831e24420f8c18b0bd1056e59b8b35027a2bac45d84430a6e07cc59b8b35027a2bac062815b165e1d2c42c810f12a22b4c22185370ca6002c0c681f1072e002c0de846d0bd107c60fd83d311521bd40f8800b031a14dc5978a7d0e9626bc5dc85e30cd907c62398b2f14fa1d2c2f181f1102507ee59b8aeb018a2cbc3a58859021e25445698b35088614dc32986f3001629f42f48337098e0ca42f18665107a1f4a0f9cb8307a20f4c1e68c1d0c6222a20f8c7ef135d056e59b813d15d622ec06283850712334c1c083af07a6307466b88a8827b0f3c657800b966e04f400581f303e22cb429b848502b606b43c68ce90b2e33120adcb37027a002c0f981f1165a056c12f866e83e72bac61841f1966e1c9c22183cf038e2cdc00581f10f1a06b42be833c83e3002c59781f1165e1d2c42c8b37021e10dc4ef41f1954a04c2005cb37166a002c0f98b2d03e222ec648857a83e70e3c22187990b6622ea0e3c8db11ae2e0a005c13d166e002c59681c700162cb459a815b035a1e342cb857d0cde2cdc5968a1d10f21e8c4288a670dfe1aac2c58812838f25442f786831045056e2428b2d0a6e04f4597815b11b60e143378b2f10b22cdc5968a1d10f2214453386ab0d4e33f20adc8590f4631bc1a487591625002e59a8443027a1e8c59b80c503e6086c46d83850016216c228815702b625441e7857d03f6297c5d5400b966e04f459a8443018a07cc10d800b04ca2cdc09e8b35088603140f9821b00160e1446d83cf038e06b42be81fa84cb254433c41c7966e2cd422183cf13fe07cc132813d018a086c46d8a5f165e21643a58a7d0a6e1e8c59b865b038e2bac37987d50f06193412b8141063d099659b813d166a110c06281f30436002c1328b37027a2cd422180c503e6086c1c2800b102e20a446d83cf19f606b42be81fa84cb254433c41fb966a1a7435081fb11ed086e5c18b1307a622ca005c00b027a1e8c46d8397072a086c1bc80c517560c044c3421b8f4604f459b8b2f0f02163452f895080172cdc10d86f90f4604f41bc83090a6e1754403889d1d720e142e78e7b0c1636cc6b3800b0e56399c43c8cdf194635bc6588be518021cc439c852311b607cc7668ef91ebe3e047a4826904362cd43d1813d06f20c2429b85d5072a0e5c22183cf0ad602544c583bb010a09941f942699f522544575878113da354c2458ce119d231943a98edb0eaa3dc47b98c19147623ea132c0f30cc1086e59b813d11b62cbc3c0895114be2cdc09e88db165e216440286f3194a1e0a0f9cb371a1504f65818b37027a0e3c0f98b2d03e22cd4570802d165e086c581813d03e62cb40f88b3513de15ea10dcbd90d3107c643c838f0a6e1e8c59b81f110f21e8c242877717c507c65758ad303e21da42ca860f09160bb455d41f18d121a0434182ed03e107ce1c78b37018a116c2b68b35005a2cbc5918a58827b2cdc09e8b2d04ca04f459688790a6e2c0c3d18b370436236c46a88d904d2236c22186890d022c4c0f98aec84d3)) (q (ReplayFast.packedGroup 6 0x1cfe7338cc70e42367c37980c70816188c3988ddd17b6261475c85231b6605146b38cc30a8e0de43ab875d00d23b0476b838114f2286c7bc871b1eea3d947a9840316d21982395cb69176d1c7e1c7856c8c3b257457583d6830b008c30e8184882719c44338b468373367c6a8840b1b4e2cbc0dc84130e3d1ca643c8a828e3f0f2c1c38d9f19720f2c38bc88f11a5156622d86db0ab1181650d8f790d7e1812018cbc300611a3e6cf8cdf023a369c6d98dbb198e1c840638623165a0eac5a7868f0b3505166cf8cdf023a369c6dd8b2d198e1c5c1e58bb3000a2e6c0a2859a8e33367c44a86bc8e2f04746d38cc71b760f2c5d98b690c491726581845b0b9100c666f8b2d198e2ffc34780308de7031c1b646d99cce39bc74186d887e30e3c37640998a9602644c683f08ddb037422d856c8cb73ae432d46eb8dce1b7e1bc84370c06220443146d98b9e2f3236accc71965113e62f844e8c23367c663854717861842260c4c1065d1b4e6cf8c8d17862ffc447838718351af61d58cb7169d1ae65688b1c8d472f3c351469f949a2cfa34ec10b12791a6e0e48ade8d1f1c7c5fd468d9ea60e9c329836b082224dc1af445988220e9c22c46118f82053c3084297916229f414b46859e9210da335ca5b07e9168e52d85a28cc3367c2018b8b14b5168e1fa8f488a5f18dc49285a287eb3d4c1d38653097a0fd2284c5530a5e142232dcec10c0519660a2871f15210f9e53c845314b62fa43b0836b1e92104425e83e68bd733bc63c45999ebe0de42ff8a7908a61afc2f58be91ee23dcc44f859909da3442329cf5f0ec11906263864d0a7918c67af85988c53054c0a58b3715d6131c32381f717ee2862312c20f0b350d5659982d706a9149e1c285268c433ae43018ec10b9e2f3230dccb9079615a40a28b9a8c23367c5b28bfb0941180e76683791dae0e0421b45eb94f2114c1df8be906d63de41f384108b672bac2d945c395d62ba22d9c94f1579169e66e8ca31ace103a030ca1d00c1100661f840086971d3c5e687570eba3b041b58c1f0695113e615844e8b47296c5f48424885b3b5c60f8c45082e10b2255c5cf1cf6262420587f50e72148c5f28c0117b61d4c3a787571cce30bc6d98b4d186a01a47608c1f14f2286c2128761191a0dac2ce841118aa0d7c300860314b622647bd434b869629e425545998ec21baa144ca1b1ef2180c3a78a5b0eae3d4c1df8f650511160e50b8afc845308a42054539978633b4322452d939e306a104c2090fcd145e00386388a2329546688709168e21dc2cf44159ea61052281cee30d7a3b92277ca1d0d0a17bc31f44d3966e26e428b44d18b9e287a200c5cf18bd0fee1fd8401168912f67af8f791ef63dc47b9889f1eca13b45ca44039d722cd452d86bf1dc63b9452685ff080632ec1ef44b58fb61f7432e432386b6134a09ec10b027908a6482832281eb08a400180f4825f0474482812e8963273c46944258ec210921fac36b07e912ae50d8458891b19d465243a19ea60e82003c0071671101e73d85cf0e710ffe24b832e81eb3b8c7728807080e0ffc07a4475917222d2239ce6717cd11667bc83e6889f1d3443184378eae29e4216c75d143610961b58f7907eb10441f3c60306bd037e77680de877f10943af43a7884a3daa1d1ca130ebd0e865098f6a87033b7477943799db61d421b9c9230e550db6491872886d73ea438c435f9f520f9a1a9c8e3166d0d2611a8be0867b2a6459d431f802633220f8c1f116650c764578b328633047452943158c822cea186c86913390c1e4c58b3485ff1e6c59742f1973e2cd2173c2ff166504fe09f85108287050c30d42cb8cf2288a150c373166509162818b3a82fb09140be41b983721662134ccd51925099628f835284bf09145a1424992b62cda10dc14f06d907ee1df8b408373102c296418b83f61342040c3d10101057e43c866f19e5056e29c849a800f001c59d412f83722f42045c5230e9d01a67338cc08017359c6174007825e001c0058b3715c2122c34c40619106206a005c485025d001e59a812f000e2cb459b84890c1e1e8c3b2800b071e26441c8825e801704bc2428b3709162cd43d18ad30fda2bec58087650c1e1224243800b031a14dc0038b2d143a09940d6806904ca06b40978b350c1e1224243800b031a14dc221848b000e2cb459b88db072e1bdc379846d066a022c030815b00b217bc1948b710a960b9c2db83f5010632fa0adc007166e2cb4411866e80d309f44c88b6107a60cc4025871516b615cc02c8ae3043601a446a818b0e8619fc0ad8ad316022bec59b8b2d143a0164571821b0cfe12d418388e10cde2cdc5718059165a2874596835f11ca2d1c124861482b7056c45e89a709960b2c532815e83172cb41948af30f7e1892034cae3165a28745698069031622dc4d3867f05961d242dc424993461a6a10dc4bd06bd0186005812f090e09941cb82491bba2cdc3d184850eca086c2e78e67035a227473d8ef91f023d247d485371ebe3ae40038cdd1946248c5968a7d1aa60dbc5f2826900b217b40308d67043a30bc5488ba905422f2476683a284d32cdc0038b2d104619ba132cb37000e2cb412fcb2f0a361cfa0c5cb2d143a01a444288bd134e0c1c26582cb02bf0e9c5bd412f825e1dec0af8b37000e2cb409781ad0a6e33a445888db173a) (ReplayFast.packedGroup 6 0x2ce43938b3685df023459c8b3b16fa15ec66a84bc85132ce417883cf195d07fe59d81ff011a2ce420c82f083ff01845568ab1153a023459d8289166e07fc59788690bc61d145978b390cfe29f428c41ff966606d40ff8b7516590a260308b3716762a9c558808d16720d34598424d96721db419788ad05dd07fe5f8887081c3038c070857880c30184046824d166e021c59c815b8c4e2e32043cb370cea3292030c0611676023459c84850b0e312c1784061811a09345988b3715d62cec0d68d0b0f5a14dc57a85151672147c1ca82f1079e1424030858b0fe62cb41dd831102f218ac1058439093e11aa030cb3b011a2cc40ff824d16720bc41e78509166e06b428a839515ea147c28988c71e923e0424285970a6e39ec2e78e67198e1c846b3822917ca0db460087310e722bac6858ef9113a1eb442d84d90df20c440a38531010e2cdc39683c310f22874327815f00c20c040a0815a810f337c2b48bc918ca2d7462f82d31bba30d473780690dce15dc75c8ec1057229e404382fb0d8e1582043c5d503a205e43158087167e3b3476b8f5f051115de5008c9d12da1f2c23c42d3857e0b4c2b0c4390aa5136642d8b2d181619bc26c8bea8a1315842c0880c849b02341268b3b1672106417844d9925a12042dc8b9088330f3c65743698bbe1062126cb311666023459d884d03822cb42848af5118e1fcc59981c10f4e2ce43a48b3715d6193c3f38ad5049a0da426c82cc8a132cc459d8b37011a2bac3d38b39069b2ccc4268b2d0c9e28740e085370b2e15f4284814b02a61f544868ac9069a19cc02c89f28a132cb450e8481175a23ec5e388ad102616e42f686150ce62dda275c8691656234c0a9820689b30ba45e542f1966a18cc17841ff89b202342758b7d165e1ec459b87c503fe2cec2bb838f109113ae04684d916662cdc3e2848b10ba2cc226ccb3b166a13640468b2d1662213442d83b9166e3294275880516fa2cbc59c8ad30e96311a275cb2d071e1ffc67186ec89b32cec046872d166207041c78514897f2cb4327830915aa19543fb44bd96f22cba1c0c60116a90ae65fc838081333b341bc408d81322ce459d848516621dec1dd8537035a236c1cb817919d211ec19a808d195e2cd456888b11402314425e408d9676026415c8b31035a0eec0bc8335090a1dec1cb847b1892147c59c853719d20e5446d84bf16761214674856b18f202343db886d0b0a160459b8b7f09b2342c3db8b3b0c56082c21c849f0a120aa423544d9965a0a8c3278a1d02be2f744098ad90d522eb225fcb35116228046288ad10979096e12d8c36897b2cd44588c9d10a511ae5da87e6882b0b5c5f68786881b200444b404f809e2cc2178cb35193a0bc2105c0d704150f8e66f8b2d1b3e331c30d8cb90e560f2a0cdc6ff033502f610e87110562024c037806b0179013e10e804f042105960a7816516b10ae604c8b33167610340da80e105722cc2167cb2d142e1f2215cc3bb02f106ee5998b3103762e8a155c8cb1661083e1c38716832722b415588f481332ce45978099052e2cd204ccb3b08ca02620a2c1931421026659d83cf165e026442f8b3914fa178c3db814510f21eac63c886d166e16843bb414581322cdc59c82b91a163be46a8868f165e0a5c75c87531b662cb45988145167614dc2428b371a16189c1e78c790b0a160406e81c10602189421c8af5059e29cc07f89af09ea063c0c4805908d605e41658b52828b37740a280691d823b3476b838114f23d242e78e67198e1c846cf86f3018e102c3118731130a39ec5ae8c5f06f21d5c6b3854719be3e047af873f14363dc47b98c8d113e194c25e84ed14da13ac29886610e360f8c107841485732cb459d83cf165e217c53e85e3071e0ee422d878516be25bc2a481a10d82064c19788ad09fd026659c8b2f0572026459d42b9852e2cd204cc46516662cc40e087990f022ce45978a7d0bc62cdc23a8aeb143a193c25f8f4901323be46638ddf0f0225143cc8cdd03720ae40348b2f16720a5c75c8ec11d9a2cdc6b3859b07be17fc6cf8e670e421bcc0638d510816188c3988bdb130a39bc62e8ccb0dce0de43ab8b31166607040708f5f1dae0e0453c86bf1ea60e9c3298f8102f218c4302817d0e0112fe25f8ac916ee230c2f784d90b421da41b3470197ea11322cdcd9f1aa236cc2cd8b2f18ee17c215ccb31166607041c78514813327d43c083cf0ad62ccc59c8b2f14fa178c598829711ae0ae449784f10382026459b861d0efa1c023ccca9316611e0659d8b2d15262cc2302ced7070230f4302477d95f22bfc4e684128eef291c50e864f02be1da625d83fe8ec719bc42f8b8485a30b4459940d5966603544654475966e28744b084748973331c25c475f95262cea314c27b050609d21ffcaeb098e18a41ff4759923e2a52380c67119f112e60dc8a4b1b3e331c6a8840b1b4e2cbc65c84b902a6234a2e9c53902a6223c2e98bfe8c4b236c3ec45d39aa2331c2e986248973367c6638d510816369c59781b91a0a32e2151c66f05451066380875487ef1c044ca42a390f2194204ccb350a9602641fb84b908320a8a3aac5ed14511d460e08cd51505066e0cd86c28e571cac2b445399aa2331c2a38d9f0816369c6dd8b2f19be00c45518b2b11a62ef4010853917fd00c666385471b3e102c6d38dbb0061))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc40c980dd06022b9416b8b3700b60b44030805b03262cc40f58297166a075c66f8d67198e35442a38319166e09346d98dbb1d72173c73d8e670e4208a45f2836d0ba21cc439c85231d9a3be4347875301323e047a482cb1ebe10dc59885371d9a2cdc0e08f71113e1b4c64580690a623b040a342d1891a056a166cd9f19be359c2e98b308597359c598886305723b8c7728ec1139e14e4034424d966220e458c8059052e2cd453e885f0bc61ef45468625059609343ec41d796621eac59b862709fa287406e830115ca070453e885f0bc614dc0eb8b310f56037453e885f0bc620e458c8125049a15b20ebc58b10f22bac327815f06ce0ffc0a084bb03ae26ba126c7bd151a1bdc19b8349098e210445941eb87e2325a0c9c05b165a1eac3378a7d0bc62cdc15f8a1d0c4e13f40c98b3716620bf40e08b2d189e016c50e866f06b9064e2c5887915d6193c42881eb054607d40a8819318d625940948a0715d9069e28d815a80b7016c59b40ed980a2af206fc3cd0719016e59d8ecd1bbe399c663872100b6367c379841b018e03b46a8840b0c462f6c4c28b2f16720a5c75c8523049a27d42f18a7d11ae0b54278892f142a173c030895d01be2ce40768b2f14fa093446b8c8912160b3459840df9cf62cc43a98a9301322cb466e8943128a2d2c25c8f8115f22bfc03484131d820c9466882b91dae123c622845305a236cc1ce861d1ebe359c4e581a704f2037a168cb331096099c21487d8859b2ccc54981c1164e2dda12cc2590b9e2e92126cb33049a03741558b3a858b173c615424d80c22cdc6ef8cc700b603b46a88b2f16722cb466e8943128a12e459d8297166a3ae45988d671d9a3e046ef87211b3e031c6a8840b0c462f6c7338e6f18ba1bcc20d89851996330c04c8ef9165e3d7c1268f5f1f022ccc0e082d11df2377c1c7885d164e3d2413381ef0ace15b42cd82db0606115435b84e30dbd09360348ec105723b5c2cc83e707be3b8c7728a4d096217c20ffcb3515a218320e6ca970ef5059659a8a01129e2b4445885410f9e059423c405f85723b5c02f40ed96662cc40d48b3b06aa14dc54b80ed0b29069e5f4842482a3258462d84c6828f3b5c1f341059d7239bc661814681c73b043b58068811b254c2988bcd1d82218c76b8a7908a6168a02ecb3512ae1f1a02dc05d13ea018459c8b331662070c59b88d71212016c02e8b3900c22cdc46b895d16662cc40e189f515a619dc3d38aeb09062af459d848b14622f6457c8aff0a6e33a42ec867b11f224c457b8429097e0b1202dcb3b165e178c53e82d5011a016c49d408d965e29f43a585e310d2257459981c315a61e9c57582071576168424583090fb210a4162405b96762cc457b8b491666099c02d405f94f20fd202ecb39011a05440ff8b3316620bf40e18b49059a016e0718b3110ba0bf459d8b190a6e23fc30c805f034e041407f805b07d6118c02e41a78a6e07540e6850d0b2228ca076c1a7146502366ef8e670c16331c3908db306e6106c03087a703fe3be47a48b3916662cc46b3822917ca30045ed898503860b4c73d85cf16ba317c59b8aeb0c4e09345178b3b1f023d7c42686250a6e2cb466e86d519d2251428d8a1d0b8a2d3437a808d05ce30d42ec892500d203b450f865a849b018459b8aeb16720b4c2e78ddf1cce182c66387211b660dcc20d8b311ace08a45f28c0117b6261473d8b5d18be2ccc0e187a71df23d242e18eb91f022bdc3a98b2d19ba1b544a28a1d169a30d40348ec1049a19cc04682e7124a3d7c30142e787ee2cb2169cb33166207fc42e41c3838606a425e428998560d2a133cb33152e212a0ffc1ff16762ccc5988a97109509667a48b391d860ae476b8a7907ea296c3bf838083ff2cec2458b33166e07fc54b80610f4e170c75c8b3b049a2cb44268b30849b25146ef8e671b66331c390860b06e6106c2e78e7b0e72148c0308aeb16721e9c7c08b3b1df23d245998b311ace21340e085a70daa33745bb8ac917ca2d342f687d51802319461a89250ea601a404c8ec11ebe0ae421b41ff80c21e9c2458b3915a62bac55d872716762ccc1f88a9716760e3c4b189610ae21b845988b2d0f4e2cec59981c10a7e07bc564850506ce1c2c100859303aa12f20a8c7cd05ce2cbc1ac84bc828f3a0c310408d8c5a1bfc3ea8a090d85021e3d8826080c32cc40468b3903fe216c59d8451166e1c9c0a3874902a2053403087a315a615f45568aa70512021c33f82670b16056c12c87e707762cb424f820b02f1051e0468b3b028e2cdc59c8727079e32ba0e8c3c30d89051e03082f1079e2cdc59d848515d6023459c8ad30a120bec1778f8103fe1e8c42d8cc70e422cc46b3845115ea1ee429b82290a2a165c1ca84d906222c0c5568ca502b615dc3138ef9113a144c28f86f905a63ae40a385311bba07447a485cf1cf6399c6d98cc70e420234305837317ca300439887390a462f6c3a980990eae07fc3d1806110561e0c3ea8d53049a151c0af8bc919be30d42ce806907be3b041c082b91ea629e41d38631089a3b342ff41d189ca0c240ab81d1162a18ac1948439176a1b8a17dc08d03fe1e8c030882f166e0bc41e78b3b15d61f5424085090cfa19cc3378b2d08722ce441e84bd10b62cc42288af50f7214dc2cb851f062223ec63d88a7031e1b8c4c042f1811a) (q (ReplayFast.packedGroup 6 0x201c3a6830b00c220e405e88ff037e3be47c08f490ea6218c21b8f711ee613a45018bd5170506be0eb8c3505ee377415f8958830f253c043822282d32f6c632863b1bb9035e0a38b2f1662018402d8d53198e359c2a3889d08162f243908be50ba2013c73d8e6706da1cc42e7873900be3d247c086f90a6e06b47668b371df21c645ae8c5f01ae00c4737806909a21bac0eb889f1d722b44458894f0afe237435c8481059100c65978b31113a331c6a9840b1ace151c5e48cf10062377431d8db281af2cdc57587b716623b3459788790c9e057c0a089af043a201c5d4874d086e218c3a98eb915a216cc13040bd966214dc0d683d108da2a340c3861880bf018402d8b37009e2cb441185ef1f020a8c0af8925128a33740a38ef9198e3d2405e86f50a363d7c02f40bd966e051c5978b31035a14dc0278b2d00b6208c481805900c21edc575864f10f20504108821d100e3d247c082a302be24944a28cc71aa622742058d670a8e2f245e28cdd1df23d7c73d8e670e42354c2058be506da2cbc598889d1ace151c5e485d10e62173c39c8ecd166e017c2e181691d722d74227405f9cf6399c3908d5308162f941b68b2f166222746b385471792174439885cf0e723b3459b8719157e2d74737806918be1baa027c147165e2cc459b805b00c20e3c5ec81d5028e2cbc06d8e67198e051c6a98d67165e2cc444e8b2d128a016c06b885b1b3e337420f8e6f0e42102c5f285471792174438c8c5d06da1cc44c28ccb10ca215c030838f17b206b429f8ecd166e3be47a487b715d621e432786550282013c05e8b3715d61edc7a48e671b3e337420f8e6f0e42102c5f285471792174438c8c5d06da1cc44c28ccb1d9a207440f85c11bba3e0475c85f119861adc04c8ec10eae017a05ecf8103d62cb443c8aeb0f6e216c1748b31071e2f6429f81ad104a0afc0d78835017907ae6ee83e10be22c0435b8b811ebe1baa0eacb3515a21a6205ec71f0b16276c61386e113260d8c2c988510b72001405e405f9dae017c52d88231206201a06bc147165e036c0a38b2f01ae016c59681d5165a2cc41c78bd9035a14fc5b08b37057e1c7c37081af0f6e2bac2fa864f10f2264c428858b16022bec32a895f0fd20ed438185b91536298412e41d590f213ca0d7cb310a7e06b40d7891503aa091206bc147165e2cc41c7853f03d6116c06b41eb828e2cbc598806100b62cdc0f581ad0a7e3be45988b2d00b61edc59b88790c9e2bac0a08b2f009e2cc4596806100b61edc7a48cc71aa6337444e8ddd1ace25143b5872108162f942a38bc90ba22f6c7338e6f18ba0db4398898519960b1c1308eb91986026459b88790c9e195457d8f8103e23b3467985111522218c0f9408d9d723b3459b808d0c4107ce7af843683d70e3c5ec82bf07e2210441b882d0e3e2cb4370841512b20d9c31f8ccd175e08020e9cb310f7a2c340d686f7048a14ec0f3841c82b72a343ec40db88b60e3c29a80d78ada2a8406b80db1519051e0f5815b166222740d68537166e331c3908d6704522f941b68e67028e377420d85e31df2016c03085cf052e189c59a8eb9059639ec39c852303a636cc675824d0f6e2f6c3a98b5d1f023d24169874b0136055c33a8679107a1a440f9829085a73ae46ee80611b3e369c6dd83e31ebe075a0abc74b0f6e189c598885f0bc632943c1829109e608840ab89af03bb1dd458d409b8f6e2ebc4e4809a83a72cc40d68537061620e447f81dd03a61de42368619090e2a343158c0e85970a5c59a8b3114fa178c16a424d8f6e1eac165415b966e016c126815b0cea3292126c2971d7201846b38cc71aa2151c0f58721166208a45f2836d1cce051c6ee841b1df2367c3118bdb130a148c17782971d72331c3908b311ace08a45f2836d1cce051c6ee841b1b3e188c5ed89850a462cd4030805b166e189c0f585371d9a3be43d584fd1ebe3e04165818d049a1d4c04c815f10f21d444d48ba915220b4a177ccdf097239bc6618c5d05de0a5c59a8b3114fa178c16a42ef9f023d7c14742db837a2b7a09acb3106161ef409a809c851f3ae47a481d682df3ae46638a5b07023b8c7728a4d0cb20f7c0b7828f09410b5622d838f0ada035c06d8a8d159a0f3406f8b5f151d0b4e431868485972cdc50e866f10be162c0af88790c9e15441ff424d871e2cc409a89a510721d442368558811b3dc47b9889f167e13b419c808c83d7331c3908b311ace08a45f2836d1cce051c6ee841b165a251436a8cdd169a17445ed898500b62cdc77c8061052e3ae42918f81049a22747a481eb05962cb43378b370c4e217c0c942cb852e3ae47338e7b0ea62d747af81d6849b018402d8147165a19bc59b86270f5613f47c08cc70e422cc46b3822917ca0db47338ddd0836251436a8cdd169a17445ed8985052e3ae429185371d9a29f42f18ef91ebe069c25c8cc301320934596866f10be064a126c0691d820ae476b8a7908a6057c151882315d621e432780590ea20504108852f0e8e1e4a0f5c66f1bba217c678887915a61d2c6528c4709e5075e04c87571d9a2cdc7338e6f00d23b0415c8ed703ae29e400d86eb17ea168a0bbcb31035a217c3b7874102ee179411088fe83af0ae453c8ecd1dae02643ab8b370dd61a7c2d14193966e2cb450e882315d621e4327891f09e619744b18782828f) (ReplayFast.packedGroup 6 0xdda082cc091675035e0b68d0b16762cc401880d70f162ce42428105166214dc06b848500621e2c123816d16720f3c19e8aa10e3a21ac0008b2f118e178c42f854912de26d43a08981190621e45968b83140e13fc36081a10289041659a82970ef62cba06bcb3b02da064c598816f167206b429b80d71d72367c66387211ace08a46d381051bba22740cd8d530a8e33c4063862317b61d4c2e78e7b0de6399c20d873916ba317c0b240db846a051c06d419b8326173c73d8cc70e42367c3798e67020a377420d8739018e05b45988d670452188c5ed8b5d18be2ce40b781ad0a6e035c59a8eb90ea60a2444e8da703a636cc7a48dbb03ae189c575829111b6066a0ebc3e31f023be47af81d6851305b40c98b3102de22742e78e7b198e1c846cf86f31cce04146ee841b0e72031c6b382290c462f6c5ae8c5f1b4e2ce459686d50cde33c44118e6f00d217bc373816902c905be0b68b39165e00c459d8aeb02de236c1cb83950b6e066c7af82c282df05b40c98b31020a2cbc14485cf1cf6331c3908d9f0de6399c6ee841b0e72031c6b382290c462f6c5ae8c5f16720a5c75c8d510a8e0b1404c86271f023be41488cdf097201a476082b914f2114c7668ed702de0fd47a4419b94fa217c2f18031048619bc43c815f03362f7440942c3820a37746b38cc71aa2151c66f84b91672064c5978e671b3e2cc439082291cf6031c3118bdb16ba0a5c75c82c51f02064c2e78e7b198e1c846cf86f31cce04146ee841b0e72031c59882290c462f6c5ae8c5f1df22ce41474291967614dc43c8a830f0631bc19a8a8d10720932144ce67020a37746cf81931662331c3908d67045239ec063862317b62d745978b39052e3ae46a88547058a173c379841b0e72317c66e84b902c9064e598816d16721514144819316750a2659a8b3b13de035a0c9c105166200c459c816d0326151405e828596622bac1218b2d167619bc43c864f143a0e3c0d6882318fe0a14485891917ba302c4568b6111f5064e3138b2f0bc6217c53e8b3b071e213c16a819281b72cec0d6877b0a76036c12240ab9402253c56888b1015603b433a85c684bb3d2414441659df23e047af828e820b399c0188233198e1c846cf86f3018e05b459c81651662359c11486230e6236cc6d38dbb0e6a08f411f8b3b0dee3e04121824105820af40f38e7b15d63be429b82450fb2035c7a48487151a3ae44e280510a4635441c18f5f031e13144ed8f71059a1a3c08241e795d62cb433789db1046063c02c84cd0705059611982bd047e0b0411e82c30482090c0b28adb166a079c030416595d62cb4337887913b62cc459d888b0fd6283429f848b06c62d8438f816483cf122c5f140ed81da2ada0b6c031166608cc11f823d1672090c598816d16762a4c59d86f7165a19c446b8b3b038214dc3ec8a9716c22c1c43882cf0fc905b67338ddf198e1c846cf80c71662359c114862317b605b473d8b5d0de6106c4c285cf18be00c459982331b66369c6dd8b3b15262cb466e86d5128a19145d9806909a2026459d8a93165a28740188b33047a08fc37b81c11f02090473d8ef91bbe399c3ec8f49152e2a343ab8b070096230c5de8b651d9a09620b6cb3100622ccc1208aeb1672090c42e848b02da2cd44a78ad1157505b65988b3b15262cb466387211b3e1bcc7338ddf0836031c6b382290c462f6c4c28031166608cc6d98da71b76251436a8cdd0c8a2ecc7378c5d199608fc11e82411e92070442e8f8111163be459c8243164e088c2438b2f0b362344766829702da17e41bc8f5f011907365968b3b0382073412287d9151a2c1c0f389470d29088e59d81c10a7e141442e8b2d039a2a3438f8b0714ee1b841b3870b03b2164a108cba9167e2ae41c385fc806300c459d41f38e9a10b202dcd0b166d00c602d80311a162cda018c031167107c65988b37005a253c5758261044507ae1808ae483ab2b2c53d830e835f0efc7c0836b1e923d4c22c40d79162018406b816991ba1ae2027c06909a2075c41f804e828f2c343de86f681b71ef40c6830b151a107402881d90fe102f61c7853501b62a8459a848b00c32b4434c404f80d213447338e6f1d9a2cdc37581d71ee23dcc44f8eb914da22c44a7857f0a560cba018c06100b62cdc02786750cf23e0435c8b350772399c6638721028e354c2058be5165e2cc444e8d670a8e2f242e881f91bba2f6c73d8b5d06da1cc44c28eb90a461d4c3378b2d1df202f40188c351e923d7c0eb403180c2016c0a38b2f009e19d433c866f165a331c3908d5308162f94598889d1ace151c5e485d103f237745ed8b370d722cd41dc8eb90ea6399c1b68731130a148c7668379017a36cc7c08e7b19be3be401886d90c223b0415c8a7908a6096205ecb370d7202f459a404f828e2cbc59881ad166e016c030804f166a280456888b1096e14dc34c86b901af122c6748c50809f3d7c02740bd966214dc0d6830b10722c343de80bd0bd2017e5468594809f051c5978b3100c2016c6a98cc71ace151c44e840b17921c845f285d1009e39ec733836d0e62173c39c805f1e923e0459b8aeb1df2035c0b48b5d18be061c75c8753035e3b3402785cf1cf6399c6638721028e354c2058be506da2cbc598889d1ace151c5e485d10e621ce402f80d702d22d7462f8b370df206b429b818d1352))) (q (q (ReplayFast.packedGroup 6 0x2cd4599803106f610fc08680dd01b20f341e881ba821b00c459b8b33166a2cec06d837b0a6a1a6c4d580d5166207042b3830901c5041616f89c304f1038e596875919cd035e59b80d7129e2ccc0188b3915a22cc459d83851952260a06bcb3b1666035c06e82aa81c32bac3d380ec81b70ccc06f40d7966a2cc40188b3b070a2ccc59b8b2d143a07043ec8ca9152e159c184870b0bde035c06ac96501a9035e23a811881ab257423340bd825e2cc2055c4870fb1026e597874b10d631c4495893c80d300c402d8b3080bf12240c4823d1871016e5998b3b03820fb406a404f866e1a743bc40339cf61002018c03100d208e459d8b3701ae016c59b80d7006600c41218b39009e3ae44e9829704c202aa027c04f01ae00cc5988b3900622cdc03480db00bd013e0188069009e0e5c1ca85b680b71c9c59c404f80b6173c73d8e67198e1c845988d6704522f941b6803101ae00cc59b80691672017c44e86d51792174439887390a462cb428d894519ba216c2288ad3009e1d2444f8f491f0214dc7af8d0b1df214ec5b082330b6e37741988bdb11d61d4c0bb86031aa6038a027cb31006201a40278b3b0066093c12880d710b605e42288b38809f2cdc06b804f0e4e2ce2027c04f166e00cc03480d700622ce402fcb3b166214dc42d81a708a22cb411b823510721bdc02f404f96622cec0d6853700d200c402788db16c22f6408280db1659013e733805b1cf6331c3908b311ace08a45f2889d0062035c0198b3700d2026c05e8d530a8e2f242e88b3901c237745ed8b5d04c23ae42e7836d0e621ce42918f491a163be47c08b3b1ebe036c5968cdd128a1dac027410581ae2ce45698b37006619bc28d890f0e862dc417188e103a103860348233006102f65988b39167629f405e848b118a036c2f18627165a18f428d81771056043205ecb3116761dec1cb83950b6d026e06b8b31166e2ce45698b3b00d200c412187ed17b20e5c1ca85b680d32cec01880d7006601a459b8b3916620b442ad878b0ef501a602d85cf1cf6399c06b860b198e1c846d983731662359c1148be519d61cc439c809b1aa6151c597889d179231945ae8c5f01c2377461a80bd166e00cc7c086790cea016c0348e671cde1b9c6858ef916721ae47af828e817b399c02d8e7b198e1c845988d6704522f9467580d70136354c2a38b2f113a2f246328b5d01c2377461a80691cde1b9c0198b3715d6061c75c8ec10572173c3058db306e61cc439c8c5f0132342c77c8a7908a63e0418e8b391e920754346838107be02f47af8602817b2cdc01980d714aa02f466f83c302be2492070cb3b166e00c4121803305822cc415e81e701362cbc598823d047e059204dc09b01ae2cdc01982d11671026e59c8b31166e035c019885b0062090c3138b3b08a21d2c04d874b10b62cc459d84510c4e090c15e81f903ce32943c1830d04422cc429b84f5135e01640ee409b8136093459680e10cea19e441e8691061a063c1108537135d03860198b3b16622cdc06b853710b62cc459d84510c4e055c6528b2d0f061ca2019cb330062090401940bd9b66331c6688c8d06fd00ce06b8033017a2cbc1c58b2d0f6219cc59888cb167502f60198b3701ae00c412185c316762cc45ec8b3300620e541cb8888806700cc3af8b30810f1bdc0ad403396762ccc01882331672021c5978d511bbe2cb459b8ecd1f02193c57580331df2016c75c8cc70e4233745968945166204bc5f28ceb17b61d4c06b8d670daa2d3461a80691d820ae42e78e7b1cce36cc305837308361ce4291809914f2114c3a58ad30062090c12c80e11762293445084ea810f2ce47668f81166e035c5968031048602f40438ef9149a2cdc7718ee5139e306c02d8eb91bbe331c3908cdd165a2514598812f17ca33ac5ed80d71ace1b545a68c3500d2173c73d8e671b66182c1b9841b0e72148c7378b5d1e923d7c37540e181ae016c66e8cc7165a25146b38f491ebe12aa019cb2f14fa035c43485e30062090c4fa88d70ce2172c1048032810f016c75c8ddf198e1c8466e8b2d128a2cdc598812f17ca33ac5ed875301ae359c36a8b4d186a01a476082b90b9e39ec7338db30c160dcc20d87390a460264018824301ae016c59680bd1df229e47c08b31143a2ccc7a484170cd618041ef8087047a08fc37b81cc817b2b4c5998b3103822bac28d848314620b5c5ec84ef08521292043cb2f166222746b38d531bbe0a842fb405b810e016c59780bd167600b459840bd817a00c41208b32817b016c06b8b3b03e2035c018824300b62cdc2e1848b166221745994087810e0414018408780b62cdc06b80bd13a600c41218b390e4e02ac59d83b9010d02f659d80bd1662016c06b803104860e3c5ec85c3166d02f602d8b33166206a429f803104aa094c31a8a0101c215e428281b30259016e59d80bd1672016c06b84bd19aa15ea05ecb7d00b72ce405e805b017a2ccc59b80d715a600c41218b3110ba122c5758482817b2cc405e8031071e2cd41218b33152608cc11f816d04462cda05ec0d702de2cdc29f8031017a0a120b7c2d1166d05b606b8b2f10d21d2c29f8b3303860e3c5b08a93165a00c41198ad3166a090c593885d0e3e2c1c2458b370dc221c446288c3040d059629b86f70a7627141b840d781ae2cda0a3ccf1113a06e20a2c8b115a2) (ReplayFast.packedGroup 6 0x6ce3138b388353017459980071661055e4ae8156834f1b8450a89ac830f228c2e783050ea6218c0c341a1967228b4479416d9576120c0abc9651029017602e8b30810307240e580d11322020437b412b81f22d12070c64f15d621ba06ec1571ebe2262059cc2f0285017659d81c1000e02cc06883c1153e08f437b8b3b166a070429b87d916c22ce42458a8d11620cc45b8805c81672cec0e0800701660e541cb85cc81672ce405980d1167614dc28b88150f5e0f4c0b68b3681672cdc28b8b3901c227a44ae81a1165a2bac53f8b390a2e001c0688b3b077a06845968aeb0c9e03741ca839711ce0c2456a80b3025503764ae80dd09161f62070c95d01c1048609086d082db122c06e410582da04120d0cb3b000e0704464419b8b9e3ae45e0840281bb2bac06e4193844a0caa0c3ca79177e3b5c52d8453030b2fa43b0814708220d7c0ab8f49113105fe1e58c75028505de53c816f943601220a1cd0319ee326c5d9403f90c60ae4304803e821b04344bd8142807f3ae45df4033807e00c459d83850066121459885370f5d00fe0188b3b070a00cc01f8b2d166621e46728b2f0f1a2cc20b6c9c105bd007e00d801f03090596006831e82b72cc4651840e82af3dec64340499ef2321a022c0490089051e7c0836a828b317c1bc41438e760de2097c52306f104b662f874c821b1cec3a740e38bf63b0a06cc2e905b21b2a06bc3ff166d03560a28b388167160c596409b99fe2cca04cc2a3165902362a1831080d3048c0a1405b8636101a01fcb31006600fc0188b3b154a0f540d68cd503822cbc5998b0314ad012e67a8210807f2cc459d803100660f540e2853710c2121401f838508f60e64285403f966a2cdc59d803100660f540d681c116662cbc42f8cd513e219f44a5821b1672177401f8747172500fe2608b3480673d7c0188b37009601a459c803f16062fbc5808afb1df22cec7c08385166229247a48b2f1aa2016c596866f011a2bac43c864f0ea2195466b80611d7200cc59b804b00622cc401f8b3b00b62cb4581838514922cbc43c87510a6e2b7c3278aeb011a19bc5f78099057e03542b6846f192a015458c4099965a21e4337885f09e61dbc3b884c701c500ce50e88230a2201642f78033057e035458c895e806739ec596866f128a337442f8cc70e42367c0638b311ace08a43118b391bba13cc086831b17b61dbc399803303f6131c30185731d822b144cc82df09410236025805b165a19bc59c8b37166a208c2f7816880b7012c01f803116062cec1c28b3100b610fc5c183d1079a307412283ad0131016e025803116760e145988a49165e217c29b8b39166e2cd4568894f13f62bac0b4806111ba016c33c85d70ee2122c2ee83430a9225ac238832f14861a8a01fc03f16722cd45688b370096253c059403f96762cdc0258b39116600c41c2803f087e22ec4b28b82807f2ce40258b37165a00fc04d8b2e807f2cdc0468b2d009625146b386d519ba01a46cf8b31198e1c841148da7018e188c73d80310de62ce47af889d0e32108420380d71aa600fc55f8033187e03646ee85f11ce23a0c59688b31176057c4a78f811df22a445d48eb9148a097206cc2bf01aa22ca06bc04b165a2ce404d8b36817b189c140408d80961edc01883851672012c59b808d165e02f40258b3901362cda05ecb2d08b622cc5d7896110aa28fa04dc8b3175e25845cb408d8062084c59840699672012c3d6885b00d22cd456b863300622cec1c28b3114922cbc3a58b37129e27ec29b808d00622cc45248b2f00962cdc3b88168811b02342458a2d145e31c404d8981047605fc1ee8263065d02363d685c280d300c4046806900962cdc59d8385087e2e0c1e883cd12ca2cc460e8b3919ae2bac454409991262cea046cb3b00961eb459b803116061d941c2808d0fb22cc2046cb3b12722cc429b886a80d32ce459b8b2d00962cec43c8aeb0a3619bc42d87ad00622b4c02d808d166e012c5698b2d15d6216c018887500d22cec1c282bf01aa15cc6548b3080d32cbc59a874b129e18cc3b18068811b13943c18b31165e14dc489406993f6111a02dc961145a15ca025c04b16762cc45998031038214dc1ba848700d1012e0258b2f006221d4599404b96622cec0258b33046600c40e0853704ce0dd2025c04b025e2ce2025c05b1cf6377c59b8b2d128a00c45998b3516762cc459c81c10a6e0dd466b812d021a331c6b38cdd01b2166c7388e83017a1c845f28ceb06da2f6c21084071d72148c5a0809907da3d247c08f5f070a2a5c0258b3700b62cc45998b3b0382035c018853706ea2a5c2b38303070a0dc459a82f50a062cb450e830911863d246638cdd128a02f43908be519d60db46ef8bdb0842101c75c85231672335c096810d168239ec6b380d90b3626647608f811ebe27a416789251d9a07ca025cef908de012c046412f966e253c5988aeb166600c45688b3b0382335c55d87bb04862ccc5988b3b038200c429b8375165a1ed44a7864f15d628741c28b61152e209c5bb8b05118617bc378893d0e8e21ba096caeb01ba2a5c06a40d9966621d4018405b96722cdc06c8aeb166600c41bd8b311952253c02d8ad115762cec3d48a970382209c071410d9b3e2cc466387211ace08a46d38cdd0daa051a02dcb3b06fa2ccc3d4848700b503763d388a481b3)) (q (ReplayFast.packedGroup 6 0x128c25d40ad82ba003c056415d838200cc05680170b9902b60e080ad006635e406886f70ace080c3d740ad8066004c056414980660754066c0cd166104f658880f30e0904ce120824303ce03b2094c0f3060d03360668b3a81bf253c59040cd913a2cbc5958d7b1af22ee406f8033166e03342458129047a08fc37b87d8825325c40ee80d1166e0b640e08a9f15ca1edc1848301165a28743278a47040a1eac06b40cd80da2cd406881c1019a055c4b18961072e0e540eb86630f062cb409440df8066037c4a78b3681bf227459781dd165635ec6bc8bb901be0e5c1ca866316422cb206fc0d100da033424587d881b32cdc0998496819b077455b807f077902d629d8b30815f154c24840ad801a00540664093966a024c20483f281532cb459b864f181a1ecc1cd40a58fc2112447a40a3993a07fa02fc05f167501c659b864f07ae2acc32f406d9676017a035caf502f2231c4f3877880bf2cdc02f80a9165a17b40a7814d143a01ac0e08b3080d700cc06880a9165a1cbc583819c80bf2ce459880d900d62cd4019805d0152034416c8b3103820904572897111b60e5c1c2813114022cbc02f8071015a02bc15b81fd014a097c37b8089190a09dc03680a2815b236c0358b35070a04c459788b1140200cc02e8b3112e202a459686390cde034416c81c1160e19441208ae505ea01c44678481125a0cec05781fd04be1bdc0448c85016a02b206cc1c10a29017e02f847a816b01b413b40af89522cba056c089182a09dc2b1840d056901c61c2806b006602a459888db166a04c459781c1165a18e433780d1160e28040b186f7190a127c2cf86ab18b22bd2035c03301522cb406882d916620704583863904822b9418182f5016a01c4056803300ba02a4596863901a20b640e08b07072a0d941208443106215ac1e7873d0dee32140dd806b007a001405740ad965e02b40574071870a0e5446d803300ba0b641b280950482308c22188310ad60f3c06880a9060e18bc1fc8a01116204c45978c6104ca1cf437b81bb007607840e78607065601c449a80d8816b00cc0548b2d01a22cc40e086390cde2c4c25980b481b315341fd40b5806603441e788ed0dc2090416c88d70eb627ac0ab8b36815f00cc02e824105b202a459683cf184632bc2068b370f6e309a056c15302aa236c1c28524815300cc59d8a5f1661029e09d8bd719de2032048cd0303a101fe0f383c480f714d456f407983ce1c4a02bcad112ae2a1200fc09116d9006e598800700362cea003c0070065006e019853f003e2c0c00d8b2d00ae025403d856b00fe01e433e407f82fa15ac59782e502ce199c0d68c150ab61b7203dc01f167222ec59b40798f6e246c02ac07900f60d6406c401f9676007c00d8b2d0f6e079c1c7807f166e006c596801f0f6e079c02a803280ff00c44b3843312ca03b459c4055954a0e3c22d80c5147e03b459c401f80362cb459d85c9018a00ca00dc8790f6e00cc03f82e905ca0b6459780a7015a21e4019807f16760e3c2a2801b0022005c243899110d60aea00dc0ad0f6e21e4019807f16760e3c0b28b39166e193c2218b6305ca0ba402a81830a8a006c19d81e7159a3074261860f151a2d84176856d14ee1b840218347107a19944b7810b044e007c0b58c290349029e05489410d0211d43c1407f83ce1edc02a80ad0066001c04a81d300fe2cec1c78165014e21e459b864f166e00cc59d838f02ca02bc5978443000e02540c18545184e0ab405a8b3b071e05940578007012a151424584870c1e05b460e82ed0ada16f45b086e1192a09b40fb8497107a208409e40b597c60e4c56681bd13220d6c06f83cd0d12133c2a5890709da0e7c64a85bd155626ca053cb3b071e00cc003809505320a1c13982750b7a029c05a848b0c1e05b205ac54506462b32057cb3b07222a3418a407f8066001c04a805503a602b43db81e7015e259403f88351672122c1458a2f16762174579814915022cdc667815d104501fe0198007012a025c03f8077015a110c3db805503a602bc4b281e7091617041f780b50f420bb203fc0550066001c04a8097050e01fc1cf87b710f215140e980af015a060c267835b166e309c15681a502c21e8417641d38a9e155c04b40af83ce03b459c40ad8066001c04a81830a8a21e43db81e716061a1c05480ad12ba2cda056cb51117a02b41cf8b390ad603b2056cbbb099e122c55b40a985d20b64366407f812202a202ac1e700aa22f459b807f12ba2d4203fc05506b600cc59d838f00fe0594566407f8066079c45e835b166e193c03f848b0c1e1214176896880ff00cc5818b3b071e0594566860f0ada0bb426d40558066001c04a81830a8a1edc0f384c90996122c27084e7015a2c0c59d84430c1e12141c781d3090e32044c885e702da059460e80550b7a01fc1cf80af0e1d02b605680a7091602543db81e7106a0e7c13882e905ca0b643ef8941165e1dc43b78ca683cf2bac59b41dd95d62cda0ebc5cd166502a6054826c83ab2c0c33441d38a6e12244d841d19b3e0eac10786bc839b39ec0c341c9967600cc40a860f0ef5026e5998b030135070e1b9836d0c16367c06341879cce1ce40c341bb85b200346168089093e32f20d1c0a7034506e659a8443060d064e04a82eb0aea09ca095c22d0325001e02e80071665041e08081070255) (ReplayFast.packedGroup 6 0xcdc0be81bd08ee0cac02680631662015404683cf0066110c04a856b07de0fcc079803d018a2c4c3c58493145604040de8439182e0bac170810708ae04ac0c489ae80c709bc084807510be26040318b39133e29f454e8aad07d100f602a808d079e00cc2218b31000e02542b583ef07e603cc2a58089165e2cdc062852716261e2c4ff81c703ce2a24105849f0a6e025c598806d00662cdc02a808d018a2c4c1e784390886149c0d98089165e2a2419a878b0416127c60b8111023e00f417082eb012a15ac1f783f301e6152c0e385eb067e04ac1748b330f062cdc3db81e701f601cc49a8321140a1a8414f84f316022abc43980a0812f0cac59c833b0306068c23f8c4d177622f4356403d879e110c5988007012a15ac1f783f301e61e2c1ca80c504de025c084803c811301545988007006603140468b130f160e541e780b1088602542b582e50e7a04e404b80850656266c59880070066023404a8055018a2c4c3c58b39079e110c17281390ad6025c1ca80b10e7a0214195813d0a4e10e464e84850111023659a806d0066026c2428b3700aa06cc06987e3193a03145998b3116722b44458808d16722cc42ae855507b621fc03e81790b2e01ac597818908fe283a046c43d01122cbc06a8461013d022604680c50ef63124172851f00fa236c3c588c70a2602240538a0103e2315a06acb3911622b440f38b2f14fa03c4487832908fe176c40c874704b619b204dc03300aa026c59840d380da2ccc59a8b3711b9026e062838910c211f203ec4850ef60eec37b405596622cdc4ae803303aa02d448b8b3700da2ccc3db8033016a01540ac86b480ab01b40198b3103aa00dc59781e700aa09246564055966200dc0368b330f6e2cbc01981d5016a2cdc50a895d03ce193446b89eb01a62cdc3268037165e01b40198b3112ba075406a89d513ee16f40368b330f6e00cc598800703aa02d401b8b2f0b1a21cc43d891b0136031429b8b37142a26844b982f3166a0c5c04a83cf00b2237c1f9807d00aa03cc23b40d58ece22e465640d395862ce45168cac80cb2cdc596868700c902c60078011072e09f200ac587090a034c00a80b116fa2cba069cc4b166902c600a806d166600b45984015802a2cc2051c1e50b3d027e59c8b35193a03c453e80a3129a243c0c84083967229f42534015802a2cdc50a80330c722c0c05a895d12e200dc59784850b0e0a7445e87b7096a163200ac03308ca2cd40418b25002a334c0da40158106005400b8033164a2b7437080111672121411c858708ba15940588395065a22f466d8465166a32641ab853701de29f455084850b0e00cc2328b35193a1c743c28b39166e08e429b809f01fa0fac29484f901aa2aa432e849f01a613dc14c864f052a2cb2077c537090a2a8459740d5806618e459a8103167222c464e8b3701aa1f3c5328a6b01a612bc32e89b715ce2c7c18940d3966a067c4e8864f02b9020e2328b3500662cdc0db8083070a03dc19e40838106119459a8c9d166e08e429b8587090a004c3b98779037a2cbc0858b3919d2129c56888b11552034c035847f013e22f453788ef08f21622041c7a1010600cc3d08465166a18e4077833501120f6c2d48b2d167203c405e40ef983a05e2041cb2f035a2ce44588ad102f200cc0038b2f05ca119459a8239031a14dc2c3848501120f6c2d484d70106034c2d68b2d093e22f457780ef155206ec19541b788ca2cd459b8597036623640d68c1d165e0cd463640f78066003400980cb08f902c62c38485189614dc2c384850161034e2c38485053902c614e80d301620d8407b41b5993a161c2428b2d03330a7445e8ce6827f310c09f416d965e217c4da4065965a2f740324115947228f452840b5816a090c34587b712922cc205ac1e713d2278c05a80ed167102d60368b330cf900de01981dd166606d454f803713d2278c0998b38806f00dc4ae8b36806f07745998033036a2a7c11e823f0dee01b42c781e701a22bc4460830910ea09144638b39141603b44eb89dd13ca02d40eb833111d200dc59a84d503fe25344588ad103be2e6412b81990de900de01b82d90886297408a898f02da2cb208bc1b7006e045c47441f180860424359861283db06dc06788e883bb342c59b41d382121c1a0e8cb2d08861c540b684de83771c4417281ad043206720d2c0c50271067617281ad0b5e07b20b6c0cf006e0b9404a8c6682bb0a6c0478b2d110e26fc24e40af965e087c0574149929e2cda066c0f10f56255a056cb310066033405682431076289a056c06d029202b424581dd02ba05244a78b3682bb2aec5688b38829322745978b2b1af635e45dc803305b2033430f8b3516760704068897103ba05240b6819d02da052459d803312e22cd422180d1038222745978b07034a00cc44e8b2f0bc62cec0e08395072e075c015815c834b077401988f1161e259437088b500e207dc1578278833b2cb4180889115ca20cc59b823d047e1bdc3928157132207dc02880d904f105b601980d1019a20ec1de4149967600cc0ee80d1113a2cbc0e08b2b1af635e45dc80cd13d227744f08149165a2c1c0fa40ad967602b444e8b2f0bc605b4015815c82db00cc06882d9165a0c04572823d047e1bdc3ec415d913a2cbc3d58033019a25c4419883b104a2cac6bd8d7917722cdc327836701ae)))) (q (q (q (ReplayFast.packedGroup 6 0xcc0088017072a264206dc033071e036c56687231519024660d8090825720d437a8b3881af2ccc43c8a830ede1dc4052c8790f6e079c59b8a1d17ba193c0af80d6811b3b3405c80a5011904a60768b3882032ce40808b3680ef00cc03b8b0a81bb05843bc40979a1e037200ac015012d01e600a8078823f00540e64119802a061208bc015035d03b600a80ec80c300540304111802a05a2087c0150d71043600a8cce8217005408c4107802a2eba080c015117503f600a88b281f300542b940f7802a25d2077c015157503960bd8172808b05cc0ba804481c3261462080b8807f3b3401f40df9e92024206ec10d014100fe2e7803e81b30c14097880719862a1c1e540d59cf6399c2e788a3014901ee597871100f5034e1d0865301ba014a059cd6702b62cbc6a980b2817702ec59b40c9965a2bcc41140b7913602dc1e340b39662359c44e80b2818322c449988fa817f21e461340bb8c12304205ccb371d9a028a045c12f12f6022a05bc86d075102a645e829c814f001c59840a59a1e00fa051c12d028a1824686408987460222050ceb91d9a04ba04fccab185d026e37e86ae812f2b1c5718abc81270b9410e8bde811b1d5c04640918eba0242046c75d011902460b780528017337c005408d82ee014a044c04900a502160a7815501b100c605280308107253c50e80e081030b64040824a80a7014c00a814680ff054c0a781550dc21a9203ec0c1022d01ee0ce8b2e80eb037c59b407396e604f2037c07b1675019e16c8a5c809f0e5c0f6403f807e2cda004cd9f0121000659c8033079a2cd41ec8ad100122cdc05c80bb000225945988b3b0e3a2a4c46387e3116601844ba8afb17b2019c29b8b2f009e21ac59488dd02d2175c42f873712d61524521832f0f2a200a033c3cd166a2cc400483d9166e02e459d8a9300c22f6459782968013002459980b901761f64598406390162c1a004cb2d07b22cdc1e68b3500121a0434186b91671002659d83cd166a02e405d8965165a21e43db8b370c9e079c6738823143a299c29e8b3100b2240448e8009068e257c17c89bb028214dc58c8199041a0a345978c8f0f1e211427986fb17722bec1a1826b0d9e298c59c40579672019c1ec807316661edc1e68b35016e02ec026842312ca00cc59d80c500ae01bc0314057966e2cb43278b3310f21edc59d8061145e079c5978b310e3a050429b8057165a17bc4114057918e133c02b8823143a1f8c29e86490bda0d1c477874712fd01ce068803280cf108c03380330f422cec5988c1d0a6e2b7a032c74714de2482029c0530821018e73380d116660314596887919ba3774067804d084625945988d6700c60194003815b0836367c3118bdb00ea2c0457d8073165e354461780071b3e2cec0f38427084625947af85370b2a06f42368b351d6e2cdc766802d0c12193c73d853d0b9e061c4dd8105028501d6599807f0b1a2f64597407388461dea037c60f084614843c48b3080db1b844ee842e80d72ccc4088a9e80cb359c5988007193d018e6b38b31000e367c1e4405d80ba00ca02ac1a90065014e00a835e809f28742d281a6809b1a240728b32807b2cb432180a30fd1005600a8b3a806f02fc6504015802a00dc01e8055006e2cb401e804f00a6013459a80f7066a327459b8475143a0352027c04d166a014c597803d166200dc59687ab009e30740008c25193a005443c81e701e202a202fcb2d16122cda027c03d009a2cd45988053165e14dc242806d006e2cb402f8b3914fa16540bc878b066e1de408587ab010606840278aad15e60a9a02fcb39002a079c5988037165a00f443c87b707b600cc0658c85093e095c0268b3501ee165c64e8ad10afa22c44468a0080a72cc4019804d166a327401b8b2d002a00f443c87b703ce0eec59c8ad100fa1e440658c85093e095c0d68b390a6e121436487b9166a22c42cb888d140101360198095009a15ac00a803d0f6e00dc59681e700a6017c01e8015006e015202fcc1308860f3c1c78b370d120fcc2808bdd143a208c428891f024101563db81e7166e2574032405380a600dc5968015007a21e43db81e700da2cdc3278a1d1046257c2f78aaf02a20f82029c095009a15ac01b8b2d007a1a24343852716260e543c5848508860f3c0dc855f07e60154218858501f20324234834f0689013601b8b2d002a00f443c87b703ce327459b80650c9e2f7401983cf164214f450e819502e225dc4be895f0d12119c28e8b12807b017c5994037806600f45988669009a2cd40168b2f006e00f45988669009a2cd40168b2f00a620241c7834108f5015609483f2809b259c01ec06d16662cdc0198055018a02342938443079e27fc0d98089007a3274026803d193a022459b805500da00cc062808d0a4e06cc589878b08860f3c4ff81c7012a15ac5998063166206f40098b2f020600543f18c9d166e06cc22183cf13fe1edc0f3854b1672035423f8ad10c9a1a941a9853d10f621cc4db8a6300d5018e1fc89bf14e2193406a404d95120cd406a403d81122cdc02a806d0066031404681b31662001c589878b072a0f3c0588443012a15ac59981e707e600f4049808500de16fc19b82e902162ce40878641065100f602a808d079e01b401984431662001c04a856b07de0fcc0798089165e2cdc06281b316261e2c59987b7007a) (ReplayFast.packedGroup 6 0x31c77c804b166a3ae400c8093003a259402b846d066e2cdc766800b166e2ccc46d87b703ce21e401580a517ba057c0fb85ef0935002e66f811d19d61fec5ed875301b23d243ab800b016600c200ec03300062cbc5998b3b035a0064049804b166a22741c280371e9201bc00e8033166621e459d84fb012a000c59781ad02020b943db81e7018a2d5c08d8b37024e0494084864f03b2050410b401d803a2ef40af8b36803b2ccc0808ef91cf636cc0018d531312070c6ee8e670836173c39c8eb900aa367c0638cdd023a33ac5ed875301421d5c3fd866f003901be0198b331676000c59780371e92144c0d680190126040402a804b166a099475c8e7b1b66354c4c481c31bba0e14733841b0b9e1ce46cf80c705ca3be45968cdf018a10f45ab845f023a2cdc7668b6f19d61fec5ed83cb16ba036423980d50eae3b5c53c80d314b6341c40380f5015e17cc1524053967604440308c51118e014a01bc03300322ccc0808b3b00062cbc0258b3504ca02540d682e501d612440f48431008601bc0198003165e08845998b3b035a0064049805500962cd4132809505ca1edc1b4807b08562cdc2b78037017d01ee59b803316660264337887916722cec1c288db0f6e079c5338bdd0d62112a037cb2d08be10ac4bc856f00f611041f94037856209b200cc03300aa012c59a80951d722ccc59d8003165e227473d8db31aa626240e18ddd02020e14733841b0b9e1ce41ca83971b3e031c77c816702c61e842368f4908621b8401b806f0cde00640198b3310f22cec0018b2f035a0b943db81e7024e049408d8b370212193c0e781410959006666e82e7023a33ac3fd8bdb0ea602843ab8019177a0072037c0331cf636cc0018d531312070c6ee8b3316722cec08083851cce106c2e7873900aa367c0638b2f05ca3be45968cdf034a047459b8ecd19d61fec403830517b61d5c7af8090803b0f2c451803d16ca2f0c6b38c2e803300cc00c801d00f500de0198101072a058c3d08b35072e11b4218816704ca0254172851303c2042401b8033166a025408488790cde074c08d8a67166d00de596803708be04ec2f983fb1449014e24585370c31012e0018b3b165e06b429b8b3316722cec1c288b115a2079c025894f166d012e07c848b19d231440888b3680932a343bd402380662cbc59981e7018a01242e48022809300cc59c8b330f6e04040f3804901da2cd44b28a808047008c59a404996661edc0f38b390c2e03b201ece67165a21e40808ef90f6e079c1ef803d01c60ae453c80d3166e26f44118bdd1d7217b4041403180662ccc0808f5f00620e3c5b581b100dd00c67338b3302023be46ee8e7b08e60ae453c8119143626f4329805300960122011cad1071e2c5c07c848b0a6a2a82001c0d719be36cc59880071b3e000c3fd8d6702b5000e0198b311bba008c1e58dc91b8e0aa41598b331676000c59a810101ae2cb406287b703ce2ce45688297070a0edc4d6843b01de117c24585b10e39008e0018b3516722b4459987b703ce008c01883b301de2f64598403196762ce40018b3511b60e1409840238066377406b8cdf1946354408e8be50006029c6cf831b19d62f6c3998b3516722b4459987b703ce3d2459d8eb702022cb40628ef9076603bc7af8023088a14cc4d68b410fc602ec03f808b14f21d5c50d865300a601247b98c1b026e023c2d58b31022a335466b402380062cd459c829680072cec0198b3308861edc0f38b3700062ce408380ed12ca25843c1803114fa008c03c87050a96178c27f86bb100a1a82011cb33166e000c59c87b703ce03b408389610f0628bc11740218f6e079c076894f0142040477c801d004600844038b3f10c629e47af84530eba014c0248a1b1e9100c601980d700062cb459981010f6e079c59c80ed12ca0e146294003967200cc59980030ede048c08980d719be328c5968101018a172402a8d9f018e02547668b37088637746d9874100d2043c5988d671ebe3ae409c815b19d61fec18d8a7d17b600c4051813d1aa23d2406040a39666040459881390b9e3ae47668b371df2047c29886f902d900c62e78ddd194601546cf80c702b60c6c7668b371666040477c8637025e047a001c03301ae337c6518b2d1666040406285c900aa367c0638e7b1b66070c77c8ddd1ebe2ce47a481451cce173c20d8739006200cc06b8b2d1666040406285c91cf605142e78db319be328c0e18ddd1cce106c39c8b3914fa2cdc7a48f5f00aa367c0638ecd1df2000c6b3815b19d61fec5ed8b5d01461d5c0608d51185e04f406a88a314f2023414b80d3167e0e1c0cd4031828e33ac3fd8bdb00622d745b4889f0796052a018ce7b0b9e1ce47668b371666040477c863700623ae418287570121052e451808c828f337c6b3815a806300cc53e8b370c4e03140f387e3076e22c423c8481065e14f403f864d0fae00c2048c5cf1666040477c8ddd023e024444783ca81832ccc0808ef91cf6173c39c8e6716ba028c3ab8b310296053437c853101223ae403080c111b62f62048c5cf1666040477c8ddd0ea6047c43183cb14f20e1c04841459666040406b8b2d02722cc209eccdf023a01546cf8ddd02fe359c6174139806614dc1c2838905b62e3a01ac033166e00d4356896513fd04be019815b1bba0f2c0bf8bbd185e354417281a4825b)) (q (ReplayFast.packedGroup 6 0x4d2008ccb50001003e0018033018a04b422186f7064e01f42b6400d9ace056a002cef900072cec019800102022ccc4b88b3080032cec019800300022cb4068806303ce2cdc3278005001a00440188257184e0e5c0098b310066000c0028b3700022cb40688063072e003c59a8443156a17b438540138026110c0198b3700022cb400180d100c60034008803103ce193c12b80751669004e0008b2d166e193c00e81e700e22ad41a8400f801a004401883970006072c59c801d03ce2b4428780ee800b000c0028b310066004c06883c1010d00160198b370006000459680d100c600740f387b7148e287423a805f10861a0c57982050215000601980031676000459880050cc5000659c803300222cec007800d00620e5c0008003003a0b640f380ed002e2cd404a8443161e01f45978a7d0bc62cc40e58301152614dc0c18051104a21042dd8216802f00740088b3b001a00c40f3839700062b44077848b0fb22cc2007c1011676003c598400180022cea007c0330006030c0e083010acd0006019800100062cc43318005872a02ac00140018066000400f8477166200cc0288003060200140e58011001e0034018804f152610740218b370fc6008441988251082005c59c4021803a079c094401f966e2cc4000803300a2000c180800d018600740f3801f0a6e22e454583970f5d007e00e81e700450006000810116762a4c59840018066008459d8b35003a000c0f388f100020f4459c803101da00cc59d8b350042000c478800107a22ce44088b0f0dc2007c59840318066090c3db806a803f00cc001801f08ee2cd404a844300ce010c59b8b3b018600740f38a930602198c0d587b7104a2104419802503ee021400b402399ce0e92010c023006600c459b8020806300cc59d802303aa2cc2011c033166a000c59d80c3025a0e5c3318b30804302d467c401f803e000c00e802102662ce2010c0330006030c59b802106022cc2010c0330006007416c865701fa2ce200fc0331676000c06182d9003e07ac598401f80662cdc0028003166a025459d80c3003a0b640f38243047a08fc00f8101058220944208833057a04b422186f711121c942da81f700fa2cbc2f180171671007e0198b3b0cd22cc200bcb2f0662079c3138a7d0b421994598832f0e82014417f8329042a063c24a40138066004c00b823d00d5007600e81491669007659d80330006110c0688965003a119c21880b1025a1b8459b896312c22cc40198b370006222404a844301a20b640f381c10cc607bc59687b710f2193c05f8367028232f429b80470e1600cc001805d05b217b42f7859305620ca400f8277066e073c022401d92ba2cda005c03318060bb2001cb3100662ccc59c8b3b0202002c1c780030f6e079c0118b2d10f219bc00c8b35088600740018b3900162ccc59d896500322cd4080838f03922cba00ec0ed003a017a00ccb3316760e3c59787b703ce2b445ec8a2101dd002e5998b390042236401b803316662cec0058003165e2cc45ec802100aa04040f38443003203140e382dd1322259407c85bd00ee14dc550401980662ccc080800b0032110c00e80550062399c73d8ddd0006354c4c48d9f018e0dbc6758bdb16ba359c59d8b2f166206b444e8db30386106c2e787391df22cb466e88790cde02cc61781d105ce228c5e180971a1e3d243ab803d16ca2ef4049816308da072201bcb3502222cda018cb310016000c5248b2e8033002c59c8019166e008446c8b3916661edc0f380ed04fe00c443c815117a500c60198e7b1b66000c6a9898903863774733841b0b9e1ce459c8b330f6e079c076894f1d7201546cf80c70042258c1b78ceb17b61d4c0508b5d12ca040459a844311b21bd403c8073012a359c59782e51df22cb466f81a5016630bc7668b9b114603540cd8a7908a63d24069402180662ce45998031166e008433786a119be242401f402180662ce459987b703ce000c0058031006e03b459b896112c6014c0198b331bba000c59c800b1b6601546cf836f1aa626240638ceb17b600c401b87b714822cbc0248e7b1cce2d742e7805b1ace0b940808ef91402281c35d8b351d720b1c36680950ea62cdc76680b919be21ec0d28021016630bc3728b9b114603540cd8a790095014e484803f19be21e41638367146e080404d403f806600c42e78ddd0006354c4c480551b3e031c1b78ceb17b639ec7338b5d0166228c687805b012e359c6178b2f16722ccc0058db3006e012408087b703ce03b41728ef9129e2cd475c8443012a11cc0d28ecd007e3b5c5d48bbd14f2100c025c453022d01260198b3300062ce40058037165a21e433782c70d5e299c59b403780662cec5978b3102022f6401b803317b2079c0248443166a2b441d980f8809300cc59d810105ba2f6402a87b703ce2e0c4b28001166e03bc03085bd18d22cd419380770a6e2a8201bcb2d10f219bc01b803308862cd40308b36806f00741308b3502ca0744024403180062cbc598800b14910076370806d00ae10d200ccb330f6e04040f380ed003200cc5998b2d10f219bc16386af14ce2cda00cc03312ca314a005cb3100662ccc59c8b3b00062cbc0d683850016110c59a88b100a62cda005c03316662ce459d8003165e06b473d8db31aa626240e18ddd02020e14733841b0b9e1ce41cb80551b3e) (ReplayFast.packedGroup 5 0x3d243ab801d00622cc200bcb2d143a00440078d511ebe337408e8143002e0084017803301f500860118020802f002c0088033000e001400080191aa226240638cdd023a016c75c8b3b002e07ec0508b2d0c9e21e4597800d166a02542218cbd008600b401c8027005200942398a7d057229e424c8453050609ec49f866d1e9205ac50d8ba9011100c60018b3b02722cd2017c01900662cec1cb8b2d10f22cbc0068b350c4e2cc40e2869500b203243b780690c7a22dc0ab8ce6805b0084011cb3100062cec1c2800d166a0ebc0968c0708dd00860058011000e001400c8d511312031c66e811d00b63ae459d801703f602845968879165e11cc31387ab057229e42298021003200cc0008b3b165e2cc44b88b2d10f21dbc541402195e604345338afb16021c2406f400f806600640068b35012a110c17280210066000459d8b0d166a0b9404a87bd001d00865968cdd10f2193c65e80110016001c00280550066000465180c706da0104733841b0b9e00ec59d8b351e92025475c8b311ace06b429b815b1d9a188c0a18bdb187e11cc07080d51dae1d5c53c80d314b6201c6198283030100360118b311ebe0044019800b0002001c0028ecd01a237740628cdd1946031c010800d0c462f6c61f8f4916722cec29b8b370c1e016c18d8cd5019e032c75c83750b2a399c1ca86f70b9e228c2db80dd023e2fd4046402380220064000803316622cec0628b2d166e28743078cdd004233540688ddd009a02cc0f388230c9e1dbc3b88c4f098e0a34054865c8043006401980c5165a21e401980010032033c59d8b31004216dc3d080d1009a13cc3bc89d88043000c01980d1018a2cec5988b2d166a0e541e681c9165e2a0a00fc01903ce1edc0764017802e000401980111946031c08e862317b60eac6ee80ad12e228d4681401d800e002c0028c3f1d9a2cdc73380910b9e228c7718ee5149a14b4046401b8066000417280950f7a003a00cc03300022ccc1198b31167a2cea00bc02f0001004602a8d9e801739ec003cb31000200cc003801116722cec4b88b33166e203c07e4007800600040198017167625c45998b2f005a2cd40088007012a14fc1c7800b02ca04b456680db183a122c2448505013a006407f81e700360a0c13d80f9032616f41f580e504e100660008b3b0a7e30743498326802300040198b3b12e22ccc1c7860f0a7e21ac0088019000200cc00b8b3b12e22ccc597885e803321e41d840178066000400b8b3505422cec4b8802d00322ce200bcb3b0066000c1c7839102ca14fc5468aa080271f0c1f2401196762cb400980111669004e59d8003000200cc5968a81079a))) (q (q (ReplayFast.packedGroup 4 0x25c45984005800a001c44e8b30800f00640028b2f000e2bec5808003006600040068b3b166a04b459881e7012a110c59b80091af635e43cb879d11422cac26e89c7020900260048001006601546bd8d79166208ac1188b3b166a193c3238b2d11a60a6c52783fd080a20e40df8b450b6e064a004c53d006a259445b853701621a5c0c6899701d22a34149870c800f00cc001801911422cac05687b703ce003459a809508862ce400f89650862001c00c800100662cd42218b3b003e259459880ad0c3e2a8c3db81e7012a1ef459b810712c21e0c0c6853710722a344cb832b0d2e293c20488b7006a1f6c51b4007965a21e442280130d0604ac1f983ef01e62cdc34b88b702410016002800900022cec59a80071aa6002c0008b3b166a003c586801a801f2cdc00c80330002015443c8b3b166206b4172800d166a0254221864f197a078c0ed862911fd002e5968b0d0035002600c80010066354459787b716762cc46b38971013e30bc66f8cdd10f20c2c3a88a83166e11d43b787710f06131c4668c4f0d4e1bf2003c00116762cd46b38c2f19ba2c3400d4005966e2ce400b8001167620e40088055001e35444c480c7165e3d7c07386230286340c004800b0002000c0198007002200144c480c7166a2cec04080e700b63ae40fd80a10636) (ReplayFast.packedGroup 3 0x2c1c28507165e000c3d580cd020614dc0c688b10012006459c8005019a03c45f78b37017a1b5a004c00910fa1ba436d86ef0316134c59b800f00ca189c19784fd0bc21d5400a819680072ce400c8007000a002c1c28507165e040c53e853711620edc59b800d00062cb409c800a801b03dc030885f100609a4567831280170014005894f166d002e00080051672002c59781ad1162003429b8619118e1dcc5ec8b39000a1bdc19a86f518a1003e002802b016d003600c800703ce03e2005c00516720a5a004c03300322ce4002800101e225c406687ab00261bd409f8328800f2ce456880058066000459d80051bba)) (q (ReplayFast.packedGroup 1 0x1c59c801900160e142838009165e000c06680f10a6e06344588b37001e189c50e80bd15e6192c0c584d300ca214419740098002001c59c8019000a) (ReplayFast.packedGroup 0 0x2cec5988b3900320014000848b00c22cda000c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804400000a000008040002000000004000090084000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804400000a000008040002000000004000090084000000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804400000a000008040002000000004000090084000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 86, 91, 100, 103, 122, 157, 174, 183, 205, 207, 230, 234, 243] 0x804400000a000008040002000000004000090084000000020000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

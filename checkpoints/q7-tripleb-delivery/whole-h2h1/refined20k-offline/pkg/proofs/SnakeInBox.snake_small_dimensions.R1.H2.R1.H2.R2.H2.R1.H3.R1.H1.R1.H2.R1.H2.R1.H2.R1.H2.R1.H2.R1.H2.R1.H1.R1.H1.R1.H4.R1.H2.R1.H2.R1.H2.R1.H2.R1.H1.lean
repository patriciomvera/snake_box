import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2781f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c434851) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbbd702de)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c69853)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd9dac248)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3346284d)) (.fork (leaf 0xda19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x16a2b452825) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xda1ac3282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2bc5582f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619431843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x6704e)) (.fork (leaf 0x13e25c4781f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f2fc)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61b43584b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0x1ce1bc33827) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x15a29416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc3382f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a8a4)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b232463889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7)) (.fork (leaf 0x1b626c4581b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61d439833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbfd782ee)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21e434865) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2c4568a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0x2022043c841) (leaf 0x14267d284))) (.fork (.fork (leaf 0x107151) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xced96242)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a228448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x129822)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [69, 109, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c6584b)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15626c45883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe35bf24e)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6989b)) (.fork (leaf 0xde19c2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6d66234)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12b8a6)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10d1c7)) (.fork (leaf 0x1021842f85d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdbdb024a)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3344684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ea1d439865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1de2bc5382f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16224447889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f80e)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc558a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x139842))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb4d62234)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee5d5254)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232462889)) (.fork (leaf 0xce19431823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x5a034)) (.fork (leaf 0x17e27c4d897) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61d439833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e80c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235462855)) (.fork (leaf 0x1d61b435863) (leaf 0x110619430))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b44682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14624c41803) (leaf 0x143856))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12689c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce1dc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd0d9a244)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b42682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a625449883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea5cd252)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da374688cd)) (.fork (leaf 0xda1a432825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14620c11803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x120810)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622bc4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe45c124e)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd7da8248)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb8d6a236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b22644b889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xf1ddc256)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae31c61847)) (.fork (leaf 0x1be17c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10a17b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12589a)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3746688d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d439855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x72064)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61cc31833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4581300)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023c4688b1)) (.fork (leaf 0x15226444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe05b9370)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43b869) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x123816)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xed5d3254)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232462889)) (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x4e01c)) (.fork (leaf 0x14227c4d81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45282d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc34867) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x122814)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1942682d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x10f1f5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe95cb252)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a32c4684d)) (.fork (leaf 0xd219431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11620c05803)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc7d8830e)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1de2fc588af) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e638c59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x124818)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be36c6589b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb7d68236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148860))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf0dda256)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1021842e851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x5)) (.fork (leaf 0x1b626c4981b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11d88a)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd219c32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdc5b124a)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcdd94242)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1b235c6a8d3)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [73, 109, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xc658523e)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13623445883) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x10e1d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb5d64234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeedd63aa)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d234464889)) (.fork (leaf 0xd619431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x5d03a)) (.fork (leaf 0x13e26c4781f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b23544a855)) (.fork (leaf 0xf61b43582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023c4778d1)) (.fork (leaf 0x18628c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466891)) (.fork (leaf 0x1ce1bc33863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd1d9c244)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeb5cf252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da374668c5)) (.fork (leaf 0xea1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c71867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc9d8c240)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x128820)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba15426845)) (.fork (leaf 0x1762bc5588b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd8daa248)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x125643274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb9d6c236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x10ea1b)) (.fork (leaf 0x1b22e44c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10815d) (leaf 0x12c828)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c434831) (leaf 0x126645274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbc5712e0)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x104a07) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12581a)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x19222424809)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1d439865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2bc5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe619431823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x6a054)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c4768b1)) (.fork (leaf 0x19224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xe21bc2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb355f2bc)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xecdd2254)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d232463889)) (.fork (leaf 0xd619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x87)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc05792f0)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2c45682d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb2362)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x104139) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xcf597242)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1a22c448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1298a2)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a32c6288d)) (.fork (leaf 0xe61ac31823) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc758730c)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2c45788f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e638c69873)) (.fork (leaf 0x19626c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11b806)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf05d9256)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1101c7)) (.fork (leaf 0x1021842e859) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1d439833) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21c434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10e1ed)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcd593242)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224447889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe75c738c)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x11f88e)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021e434859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd4da2246)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb5563234)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee5d53a8)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x5b036)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e88c)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61b43584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778ed)) (.fork (leaf 0x18624c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdedb624c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233464851)) (.fork (leaf 0x1ce1a433847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac718cb)) (.fork (leaf 0xee1cc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd159b244)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc35867) (leaf 0x138840))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13625c49883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeadce252)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0xea1a432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x18620c21803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x120890)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1de2c45782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb956b236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf25dd256)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x10aa13) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc3a873) (leaf 0x13b846))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e635c69853)) (.fork (leaf 0xe21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021f43d85d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdb5af24a)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ce38c63867)) (.fork (leaf 0xea1cc32855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10d18f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d636c668cb)) (.fork (leaf 0xd619c31843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4d82302)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61bc3582b) (leaf 0x13583a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19226444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe0dba24c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e43b839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x123896)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4561234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xeddd4254)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232462889)) (.fork (leaf 0xce19431843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x5602c)) (.fork (leaf 0x14227c4781f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61d439853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc157b2f4)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x110619268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f45682d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xdd5b3364)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x122894)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13625449883) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0xea1b434865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc8589310)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2c45782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635469853)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62b45588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124898)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b634c6589b)) (.fork (leaf 0x108a0f) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb8569236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x110197) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf15db256)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1021842c851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x85)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61d439853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbf57723a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xdc5b1360)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c53867)) (.fork (leaf 0x1ea1d432855) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xce595242)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1c43684d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe7dc838e)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc6d8623e)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61ac2582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622bc5388f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae35469853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb6565234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b826)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x6604c)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6b85f)) (.fork (leaf 0xee1cc29833) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10313d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023c4778b1)) (.fork (leaf 0x13224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466851)) (.fork (leaf 0x1ce1dc37867) (leaf 0x106605262))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xda19416825)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd1d9c336)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb255d2b8)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12a824)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3346288d)) (.fork (leaf 0xd219422825) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21d439865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac3284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1288a0)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd95ab248)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c436851) (leaf 0x125643484))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba56d236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x110a1f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10915d) (leaf 0x12c8a8)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87a18fc82712dd025604a85f314350c7638f8316850f0a1c50e431b8a6a289a045c08b0bca288a18cca25088a113403e84750441021e0428087138e288a0ebc8bf03ae231218bca1b13ce1d8218ac22f0e2e18f431b431382ba118a188ca270e2e0c3e4e389b8861b200c45f430b850e29dc1404309938a261c5024307925e24c410f4303922e246c51942f98abe27cc50d42f3919e0bca17bc1e711560bce4698222810f021c3a042f19436156c049823285db193c498863685d7156c2ae876685c7179450a80e105c30434087822085bf27444e3853885bb024c4f38a1a83cf288c45381e711550b6e1ca839304390b6611583c9074e01fa16bcebb1d9509ae1358cf485ab09ac67942d384d633c2168c26b19dd0b3e1358cec81e703cc60442cd81e6301a165c0f318090b260798c02858f03cc600425584aa2fea162c25517f10afe12a8bf6856f09545fa42b384aa2fca12bc25717b90aa612b8bda854b095c5ec42a384ae2f5a150c25717a90a7e1378b7e853b09bc5be429584de2dea148c26f16f10a360a08b5c84cf099c5a6428584ce2d2a134c269167d09c61348b3c84b32cbc1388259164109de1388b1c84eb284c403416194220582139c22b0bc221d42ef426b99d2000467542658ede1dc43b98775044621744308a32805303fc014810484c3021403f425b926624d410f425797a208bc5e9425597de2fc40afc65502be286a129cbdf14c22f82128cc0b181a0632079cbfd04722ffa073c0e71751002e0058bb917520944005825f04de2ee40798b6f16fe2e440058bbb17322e8a128cb8314b62e12079cba916ca294c5b3400b84e603cc1378b8104be2dcc1358b6304ce2d4c12a825304ae096c130825100163b247638ae28017002c578425184a22bfa130c2611611096e12d8b1684af095c593425384a62cda12ac265168903ce137825f0282099c1348b95172e2e0c5c28b7f16de2dc45b28b5f169a2cfc079825904aa2c7c5908b1b161e051c58640f3965e03cc594427397322e9a138c27116160894586427184aa2c3a137cb75046e2dda12fc14104d62d820a0c26f04e2097c12c825516622ccc5958b1f16422c6c5878141161909c61348b4084df099c5a7426b84d609a41328b4284d7099c5a842699672000c59d4267968e08ac5a4426584a6097c59a425384ae094c592425784b6095c58a425b84c2096c583426184c209947638ec515c109960058aee84c3094457e425f84a60964591425384ae094c589425784b6095c582425b84b6097c7628ec315bd097e0058aec84b7094457d425984a60954588425384ae094c581425784ae09647618ec115b909660058aea84af094457c425584a62c0412a82571d7e3af456c425780162b9a12ac25115e9094e12982551d823afc56d425580162ba2129caf704a32844579400b941a2b92004c0091536002a125c0091532002a120c009152e002a11fc009152a002a11ec0091516002a003c00914f6002a002c0051486001a11cc0051482001a11bc005147e001a001c005147a001a000c0011476000a117c0011472000a115c001146e000a112c001146a000a111ca13141e28ba110ca11141a28b210fca0f142628aa10eca0d142228a210dc00b14160022102ca07001507e64fc800a83ef268400541f5933a002a0f9c99b001507c6492800a83df207400341ed9036001a0f5c819000d079e40b800683b3205400341d79022001a0eac80f000d074e3f3800283a31f9400141c58fc6000a0dcc7db001506a63ec800a833f197c003419d8cba001a0ccc657000d065e31a800282ef18cc00141758c62000a0b9c62f000505c62fc800682df1774001416d8bb6000a0b5c5d7000505a62e9800682cf174400341658b9e001a0a6c5cb000d052e2e48006829316bc00141478b5a000a0a0c5ab000504f600385a9000904de00385a7000904d600385a5000904ce00385a3000904c600385a1000904be003859f000904b6001859d000104a6001859b0001049e00185990001048e00185970001048600185950001046e0018593000104662c580088217161c00440fd8ada002207dc56b001103de2b4800881eb159c00440f18aca0022077c503001103b6280800881c713e400440d5881a0022069c40b001103462048008819f0c6400240cd862e0012065c315000903261898004818f0c4400240c3861e0012060c30d000902b6185800481570c2400240a9860e0012053c2e30001029616f800081470b6c00040a185b2000204fc2d70001027616a800081370b4c0004099859a002204bc2c90011023e0bb8004810705d4002407d82e2001203dc16d000901e60b5800480ef05a4002407582ce0012039c165000901be09b800080db04c4000406b81560012034c0a90009019e053800480cb028c002406381420012030c09f0009017e04e800480bb026c002404980f20002023c0770001011603a8000808301cc000403f80de001201ec06d000900e60358004806f019c002402f80ca0012016c063000900ae03080048053017c0024027805e0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x116a202c40514410f9646888cd07ca0bca2c6ca1d03160a322c5ca1d0f8e124209cc22f083204fc09c4589845602c4049807e86f3289c2a3837887b7289423b83da80130024504458793c6279c4f483131435085e105821685db08bc17642738c161c44139458391f62aa4480453b94321d2455087468893289406180cd089105e611c847702a607740a181788a6b289c29d8a770a690d761ae8106865b0cb451240af846e02ba298c531144d15f629d8a268ae31da450d456f8eca286a2b6c745143115ae3a18a188ad31d2450c45678ece286a2b2c7631435001e00387dc879f0f3c511455f80021faa2aec24113f51526125858881bb037450a45418f3e287229ec79b143914e64568a228a6f22a4511416182be0582172c00105c914ce4558a228a5b215450f452590a6287a222c4451449147e1178138879b0f3451143d187a2288a1e9c3d314450f5e1eb8a228a2308ac03f40e181c2285206cc0d91429036e06d8a1481bf037c50a4031844a00c2226c44d1449110e2218a248a1f11245124447888e2892225c44b1449142e00180708a1308bc31b4235846a286a11dc23b14350dae1b58a208a0f213450f450584962812281c851143d0dce1b98a2086d30da45104501937a289a27fc009141113f64db8a2689f71e8450e44f98e82286227bc9bf144d13ae4dd8a2689cb26e451344e38a66289a141c28314390c2e1858a1c89c308ac2ef447b8f3a2872152c79914390a5623d8481146109a61528269178e2efc5de8115142909a614a8a1517322e741348b83016e2e1226ec2b10511136e6d683b11b5d136650e879b15721e7a26bc3270652087220fc8f9159223fa195cc3f0dce310201fc41f043900b601f802d065513564ca84d192e22b2c4b5445b88b62cb219fc33f1d1d133e19f8e8c852b0a545d94437886e2d62218c43116d113364278a1e899339a42798e6a898f13bc26f8a30898732443bb8c92897f28643b8863f0e9112ee6d688d51b5d12d63128100896320c447d44af8dea080c11184a7800a0882250cccf053a333224bcc9f194232446498c8514f231f224ac7611435035e50a80d914aa035a249c7c70f3112463048798891705742354485943608ec119846b00c20fc223fc15b0f82286a237c9c5138628ca230c8d1119a28ca1b7c4ed030212da15dc5b910990a763e582bb14390a3650e828f071d09fe50e828f04fe09be10a82130439097e32986d084af0f8446a8a2284ab0dbc51042538d0e1a2410f4141844a16d2079c6830cf6087a073c87510e2087a072cd5b071a3572062c8fd159e23e2005c25308c203cc12a826717da095c14e828d0016050412f826f179a2ef45e78b83173203945c18bbd16aa031450a40e596ba2dc40738b83177a03945b240e796fe2db45be8b931746039c5da428d851a2e345cc8ba0853b2e6414e8ba3176e002c5e7446184a2305a129cc2b185211841298c1a88c3099c5f482c5059a0aa61288c1484cf0aa42308295176e099c14e8ba488c32f2c14a8bb117522f245df8a5d17790a561338b99174109a612c8b8884cf09641468b8e84b30a54230846f04ce09a422d825888df10dc5ad446188622daa22dcb2900b62caa22bccdb000e3372229cd15000a345a220cd231062349221dcde9123e379a205ce5f07be398219fca25067e3a2c2058e88867f0cfc51344399d56092c756429f9d66002475a429d851a2e4c14f843104be2dba146c29d087210dc146443988622db221bcb5514322d5c0458a1484a3302c1288a1d0d16303221aca211a120c1468342338466286a219ca1b0ca61f043b4443196ca02545b343239436194c3e0832288231b540cc81690445066636881990da9103e6488c930f062862206c96d157625ca205c5491449102629b8a2687f3289c4f18929136d06360c6867514390fde51284c1083a11121f8c47508ee088205dc0b9017608721f7c43308620872047c85b10ca088a03bc077011e11a21f6c8a714450fae2a3841b0a790f963778a3287bf260450f43db82860cb21ecca2508ee050c22443d5944a11dc0a1844a8793287415a817d0615016e02d8a20878f222c30588f8849f32441278c928643222c19043bb943a19b4392879a8773208c10f43b79112208c47d433f9d123a2c19f89c914450ec647288df04450ea6412893312d900ce0198a14874f24b4495821e86db0db4510439f988a316a1cdc8af14450e464648aa5118d0e3e13f8a1c86ff0ad4084437d9ce608fc73a437b94e609fa1bcc41b0a750dde15e810886e3088c3f988ae86cf1f3c3e9810286bb2944081435b9afe365211ecdf5047a37da1a4ce9506910d5e15a810286a32a2429c434f8ed6286a1a6c41b0a650d2e51084ed06d90cf619e8e9e86930cf474e43438686288a1a3c24114650d164ef89d71465085e50d8217068a286217dc2fb14490d163b8876a86730ce450d433793e20cda0b1c4f702c50d0e1e98a8107a90d0671e84791c7d0cfe744854f1d150cf674c82411d350cee3938725043d0ce64f283378ca61d82198c88506610cd63918721043d089e0af822706390cce33489748663220c10f431d863a286a197c9d913c228ca196c4491502112a122cc91048a324a195c15d09d2076a140c28114390bde17b8a2284fb09f450e43258f8e1e72191ca1b0e3e27943b043219112)) (q (ReplayFast.packedGroup 6 0x9c616b804304e11ae669d8d4e8d6f30fc37e8c40805f037401780d883cb30fc0f28c408d6b08842fe803b039d18ee12d863a8d67119c541846a8d63387471846af85520b32356cc3f0dea3102355cc6718dd067e50d86470db2067c1a746a79436191c2b8819f0db11a964bf896c8d470a9c15c84728d43081c104821c8d3f0a9c140469d812202ba34dcc3f0dda310234cce290682174c71a8e490cd51a5e67b82fb19f11a566eb83f51bb1198e67b85f519f111ce239866282e323240b888be8d27194c4ca825f02961b62340c76f0d0107de54e85248257286c3b881f6824b2efc5de812502560882345c509043d18ee10f863b0a111a2615a80fe8d031dd4519467d9b4a36ea0a6c169029a1b6a040c0810a2119de6dd8dce8ceb038c518466f8bde1252336ce211c6a392212bc257044119ae2ed843b067a167c154834905990f261e48a1c8cc711c451843c9851e0f2210bc20b1436192c55282168cc31dcc111465f92fe19a44ca896e8cbb31bc642465b943e16ec4bf8659899a2b1428146578bc2138232ac7730bd2159a13eca1d04fa29a414145b78b6e0502325ca1b0c8e1dc42b841658a0e0594296437194460bdc17985e306e1192617982230fe614e210bc20b042e286a322c4c106dd17b62f684e08c831a1414642178c8e085a31cca1b0ca617c44f884948a9f27442a78a228c6f087c317814083ef192c2b841f583ea07dc4b7463592ee25ca319c7a90cca1e8a20ec5470839073e0e48a5f039d18c61528ab50a8118be33e8679043d18b60c3821c8c5719c4336821e8b7316e40a046298832105c10e442f926e10bc513462782b2147a312c7a90ce61e8a310c34f1562159a30fc54f0a8e13aa30ec0370072037a30dc413144910762a784e4807f107401f46198a7a1e8c10587c31435185e108820f043918560be818305491846147829b0a8118360ab851e8bff10b4215821c8bfb07740f082208bf70abc147817d0511153e2a78a2487eb0fd448a8a228bf320bc47c45f79222287a2fac7f5143d17ce511890907d917ae50e86650f5213ea2f3ca1d0cfa183c152430990b6287a125c90f04961ecc18445e5942a038452780da8bbf022406e42bf857e368a2eecd891b45166e6c48d9c8b3335846bb45979a6e352a22bcd371aa1110622b84408b2b325c6564593992e32ca2c8c2c71901163e6358c80894331ac64342b38566316a05cc0b9186d114e60f8c36886b02e461842cf983e30c215fc2bf0b36362a15fc2910b3235e2148c2910942358a148c29108a63532148c43505220afc1678cfe886b10d469c4291895e0a442cb8cc4895f116c2ca8cae88b710e42c98c9888730b1c2c88c82858f0b1c2c78c6c858f0acc22d8c5c856709841638c4680e3006c00e800305c2013c083835900e1098605c82b318650946115801305b6098205cc2a104a2308203fc22b01720214104807e88171bb40fd84ae844f025414e8226880f1ecc1258913130e273c50243ff93fe202a1bec9fd11d909de20383fe84b309645d6827708722f12150c2590542102c5d7433f86fa0cfa2cec59d067d16861be85a08bb716742d045d99c76393a2ebce391c9d175671d8e4c8ba738e472645d19c22389a2e7ce111c4917366e982d48b9736a46e045c99b5636fa2e3cda91b7d17166bf8d968b8336046ca45bd9aae35b22dacd591ad916ce6ac8d6e8b630b446a1426b997209aa2d7ccbb04d516b66478ca28b57323465145a9991e32922d3cc6318ed002e0058c528b4b002c62842598b4a09645c545a5970e2e7a14fcea3053d0b36750829e858b3a8c75342a99d423a9a133c26718750a161338c388017099c0058c3c84d30a1461142678b4a0aa416682c504d2099c5f545a5850a309a2d1c28518490a7e752829e867b3a5c19e433f9d0e0cfa2d0ce85067d133e74184ce8b3f3a04267437d9cba0df22cece5b06f910de72c84368877395c21b44319ca610c216acde505a90b4e6f182d2847b378411e843b1bdd08f611e8dfc8b3735d42cccd5f09433524229c4351a690b4668282d08597340c16542c99a020b22220ccfd057d10d6167844108a633ec21a8d0a88a7114c68c44418882349a135cccb04d50ade66482b68547331c151445799860a42167c597059e115c66084a119a1115e22b8cde8b2f32ac2cacc950b2731fc2c8cc690b1f316422dcc43058f30bc159c25118390a865e1827684a310e412882c705662f8c5e082a084a3094460744399756102e5c38b9a84e32c6c13842d7963209c214fc2d7053e10e4758429f853e3ae216bc2d7081610e4757440b853e3ada1bec37d1ce2102c733437d86fa39ea21bc4371cde102c732443786fa39e2218c4311cda102c731443186fa39da16ac2d5087637ca16ac23d1c010b4e169843b1be10b4e11e8dfe85a30b4416984351a250b4e2298d2085a3110469742cb85960b4421a8d1085a3114c68f42cb888234b2164c2c9059610d468742cb88a63472164c4411a550afe15f82c9086a3432164c4531a350afe2208d2884d709ac15f84a119b10afe22b8ce6856f0b5415b84a119ad0ade22b8ce485470b4c15184a119a90a8e22b8ce285230b4414884a119a50a4622b8ce0850b0a14165826917ce0afa142c251182509de13b82c9056e0a8c5f2427784a23042138c291086210dc142827104ee) (q (ReplayFast.packedGroup 6 0x34c2bf85130a4e14ac29489ad0fc2271c50c47e194461f9452783d11432289417a87d90fc11f9651183d71432289417a87d90fc3289450e8187098204fc196851f00f2088401b87e509b117d6069857f143a144c293852b0a5217d44d689ab0fc217d44e38a188fc3288c50f882911f617dc1eb8a190fb6289409f82f5030e130428f832d00f2088401b87e509b117d62bf8a1d0a4e14ac50c8713030e17d409f8a248fb7048c08d87e1143917d643e879913810d2e02c834a893f17dc47d40d38fce1f6c069849f144621cc11785130a4e287c3a3821f144624244398a19138e17841f685f514491fa6027835c8fcf289409f47e58f5a28623f1c909143d022e0458a148beb13042fa84448bcf179c50e47e18f5218ac29e47df8e26271c4e047dd8e3e27944e046318a3e28740ca847f0c611f6e41680d3093e288c43988fb1212287a37cc04f020d034e2bf849f0ae615e428985270a56034c2608a2481a7287450a8613144a1be40458a190e261f6c036806f029e11fc22580cf01f60fc423885eb05c200dc3aa829701a51f6e512813f0a3e061a37cca25144604fc225844507e217d40c380cf142a147c0ca814f05c2287450d871f0df21f6c50c40d381a628c23edc613144621cc4e387910bee0fb23dac9c709f11ece0a7851f00fa119a3bfc8030abd127e3d9849f0afe144c293852b0efd1e9e40187da8f43184c3ce87548eff28640c38a1d0e261e9c1d780c70f6a184c50a875505c21e843bf47b589b21ed43d0851e8fb7201423147d9943a1c4c3d484d88fab2654199c82706651ed6037806d143a28643d487ad006e073403a87b48fa7287414e82bd0c631d4431847cd943a0c9633283248f97200c402846c8f8b17dc48483ce8f7f087c18388030f77208c2af479b8f3628723dac06d0442031c06784468f6713045124793852e1d8224fc49f0f251ec6309879d0f211ebe5108255149a0dca3c9c5130a4e0ed43c984448f4f1e8422245e78f82179a3ccc9e70f311e8609f8a248f3f278c4e0479d821e28523cdc7c10bd51e660ca8a1a8f2704fc5124791942a1eb401d80da8f1705140e547838f521eb40e4477f829e061c28f472b8206017c07f4145828a2892394c60f06411c36082835d0122013c1f846f9943a11fc33f84fa83db14b40b281ed044517b630185ec8d87289c2b1887d09d5120617084810b9d0836386820d14351a664f284fc80cb036403280da83f730fc62081fb0406088234ac1c700f607222e7c111022628c22e6c0cf044113263e38632869b289c2a3834c860b0c1451042a18dd20a8221ac5f7080a2402192c60906490ace51284c90d8509c63948c2d142a09c45cc8435073e1bf415942d389921a543958d550b660d6c2e385cd0b9e1a647108e0f05a6373c6dd8da51b2235f437c8d6a8efb132434c466b899219aa2cec4c90b391a5e34a85cc88631324218423d8d2a08f22d1c7290b45110633184408593198c164445b8e521a5c22d8cb28597198c16545b18cc616c2142c729050909a6394826881731a5c39480b884cf1ca413345918e521a5c2c844398e521a5c21c42918d2e1ca433182911aed1dee34b8729086912be3948697095d1dd634b872908b632b23b5c7290d2e0aca130c7290d2e0982150c7290d2e0a8212cc7290d2e0962163c7290d2e0b1c64345a78016169a15fc7290cc61a5c15f45db8992176a19fc4c9067d168626485a0886f132421b443b899210ea2e8c72b0ba11da639585ce8ecf1a5416942d58d2a375416a47658e5638323b1c72b1c1d0bee2fa82fb14451d8650a810f007603820cac15b0a3d00de0e38037039906460c881950439124e2498a1c8ebf057411d475d892e3194637475b8f021df41114759851e062c0e347578f8e19fc3d1475581be291406e45378a6e2b14299408b811628623a9ca270e3e279c27e47518e3e286a3a7c5e911851d3650e818505191d2e50d89e50ca615c23a4ca1d056202d4141474790521d1648488fa8e871c2c3898a1b041a0abc14347419a8e35ac39fcd4f1a6234ea2ecc72b0d2a38545128d471a7a353c6b58d7d1b2236946dd8dcf05a6383c71085d91c3a383411e8dcb1b6e36846c68d7b1ace34c42cb45d9899238dc36085d90b4210ec390c33d0b3e0d2439047378aca2af424a470d8e1a28622d2c7a91431002e39485a5001630b40f2400b850a002a395ce03085e3812394ca2517be2f840a244c98992288234bc2711429198e331869714451a5650a8695143d1c86754829e8c9319245114707816a062402a470183161bfe27384b68b87181c2e185b88dfb0cac60d46fb89ce118a025c04b006600c237ccd471a9d13d627a84e912dd1bce2fb85828793287405a83c88ddf279449489c08dd71fb43ff855e8dd32efc08a8bbc82d705ac0a3821e817b02f447d46e78c06181c10f466f94361a4c329866f01e5195632a8a1a80ab015437046e593ce27cc2be43cb87820f2c06e46e3944e21f436f46e1806a00c236fca2713ce13aa36ec4e9096d0cce4bf83328c870bbc36d41d9899a0764283463b843e03cc321863a833b13e40ce856c8db70c0417241d583da075446141f783ee14b2367c383044101fe049807e8d8b02142c444b9897228c2361ce370bb219ac360c3411c911afe7188e448d77054c23542d78a9a152212ccb9904b1) (ReplayFast.packedGroup 6 0x351c50a8b99143e1ba448480b912021014444827110a209f42c6858f18be0a74728859518de195432584410f5a32c4151884d1a7a354c6a785b30e820d6c6be85c71b221a5c6d285d31b7620740378e351c9210ec19f833d0d5e0d2426784311c8a38c470e823d1b6e36846c68d7b011e3592445c875143d023e6ad808f1ab9222651084f100b20da2443c827143d0cd63038603066a096c4e048858726288c4e38a189107193428448798ca2142243ac82708fd202e1ef880b12d921be305825290cb1c2c377485d80020e4c294852f10ba288c4328a1890db181c2d648658e161f4c12d85e70fa624d443287d3126a02dc0ca82b104f921961db8a1e90c30434386485d944617bc50a8a1904e62874302828e862713c4189485b8a9e151c2804663997e0a6c65e42678cc6099c0cb8c3484cf099c6264197987e31045388c2c82df05bc0cb821e818f24242fb8729018e0f3a189c55b062521560c7805490a7034c12847158e2a28620f1c1e303be28c2428cc490656213e60d84531892312c0f28c2d059d0dee50e837b0501039e3f880e70abd0c8605b832111f11d8e07986d0861b220c18645ad90fa247447c45a98b5a16a46488c93191231f453c8c7a8c0b082c3a446018c02181412d45d1816e14f216acd5b1aba218c50f42c985aa1742151c2a305910a161428c4c8cc7099c62745d18ec61742168c7631c450b2e165866305a23512426c2cb1a81212e1658d3e8ecf37443b3484993e6158c50d44f389e6288214dc29b1429186638a86730f52186240cc0151031211e091811b105e1f3234ec0210d39207e50a810f01a6037a10bc20d042d17b643385e10bd9204643987de8fa721ac4084009932e0022361c55b0d851d7e15a87d28ccf279c50d85630ebd170e33385c280ab02cc02a480d882e190a320c67f0c81122e2ad848a84a3003412846e18a9e274a313c327103d014e02986e0885310a431345378a6e288a32cc659143d114e2d184528bbf177c50a410581220412384c7091019210e14e82b10e6f1cdc50d4841905e20b410f483f93c613da41dc10714b2040241ac9c709d520ce4f384ea90431c4c27243ef87de0b9240fc4270db520766e787668623289c49a83109037096c27e48198bfe1b6a238ca25099611c42264817944e21ac4e386df8e161b7a409c86b102520563148643043914164e785049003200434982229027096c408c9c70e161faa210c42108460872407c9f313ce14d420a8a26901b178429340b7816e28523b4c1051496041a34bc6970ed1202e4138a1e8dc302cc0bf86e0900f09843b5839f03ca30b23fcc7f90976288a402c105149a04223b2cdb7047b1d946e5823c8fff024450d47fd8e360a923fdc74509610d5e02c83568e371c7438d821e8ff336b41f38dae824b008400f812514291fde23d8ac30a7919de6d286770ecd1fd66ae8d5b070e28821c5c38b14411f9e44088f8877320a41dc47e38c1e182c1d347e18d0e24b44b547db8ace2ab42b7454f8a9e28620aac47702aa1aca3ebc185031208723aac75514291f364ca80f312d51f2e06582208f5b286c63d84c30f3f321464d42a1942a2e641504747887619b63b1866c8e8b242450f424f84b620b42af40098fae0022122c24f048a28c234ec2e10d391c8e23180c108d518c674982f91d210cde19b8a1a8c27286c2f78723062d17d643d887f043d149e43f85ef09c10a560888113052a0b8225cc6090939125e25e84b883b3328424b8c7b1909053626681d9029a088a1dbc90910e61d1c1db821e893b21f448e841e8903101443e841e88ff21cc3a2420199221d6c64941fd851e07220e9c3070f3d063606985e4830f07f41008a3081a702c4059821c80eb36ec7248dcf1c6a1d9c037c7631c4100de274846a8057285451285290a56149c289857f0af215cc50e80d300de17d44da89af136606340c3851f0056136450c84c10f5a00dc0e68075044202643f1896511f50656307860b043d026651182f50fc900ae0c3851f02be1304309860907aa112c0ca847f07e211c42408a1914361cdc01d8037012a072c04c802b08e6041c2008a20831b26d44d789b30afe15cc2bc85130a4e14742958a19143a063430587d8831b287424e87a9045e087c0e8818d0f3617ac0e9829d08fe23bc3d38232831b14f40c686308f6703fc52a81008f4f025445f46278326189a394c5f712120f4a24eca1d0c1e1f6a0e9ca1d0f521f3411784d90f3617ac309860f14360a7410f81d312020654202849d089611dc23884810e1a28822fac13f14490c7645d88b080df1f9c294851d01a615fc50e822f0bea1ca4307860b043e149c28987e1144214ac037882d0abd01be3d388030ffa20140af806d00de1ecc3cc819509ce11fc50d87cb063a1c7c06485e90ae2088400182230ee228623f3c5290a3a034c2bf8a1d045e17d4394860f0c16087c29385130fc2288450a852b0fca1f9c3fa81c50f4e057c037819508fe0c7445e89011212287a3fac5290a2615fc50e80d3045e17d4394860f0c16087c3f0855f1046287a3f7c71f0fd7279c4e047e7845e087c510806d0f4e20b42af47a789ce1e9a3f0c60f045e182c10f8a1505f61f943f88a1e8beb28543f387e1045e17d4190857f143a149c295818714321c4c3cc89c08fcf04fc51247e594460f5c52783d08fc3)))) (q (q (ReplayFast.packedGroup 6 0x38d24d6c85f0b2926ae48a84388a1f143c547844290131ab41cf40f7828603da1bec37d1011229650e80b5114926a60ca8874934f242441388fa87af356c3fa80e506be0f5a4d2c4151449268e65a82b693433124430499f830a22824ceca1d11f602dc158830a9337102c62049939aca24824c8c0b710e9262e20289009313010c28349879b06170203ac5d31b4a01d24c1c39f18e12606268875b8eb625ba42fc39f0b1d0b566ad8d5d05aa217c51944cf88620d26267834892fb34f46a749798b1e23824b8cd65124236321c1cd5b070635721a2c3451381245661f8c4103f608dc376466b98e2245203ac0750cd51c860378e7f0e41245663d87ad190a24524b4ccb10545259e1cf8c7119091c8671a8e4908761c824b1ca270e2e0c3a4b0c0fb146112be257844092bf139c51041c9852e07224adc091021a0dda4abc2ad02051836107860c92ab271c43249518b9e20124a7c19511f5253649f859a9297242441389029293273c4e68a32928f1e942b644938f8e124c55f847a928b0a44698494395420dc24a0c92913c61f7a49fc5970b3124f63f8877e91a7234c29b4821944e271c410424d99220934649493b8f9213fa33ac44d0a1e153c33a49398ef228ca3a7c8d30e9d24de4ed8a32924f1f043d14925943a19cc29e46f5985a1dd437a490b886e1c82482c6970ba523b612682208b3f0cfc267859e8deb0e7c37e877c8ddb1bb437a822289ef158c2ad84f691a3324464d46af82a208ea34fc95512b228ca145ca1d05161a7a2cfc33d06921aba2a1c59f069114fe29f85431461201e2a784448b83241448585c08efb23b446888068567242c15942d3920a242c16945d9921624142ec427191a223b4138477b92161df2335c90b0cd51666482859888b72344476845a8b8b24142e2435b920a0d6a05cc8d10171164646888ed0b2110e646888ed08711dd6468877a895f234447684ae8ed7234447687748cc72344476876a84c32344130425991a209621cfc8ed073d0b1e47688d1058d169e47685a6801723b40058c6318f10afe48288ed11a2198c15f433d92160cf21a4c90b069124864828d7a923f23b4630486191da317a2bec9051af9114622684510af90bde513857d14ea138a0cec19d05ed19863b886608a3f04fc28f456d8ada14ec2a788608ceb051427c41178556045c08240f78a1e19d422280f70a1d0a46476890511a2351c1484721921616843904915993a319c2c74911925213522c9c59305451f2e1ef896c829f1f0c3828624807b01ac01e87ca8277053c09d851e921b289c439883492173a444248e92920b35c44408d7291ef322c0ec48f382be21244a886b286970d2c51048ef8a8e289c2a7841d15ae13aa126c777049a286a306c13f0c1923b662a820d18ad1d7650d8c7d19121d72184cd5b06123572474c3f5143d00e601c8220914f38c46db88a691cf01bc71a462d8cfe13520c7c18f0c5923862ca844091bb32441248c928f3f09346328c9318de1e7a46cc2b103160a3c05a857f0511235e4688ba90dd209822afc21f0bea157a150c2a111a32e0c05b8b848e2b31c4642888e841b083438a8a1c919b212c6a948cb8a8e106c1a68a750af91eee43d87ba8e8f20743a348c990a60872415c8251056087a463c70f0e22087a460ca2312120e6a2e1c8290b8522f634385088c73286c3e786388a4b010c29248b7944a088417a8318915f28540878898915b00f444c48ab943a1c4c26c48a98546326c658438f8a5e14a41c748a7847a3872452ca1d05620a3c185828714320834187489b913613f2451c13f08890f5e351872a80cf0f3c03383d69143056c09c42a38cc60a8a220c66308810ade33182b68b5f198c2d7426b8cc609aa148c6630521227e5128547082a113244ec9e70e1613f21f6ca23138e0fb244dcac109ed15162a285489133285401d85e48fd721f43f5466d909221f44e045c19a76355444b85b31afa17046c885c71b4a1a5c6dd85d3103a19b433548979aaa1d02187ca2710e60c3a44ac0590d11224e513889190fa13f2355cc9f03b2130c355475b87be10bc22246a78eb628620cfca1b033e2a943534703987e1c0c620488f993a31942c7488b8e0a1e6a443c4551c5121b6373849c81cb356c6ae80e50d9d2186222814490a304cc09b86488e93242450f463b800a088a290c71309910dce37d84e700f211b219ac07d0899027e50a809f13c60cd450d852f0a5222041c98a23143224a43ef8a1d0e920a3a16fc09110090956417886c814f209c4848582814728841b98a4d04a9027e5108a19143e285405380a3066a286c413852f0a520e4c511847f016e190400088810a420b7c4848851032a24d442e881113b2183c30587130c760dc448084050b06145c04f8887144a000c32082b1051e0a240c5896b12da13cc1ef846d10c20c62443c88712f622141814887926a027c05180a712ea25b4279846302be14240a283f6910b1e943dc84fa90bb25dc4c7897490a32874302828e8e2f1c5c38c821e8c631e943dc87a2866b14bc29488810726288c05180a500022174442888b1432221c4f38a230fa624d46cc8335032a2ea43318c7b18aa31942d38a19098616ac654826b016e2e0c12c85a304ce31846398c89193e32d415b82cb0e161bbc4f38a25068238547148a231ae618c425d8d831b86) (q (ReplayFast.packedGroup 6 0x160c4d289011752101412c8d47059e218463a85a91a620cf450c811f1432306c1348267001613c46168c35143a287c48488270b062ea412c82cf10c231d42d48ca91a620cf4480840509e626944d380b71b8615d453b8e510232289450a8b99051e1ba41388c71191607644d180f1056226740c48685030a31944b784a107be0f6438689b70a26366407140f19a6232a460d826904ce13c46168c35143a287c48488270b062ea412c82cf10c231d450a86e904e231c464581d91346212c00585a9067a24046a38d530b6615d44d28a19144a130c20289a7016e370c25d8e5118f619ac4b48d3b0e82353c2be8c650b1e23842cb892101ee049c094816d142a12ec71489551b3203c20b6c9050a2626dc23b83d70b3238546e1891f0b921a5c51283411b1e369c6dd881d00de175471a8e4908760cfc162829f069210c47228e311c3a08f46db8d991b4103de08c84f3143a15d42788a1f104e269450c8e151b8612ec6988ca9183609a41338c2d186a24242c18ba904b20b3c4308c75142a1ba41388c71191607644d1884b001616a419e89011a8e354c2d9866b12d21d042be8d3b1a9e130c63d8c650b1e23842cb8921123e172434b8b99144a0d0420289a7016e0b8c6ad8d5d06120e0c1af8915128a363c6d38dbb103a01bc2ea816d0d0605244b783df07b203dc0728367046e1042171c4f3143a13c450f8827134a286470a8dc3097634c46548c1b04d2099c6168c351212160c5d48259059e218463a8a150dd209c46388c8b03b2268c425800b0b520cf44808d471aa616cc33589690e8215f469d8d4f098631ec632858f11c2165c490891f0b921a5c1478b99144a0d0448d8917134e02dc2cc8d8f1b4e36ec40e806f0baa05b409081230d0625bc268897b12ee1a041718e291252366407842e3904e2694512896f07be0f6470a8dc3123e172434b83411b4e36ec40e806f0baa31942618ca91ca2306c4828e350a26271c3858e49136e260421d8475028a0cfc2b582c505c60a7c0db8349187e10c415f8778823f286c63e875d0562268c4258c65144a38546a98c6f0b66321450a8b99051e1ba408f899d04e225a4342858f1a761d044b78d4f0afa25ec1ef897707b216fc207870d132623844db889f123e144c6c185c91cfe1a5c6cc85d88e1b0a543864779914e3912207cc911926103c3bc830282db370c25d8e511026208c71483a702d9241651283411c2a247c41185c91209250e3eb830a90a70a5408146ed987e1bb46204823868239fc2ed82c5053e150c21d8e491c6a01bc40e8dbb1b3236922e2c2db128516be009801510a5039e411812d01cd093e0918129049d0b2e2d782ca84d709ac16545b18b5e16c219ec26b0b610b1619e82c485530cf4154457d8afa171248fc57d1b2523662be8d90850b0a1448f426784ce247a15bccb7056d2186625886083bf077c50e449389262872465c20b11b120664658a2686db2884202805906d9148630485208c0b181450e4011802220623d0c7a114291a7600f869c8dbb104c0c084c10db91836211860c9117222c50e4275860a09d24f4c03b021e0784026850a8b7f356c1c1835f0b7d11064f4844090570e9c41549bd904e1f8c307860b0fc220aa287c50f1449255e2e789571461213e33f884e8e3b286c38e85ef0f820cda3f4c10f0fd116fe07b835c8b6f16fc2db49879b3219da34fc69f1c7d0bf6045851085cb0bf4172495185c2040a4a5c17f02f608723b5c76b0881250e6cc89869277329c4b441cd943627c43e081cc92731f04452c7050f4508ee1198061047521464f5893a909f1f0438282a4908f326c2c94807937a1c5222dcdb7054736646d040759b3201d2122c45b0545047e150884f10c2306c38a8c9b0efa09145df811f17791f3648e894a8ec72874342859581e60c2c2f788428463250c42841a39922324c207893881c7351c51086e91752385473f84bb0986326c65882a3109a354c2d987410afa17142e3869701c6360c2ec84410b2a10e461f869b0d5a068c403837081c72894513854705b626dc18d80e30aa605be118895081e3351c50e8a270aea29dc08c80b5104e0a3c70a8a251cfe32a42798e51143631ec33589f10ca6130c658876305460a1c4268685030a06246a985b30e8231942be858f0b8a16542e384410d2e17646c1854705b626dc18d898101c603c40d685cf0bc905b6413893d143a02d414789a709aa211c3e6868502de05b4452830b053a0cda415c82b127a087a4f9c39f094127b650e82b1041609f24f4cc650ed52796484882712011d8e14e88430bde1d8a4efc91d0dce23fa4edcd8d1b4e17746dd8db7103a08f40378e1d1c6a38c4724859f9c8a10ec218859e93af286c4f885f10f9e073632987368397073452281ca93a7213c43049219ace24824e8c29d09f5273e513825b1041272e037877a937711cc4dd49c9885e105441049bf8226289420a853f0631249e33f8926937b23b464d49bb8a7e26da4dcc3f1136d1e7e1cf80050f3e07ea08ecbbf023a2ef24dbca25089a297c22349b3856a0a2207bca250222044c07b82e093630e9c2684763843e05243b149ad84720392476c4c318f920264d6844084933244649824911d918360bd860c8e770af407f473998fa326c44788090401124639c873b0a65077e3e184908393077c0e442d185a2) (ReplayFast.packedGroup 6 0x34ec3a08d4f0afa004450e828f05020a742778a25144e39fc70a835506c60d946ad8993123e172434b81491cfe38545128095066e1dec037881d1b7636646d24149840618e43bd806f103a05246dd4203944a105450e883b0516044c0ec40118e0e00420a4cd991b4900465128415068238546548a1d051a09fc10980111432319428a8c6f088e1eb44438410821731ec1368a1a813f0b1414f4049904e25ba022ca1f1442137c2778a25082a038c0858a1d051e02d40228547113e11141a488af0bca0c640d685df05020fa41f986a2808b257c0858a1d016a286c51284151432130c63d8c1b04d2099c6328c731912327c6168c3505420b3c4308c6f0f5a0adc6548969109a0a3c4848a2109be13bc00585ab0596370c72880e3029201140a4895f0216287405a8a1b1432130c63d8c1b04d2099c6328c731912327c6168c3505420b3c4308c6f0f5a0adc6548969109a0a3c41389091442137c277800b0b560b2c72880e306c60d940528349013e160c1c7810700921f5a04fca1d016a286c1b1836509be13bc1a483671c2a370c25d8d8306aa356c2da835b1a8e354c3a088d90b921a5c052828f1212289420a8c6514320d0473f8383013e39fc50d8367195228742618c7b0d36085c1cf828d0b1e1f5c47080491b3234f408389d705a5027e1b8854f136e221c6988d990b8101161a48707040614bc1c78517013e1d34222821d035a011407042039c2a12ec6c18d471aa616cc1ad874111b2172434b8a1d051e32a450d8a25082a28642618c6518f639fc1018e150976351c6a985b306b61d0446c85c90d2e32a450d84c318f6289420a86ad07060e7c14e858f04fa23846cc85151a7a26dc22a82d284070a0c6c6811911c2163c1cf8c3f18821a6c10183710a9e2a8418c82370c910a0e73f8e151b4e36ec40e806f0566387422d823c8293360c4af810b143a02d450d8a25082a28642618c7b183609a41338c6518e6322464f8c2d186a0a84167886118de1eb415b8ca912d2213414788271212288400585ab0596370c25d84f31ca2385407185e30292038c512895f082a28642f18d830216287405a8a1b098631ec60d826904ce31946398c89193e30b461a82a1059e218463787ad056e32a44b4884d051e209c4848a2109be13bc00585ab0596370c1a084bb1ca238541b1836506aa351c6ad8d530b7a35a41ad88d90b921a5c374834906ce0eb42c1870b12aa2ea423c8e2906e22e642e986ad095e251408c89da829300446a38d530b661d041ad88d90b921a5c383826f04fe190414187d7053a08ac1d689e510ea1c2c4f3896f122e246c409847912f625dc0a486810daa159c1f2809505fa14da1d6cd83143a12ec73f838306e2085c22e898700dd0e0e6548a1b098631ec25d86ad073e163c47081191b1a369c6dd881d00de1dec34989f10ca61a0c33d8763025220aa085c95f104e242451084df09de286c51284151432130c63d8c1b04d2099c6328c731912327c00585ab185a30d415082cf10c231bc3d682b70596370c2798e5101c6269c33f86470e1a240405b860b0c1e2e644b78ba91a8e204c4bd89770dd20d241388e7f0706163c2c9884d1aa616cc3a0857d0216151c22883a30759042e3a08c2d097638546c1837111b21ab42e484af0d2e042a1d6c3ad0ea9117673f845d0ef51c3630487cc8d17278c40888fb126224bc0ca466b841a1c4c298464b841e2282323ca1b0f821c1423c45e38a9e271c22845898422022c2c445d98b2623b412245c58bc6234a1ecc0b507b116fe4268d528b0b26b40474581842216222a2c2990a8911e650d86470ee211e22b6c62f0d150d3e552834e823334f408c8d3089c71c14330853a859b128440342a985520b3207bc0f711a112a614b85e488f30d3c552864a88bf1eb44b4445d88be117429844319522138a208c9690b890f66147817d13650f5e12c82ce878335a446c435f9b32166a13bc0930a2109b650c8c65098625e2071c4a901c507664dd8a248333369c6dd4173987e07fc620411988ae24846a38596821736642ec40e39a62287c07184bb09e6394408c8c1b04d2099c0058dc3134e2424413898b137a183c30480b70c1624047148ba9142a2e645108d470dd202e446b84f109be1df44308c7518e219fc2d48c8b03b2134418f85b104b62864632897b07be25dc2508349100e0adc4258d530b660d7c33f831f12ee28941ef897b104e286448489011236245c4d380b7082a1c14340838307ae042c48488271202246c48b867f14320c7c4bd89770d021f043828a2507be269c305860f09a2096c6a389bd1c52262c6e184151a6212ec7288277016e18241368787020614ec02d814502e6066436a8445032a0f941e087f1118109de65384fb0b0225a43d285851a761d04181846104ee353c2be89dd0aba11e444f83fb120a1fd44c943d78eaa022c2b6856b0f4a051423084450a8e14ca1afca1b18fa103c1ae858f06be164c6ad8d3b0e82353c2be899312090e0e48d891714321a0438289cd1542251c181411f8422047a1a4c10d0222043c4df430992122304178caa10a710b8e14b847282db02443d9411f94360af417840f798fa286c39c879f111d038e0718a2081e3266c61f40e3943a370c2ba8ca9097613cc7288119183609a4133800b09e2137c6168c35143e269c4848827016e))) (q (ReplayFast.packedGroup 6 0x1c4c3d48a2509da28541dd807b1432289c0f4871309910eee02c875f09021ecc04a886b068e195c42482d3069602d41dd83b686971cac081810f05c20be61f882ff08d907a650a80b7143201ec51384ed03d2286c0ae886b068e158c39182f900f6289c50c886b0c02208217cc059057a0b7c27f41e980f6289c50c89c703d20d52041c0930326020a0f4c07b10d6289a03dca15143e13b4512834b05f214e402c8a190e0a286c15e87110e1e030c03d88770772242447d8901016e101416f848d0156054427f407b8e0a286c15e87110e1e016420d84ed0ab20ee4433890911f6240405b840506ba02ac088811302a2020c0ed81e900f614fc22340ab820602ac170438d871a1b3a17cc2f9143d15663828a1b0af2156433542f992120d2c22e805914321c14387871114360ee415e886711f6240405b8195080a03fc00082f88b3f0254402434b942a0d2a246c05909da02aa243c487091a173a1a5c34b143d16661708221011a20121a5ca190f520d2c05b80b509b10d2e50c87a90a72016451280c309da0d2c0c0867304f60da407480ab05c2020c26081430a1d01ce041844700f601cc0ed434b880a219c2084335866a1112055c0ab0695020e041807903b51596183887884f71a2413d436980b20d5c4e88102815702ac1b44553860a0da2018c0b3006114e6433870d143d0e2e1c582e0818b285406287b280c3018427f45178f8622920a7c609029d14561ad85c6818b1014062438b87161aea27fc181090717f40ed447d90aa087222ec86708a9075650f89091432245c0d48a190e0a1ea450f862b0fe2059428381d50a59116e418874512010e1e4e38370857727c43a740c38186289c15d88731062287c4848901080a160c23f80b7142a28942098a190e26271c1b6835514361b0c0ae82bd0fd20b7c1f880368707289c389830e86db289c38989c705890d56513871f10650d1e513871310690be604981928193032405482f8857713b406182fb143e24244bf82bb00b2289c435882706aa1c94393825b0abe0d1c1c14355944e0d54499893513510d561878a18868f101448042bb943e20a415d42f982ba11a2179c29d100909ee4e880fe83ab1a3429d84e310b21a02061c0c3143e242441888671202247402c8405144a28540ea82bd0f66024c26b860c83ab286450d870509da030c4338a1f121220c44808405123a016417e891b144a106c17d81f7142a1fec20380b7048e1a241ab878f012a0b840e682d305f20bac0ea8264848f28644458a1a8187030c20d8a24818719cc06141a98c161c22061ca1f12fe0bcc4338a1f08aa016450c8a15121215cc2bc82fb09da030c1798a190afe222a061ca1b057a06a4106870f0e220ee41aa852d11f60d2c05b83870186154c12386ae8353219c50f84551432101c50a89090ae615fc2bc87a905f609ec27d853d0c1606a431e83b906aa14b4480834b122e246c43183870f720d1a0d4ca190f5215fc27d827b143e101c50a85730af20bec276853b0352219c50f84551212209c208852d13160db448b891b10c60d1c1c34455923a182420f44519c520d0435f439b8a721cf41cd42f38c8a2892178c37105e60bc20c9c19b032507de0fb8a1e82570a740954411921210421c5c47d0715104641389008717120c4ab437594360af41ba438780b20e2c1c3895687cb1edc27d43ad82a611a21cfc15303b50e3e2b2856f1586286a1c1c30506d10dd650d855b02ba08ca1b3c7a9118e14f21b2c453065626821b1c3070efd0d5648483b91315030e4a880a901860dd216fc10d05bd0bf605480c306d50b4e0a984770d650b3605480c30145064e0c9821c8597319463782cd14310b162758ad709c90416086810484f709ec2e842bf99360ada159c2531361004600884f114410a7e3cb896a851b188450d428b8be2159a141ca151732235a13ec20d04f90a060a2875884ff006c00c801d0d6909c66b4857c84db23842618a18842f28642c884c311c1080e3ad896a8023219c00841a78f820a6c27d414981ca08dc047411998de1eb2085c5f11189011648d89ef0fa213fa008ca1509e6286c00880450216289a022c95f008a0f7c33f8049143d042e38f89e7121a2862008c01101c6286c40b8a18802328742798c1b04d230b461a8011143a0a3c65484f31b8612ec60d8269185a30d463d8a1b04ce002c0d3895f008a39445128e150996134c1ef82a10682105450f8d31059e029c41380b510c22ea44b9896f18ea28846a386e9136a24a44998685191216a42778e2901e62e64138828105161aac19e85ef0e2a0a7450c8c65021607644d1831712d2130c69e81190b2e1fd442586a9112e247c2da8599188215f46c785c91b4e0afc34b8dbb1b6e174c40e823d0291069e50d881714310046513895f008a39441ef82a1143e0b3c41380b510c225bc008820d0c8105260378e1d1c6a38c4360859e802328946988ca9143631ec60d826904ce31d464486ab1346212c00585a9067a351c6a985b314be134c2658a27082a38546e184bb0022069c61f839f0e2a25a43a0810b0afa046448f85c90d2e052422a89b70a8e360c6c682828293289473f8e150ef6261c03740119952286c63d8c1b04d2099c63a8c890d56268c425800b0b520cf46a38d530b66288450e80b5144e39fc6e184bb1432319463787ad12d2) (q (ReplayFast.packedGroup 6 0x278c49482e11022050c511844b0b5e1224247808281d702142d780eb0ea9020e18c821c80fb13b450a804105f615fc50e8713013614ac202887d123a016417e807d13c605b42bf807d144a247448d8917080a285402082fb0a52144c2b98579045e00ac3068a1b1252278c02c887d143a1c4c3ee88111446287c04488270efe06540b1849f08de0f4c11f806307ba0f8c04187b282db034c49488111382288c50f88270efe021c04a85af02a3135c23e4087943a1c4c043829d057a1cdc2b38a1b0ca21cc40ca8540810f040c395832305c2054427f4083855a28c203ec04109da101448e805905fa060450a809b0a3a14ac2bf8a9302da15fc50e8087008228544d784ed080a247402c82fd152615fc28e809b0ae615e403e81810a562a4c2e08a2480fb034c041807d143a1c4c3b48103012a0a7415286bd0e6d05b60b680d30b8228920b6c05909da0bec50e87130106286c3f589e7144a0b4c1a582e1053a287c3b48095044e1cdc2b384630e620c142a084fb0f7605d40ca40d194360af40b640878c1e182c12d407d82260e2a020c04100fa288c3a4407d808217dc510809b0a52144c50a8749079e019c042802b09ae215410e404190fa2a4c2bf8a21010e23ec2588a25142a144c26080ed11fe026c294852b01a214ac294809b1526144c51284c101da034c5108855043a02044db844500fa15fc50e87130ae615e416e80930082286c48d891702c625944e0881108de288c3f283cf047e0fa406780fb04421e4c51840d190aa034c10e8a1d0e2616bc2888a230116271c299896511722702040c08d0101021e510809b0a262a4c50a818710aa021c10e80c3944a130407640879526144c4db8a250982111403e81450afe28743048a15016e288438985290a5615cc2bc80c3010e23d42bf8a1d0c16183c04a82dd012622fc50d81c5032a193418b878d04b6220a043c5af0a220204511808b010e271c0f3856b048611c414a8003009e1e444028661020e286c06882ab03b1030e51284c10afe287451085290a26147429585730af22a4c4c5834909ce030a1a4c9b7144a1304222807d0c12285405b808104860a5437c41878afe28743048a15016e288429485130a562a4c418849b1316061c2bf8a1d1062262c5108329094a126c04d85290a2614742b985791526030c076821c830f03b426b808104861e7437c40ed91462892061c095142a02dc0468093008203b450d8609142a02dc389868b088a11c412181450692000c3b0804f02060a6c14e84e3119e030a076ca230fca0f3c1f489b7088a033c07d807d044200ec3b0804f030e0a5c51880ed05c2142a1fdc2dd0b5d0c6650a80b3006a28c42e784a884872894260831881372a4c294809b002e005451084d70db5026e04d8a2305de28920b1ca1d0f4a1edc2a041618076035a06ac7b90f92118204dca1f0c02027404d851d0ae615e45498a2101aa15fc50e860105f628941778873082228644f1890910e61f7c34583ed126223d430a40d58df60dcc27387af08da188450f809d013621cc06a8889080a104206ac09d143e288427382cd142a0b8405b890910e60bec00b8a2505de286418483ed11aa022c3aa80d507f611cc1fe829702c61d840b082430441188643a8a1e8487090c34e46158bc20eda300c5290c4e28822b6c64f0ad907a60f48a2683ab0fcc0ea453995aa25b2132c53910ae09922f1c82711fa285404487288bb331bc3ae8c8b0d550f4650e828f1285017602e806307a1174614d820d04ba14f22e0c1590a3d0b1e15085a3186a268463882c7100e28622dac71109c1158e21c85d88ab331f43b5453b8d3e38f222dc0930e750fe617a85fc87772ea4374877486db1c1430a410b923a042a07fc0950c4603fa16bca270e3e1a620e7c71f09f900e60e7869500710aee513887d07f1091e02c836906ba1d420fbca2713c6224a0eac4d305ad045619789c08187286c4f383171186057c182846280f7286403d842f0706106c512407b9432030c03d8a2710e60db203dc07b143e2854433845508b6101402c8a25077601ec50f886708aa0164484883111f602dc22d891b122e10140618a19080e28543d4870513e207dc29c853b0c7e18f40ea819504f60da43f88803012a045415d88c303da2614348824708c10eee50d82bd0f66024c26b860c848f1edc00340c380f6287c50c8a15106213b4123847f10e61c4c4e380b70c12116c2028a2500b2156403d8327143e20c4123847f016e286450a887308b610143048083143601642768a250e26101c3d480c3122e246c0fb85390a7605140ea83690f3a04341dd83f105a614342234559921a2124169834b057a0d5450d41d592361a3c0ea4247944e289450c807b064e287c484883110ce23ec05b8a1508b610142c1808314361c1402c840709da245c48d81f70a72091c3c7889506ae02542ac83ba848f01ec1938a1f121220c4513886711f602dc50a845b080a160c04182468ab30bac16945398d02216413241f78e0a1ea450f890903ee1fc43f981950c7a138c29d85bb0d02261432c45178c12145a246c0c106d50eee08682e1071a0bfc1b5408380b213b40ae835d0fd20af4245855b0e4604343d98083044107a62ad831a80f701ec5138a1903d210bc435882083d301ec5138a1903d221ac1b641e9943e07a403d8a271432) (ReplayFast.packedGroup 6 0xb6c16687df111a01f216eca25083602dc16e80d883ef0c1c0fb42ed8f2a24a40fb42818c9e0bb418a82808ad702dc50a828f0f3a22621a6c0950e6d03260648a1b144a15c4511834d0b0215b436e88310982104c05b8609142a0a3c457859b142a0a3c457801f0ad5166e1ed82f88b03153c2a38354869b15c45118a250ada1304209860f10fa17d44408a27069a08bc10a836f144115c60648a1b144a13042b68a19102e104c50a83d9042608541b78a208adb15fc513887d0c1e182c2bf8a270192286c12d87528ad700840868041086a0d5c51045639092187a238ca2704de10c2064c5630f2a062c157856b04161824307860b016e289450a802d144e1304209825b08e2153c1ea80c88ad7158c1578795016e062c3048a15005a289426084130ada2864307860b0ad6289c12d83828adb288c1ed80c9942a13a4064822101062882016c1e1009a043c01d802d0a1515ae05b857f0bf628522b1ca250ac615ac10a82130afe130420d8a2106df135c1b7456b8ac615fc1ec8a14807f087401f851e8acb286c32888790e6a15c22b1c7950c16289c307830703ed0fde51282ef07ed07a65138547082a07a221ec55b082a05521afc9e3087a2b0427e423d847a0d7c6dc4553853a0ad411945458e2628622a0c6710b7114e605b8795050d10c65138431081114c6512841505f114ae47c8901016e17dc02042f9944a08841f882f88a27096c0ce4511857a01640ed4243944a13041ed4041942a0b840208220819300840ae80c90e461b0c2a7824283bb050c0ee81ca8423083c10884d68a031c7c4934285850a30fc1338269183629bc62042ab88ee0aaa1b6c7c306d913e62b18a1889c704842b642f185e2288a0d3c1a71439091612282c78cc60b1a258c1210ac9032e33180ca86c704a41b144a987e61512252c5c51445126e4cc8850891f213c50e448990d224f223ec86b12810d4651383510a6111c6513850115a61392231c7db143508ce1198a1c83230e540c84081816202020eac29903a90d3e50d834f0ae103fe14e80fe888f10142a9443f8fee2872091c32910a9039e09180e684af095c6d6436586ca274a21ec83f144d0ff600e801903f50fee011801f03f50fbe1ef81fe87a7263431a43b7944a38544e543098612288a1a2c46f06890e2e23784ea86cf221450e434b92fe19a44b743498ece36dc6dc84bb1b0a166a0e7c1cf144d0cce11c84da858b0b145134321943a18ac1b3431d84b6089440a8a248633391473e890a85c711b453284688557285423a82e105560a6417143178056106c32242f985ea26da12bcdaf0ff2095a16eca25011602241f88674859b10fc0a1843d0fca019c2e642ab9132177c1f84295944a104c239832c851b04342ef427385de111a127c8670e1908ce23d8abf054907fe29c896e83e70fbc10e4191810a160202bc21d0322015c0ed41e78bfe071e17f8312838b286c34087050519067633986a4830f268419589d282eb04240818095080a279c43e88be8203236c4718a3281f72654494833281df12ec6c240eb85f20882068ca1d0e2617aa065c2c712d102b6177805c81531e9c08440a39b7208f204dc08b0b4a13e204bc3590a15020e15e82de80fb1ed450c402b80562862036c2cd0fca032c05680a280c3285434a82e10bc90106044875480572884020857f143a1c4c04d85290a2614ac2b985791526285403080830152288c068815f0056026c042808900f900ae51284c101d6063c0a8822f005601b43cc844b1142043450f82fb143a1c4c50d888b0bce1f040e587370ae2184c07780950eee0ee405783af01f60f743aa8a31016e0c8414b809703fe136424089171236071c08087ab04ca010c02d86810a0607cc36940d18152288c549857f142a026c294851d0a5615cc2bc80d1031e054428f8a2482db21f43df40eb8b5e160404a8a1b0f820c5a068ca1d002602c404080850b5e160404a83230d6628941f8803b021e226440f829707d211ca054ca930afe010443e8a1505f62874389809b0a52147429589c70152139c068860f016e182c075857f143a0344305860f0a56026c0208a1505f614a40b6815f143a02dc4e3887d02ea160404580850be6287a0baca1b13ce1f0439b80950b5e144404585f3143d05b60a8815b1026286a075c46b08c60c140758081143e242451283f1000605b41df85f305e2022c2c0864682db00ec0018013103e1ec40458085033903ae0a8822f049e087a068c875143d02a64e3887d05f628744f18811126224bc0ca8a1f12120edc20f82730bc20c72041ca1d0e2619fc2c5407d80560542030c07d09da01042bf8a1d0e2614742958a9310fa0184549857f0af215cc29585130136010450a807d0a3a020c0c08a1d0152287425c8a1e815302a42e08a248153016443e84ed015221f4069815101d610d44138a1e8153034c0a883fb0b5e025445f830506e61bec236822710a5018651189c701a2279c2c38a1b015205744f38a1b09da016415e823300c2199a068c9c112ca24cc49a819511f1021e4f380d0810721f417d8a1d144a020c25c8a1e8107020c1178a1f10fa107c413860f0c160d8c0ca408381a6287c41389010bee242451182f5010603ac0a8408381a6016450e871313c621f427689290106270404a8087105a1dfa041c0d30ed2044c50e8a250982))))) (q (q (q (ReplayFast.packedGroup 6 0x12aa11ac705046909de3eb863e801b003413b41f783ee289a0cfc70f033d04b609684e286471304405428d851a285203cc42300f10a0610685388243048414042d785ae289a09cc17b02710c6e44d8a26861b0c6c513425f904a097a183c1310c45061e65382a10b46099c5d483070dd2061c186833b04d61c144d183230efa1e6c60d433b861a0cea1e3c827078d080661a8201134110e62d48438867709ac19d89a288fb0a3c300445b934609aa21cc51d04d50fe633483f792fe0ede413896c867731d43ae433184b2168a191cc7518e223da126ca1b18f6130c2c94201849a0ff43818200861b002c63a85a885af24a416b430797521ba405c426d8826173209cc1590271094621c826c83a738542e486970cee0eda06eca1511d203720d5c1ad03560382009ca15144a004a073c3f702a10196305830c8027183c305830710fa039c1288a210026278c0328151045e0c32032c3070002087c19d84e303a601940a283f71446271c50c430d832a21043bf40e78c16183c18382fb04a2106c4f1830d143e182c307830705f6000440180e7144609440098a210836151c061430d832a0cec03284e3028a111426040c381860542054c103080a02a2032c54f10b60194511426d84da1562128c9290c5a287a115c05908b5004e0098a2310d6278c115860f060e1f7c50c40139432004c1fc80b70322286c50f8251125221f43ee89c513861c7c00a800d04de19fc186425186460942186c63506061e943db84fa8027064450d800d00260fe4494808505b6278c18680950b5e146450c847d0c1e21f43ee8565032a0cc417d8645079d0c360c8822b13c60c341298a1b0e3e24a443e81950fba1944258856f0e6a2862322c5f71201159650d871f12521a1c3e0856487f3209c50f41c58f6e0712076ca25027e05ec07683f90395142620a83d4892f0ab416184968a07287c28184cd05f61f120adc6790a121cb427d403f831e056c01f427384e628922f6c7170bd9190605a82b105bd07be4b281ee86c702d43f44331825a0cc41b1418d942a008400f82e1031918863108a268b2f17c448e88be8a931c143d28548862724846a38596854f0c04189411b8252046c0938a1d0cfe0654153463f8d42228410e4639816e12241524635931a25dc4ba4323812a024c191462b926a24cc4b2894e8c4704f435342778d4209da1a3ca2710d60d1a310c42506a118562d98d311095184e17d85068517279c145460183160dea2dccc2d0656170228ec5d9134513f6424851d09f9102615e82b50b710c6e2048a93063517ce37a858e8bc319fc4ca89748abf200c2af43338666095a253c4a71b59173617f847505c5171621a87548b6716cc6a38d52859f0a84167401785f61112007c00f002e046207bc0f712d10466137893b0c2e04622e0cc35134107ae4d182b703d6329a2dcc7ad127513de43584f6864b0c9450e45a58042008c00e8a250a8e14c206dc9290c5901964f1886b138100e606d80650071164e6448c9e8ae3287405a8a148adb289c10583508ad730fc62086f10dee28ca2a4c7b70f45150602881e103b50d7e1af8a268a4b2884180888883af17c448e81d68a3f088c33085e90ed90d46513855b06a10b9e38d892685cb0b9c1724499885e12643e540578bfa015a27cca211a8e03942de44dd91fa2b4447d44ab98ca13e2253c1011b5d080646e84a70401122605a8a1486cb270c4ec84ea859719fc4ca896a845325fc114424584b6224a002c77d18ca163c1508365059628642c98245049a080400281fa890b286c0ae8484828320bc0a0440b988230fc6488c93049a1e0420541fd844217f401d81fc87eb2384144c24d05110ee66c6858513250ce6513846b1092224218aca150032007401d803911310bb61ed859b05bb008402042cd816e23e2153c7c10ff90a4e512841508e6112a144c4c30402286c00188dd04410a0608d83b90a81097e49584888453209c11442358f521f8c49342298ce607fa034c92b105a25ca02fc05f00d208d20f7c82d105e258a0f5c20b02332864632811883ab0a4c2a4419f943619343e08661069d05b626d800304ad020643389e480f3084c28f40618c1e01e451380611436279c3ca860b04b6224a030ca210c1228541478123010212ac05b82b105be01842b5879509ce289412180eb05f2153c3614081816e062c26e820704121a8426b84270dfe1304512407d920e1a0203cc4250afe15ac05b818b144a090c26085470b36008450a828f03aa288437f8327065209bc020828907d20ae415386a3052a227c09f83a101020542030ca2500f2289c20d854709821e5c3c780b70f2a032450a860b0c1e232c1d38a1b066e17a44f88653051e15ac0c58a1f104e26543ea8693033e166c1ed822310020084020895300c20fd40f581ef0a4901e63ca80790afe182c30781f680f328542b580c90f2a02dc3c7879705da289426085470836287c03c84b910fa209c21a88cb132a286c19c825f012a166c02d810d020d01e651282ed0836151c260856b016e062c03e82130a3e04fc076832d05ea01e4020407d816e285414782ed143e289449484c10ad61e543c38797031601f417d82ef143208a411280350502182c0b6422985b60874137825105120fac04a8229039901f6512841b0a8e13044f18445136e28640a282dd006a) (q (ReplayFast.packedGroup 6 0x1643828d471b3211346988b9917520cc43748e511b86361420f89010c1e182c48782f3144a288c51385470862351c63d8ba90662286c26184ab0f521c142268b9912fe19cc413896d068238a43748e511b0a38540e8821f045e18f437c82f503f602e4258868f03d616c430a835b0e0e286c6c28a2301160ed42b48dad0ee61c0a383c3430772027401246f99a8e286c3828ba906621ba45128a23144e151c3d48d85079e022c04d84bf0ad207e4370877313aa18ec2c283ff0172074c13a813309b50bce45f8171012a18ec2c286f904f602e40e983f104ae0d841d641c180c60bcc27d403d87e20dac2348153044200f404c4025944a10542a38119004a036440f81c105d90ee62a78d3b0b56353c34b85d30abe0aa425a843b1c92239c40e867d0b5236bc6d088e507711c0e2c281d2871f36bc4598a1b1b5e136c45a8771071d1bfe382860f0f82189237dc43709691be6087804d01521bde1bf829d09f51bd600183f1136d1b7603787208d93157c33e809f0e8e12d2341c34100dd176e70e85da8bab16ac6d086970b52174c40e857311ce027c724843b0a8501be03785d48bb701bc71b45cb9b4e36f22d5cda50b9516a66d28dbc895712ac2d5400b801616aa2d0c4ab0b5115de00585a88ae739f42ed45439cfa150a2afce7f0bb5138673f85a0896b39fc2a141f191f207c447d44a9880a0a7425a421b811613820e2c21b03890c1e2af821e830f0e9c341412d8e0a0c1a05fc1871439003605f800c824f049c09641d58aee0752250c57309510ca637a8a1c80970ca402541858846128203cc18500f1108e0cb84228d7b15342a585cf07950d1e513886b068d04162028104868f0d1c4e488490bfd1aa6323816c8d4b25fc3d486f68a0b1eac4bd850483a739fc50d84c318f612ac2d584b1049a16c42de835b03a60f0446685af18ca31ba054c10f009a02a22ffc4f10d4917ee5cc86dc892b1aa404c40b981722682215c35b0b910a9e21582a68643306c0cb402d83020af4016423b8d921252115ca1b0e0a1af2090c1210641079e2bf85fa815713b426e8901016e101411584d70155077e30480b705bd066e22a887f08aa21ec12981de81571014055403180b2066c1948030823f016450d82bd03ce286c0ae811e83cf079c50d821302ba156c278817b041e08ea109c5ff054e0872032c60f0bea01920e2c1c5143504e610981388b5f286c63d84c30b5d12f64a5851083ab12f42a683f303a9177e51288b70ac603aa02fc05f0bbd131600585a918ca0a12254c4c509511bde48985048c231c143e186108d6f306c5d4825918ca31bc65382830d8118ee35b87030c751bd633f84928de3246448388fc8dbb0984331437786ee15ba216c2cb0fc6123a09dc42d02750f963978566860f1e941f2413d99260c1c648413180460084072412f825e04c40474137826e04f404746db8032006c07246a18d4234f231dc63b03f51b56211879b18351b4e3ba86788d9f0254231432394361c142f487730645001e3d287b70ede001a03ace7f00e9120e4838900847708ec24146c7938e21ac45846c193e6146235fc3131b1919ae61a866a8d7b1a041a746bb82fa060c11945fb841612242fd46af8e26289a33ccc7d0cf11a8635088e08d5719cc11942b793060ada102c205126d1aa606789b68d4f264c2b74387944621ac1c3453d816e122429e406b80d60d0a352c2d301d51a3e63285d8856f31f464286a1056d03fe07f84628afb16fc2be454f9a76153a33cc9830d1d153e2a786788d43319442f4215842a084c26b469f8912329a226c489016e2492210ca250842113234cc5f7120112b62178685095a25aa34ac3df0982103233acc2d0b461dd433a46718ce228722bec73f0af91a4619589830656329c50c888b18fa1a3e64285188d1b155c2a88a3084db139c1364493943a18242494387870e288a162c01305891a2e26081dc8a1720c420288f880a30784028850a8d13093463385d886af12241ab451d9a761472324c05b0c911a1e4458c7c8d07087c129887888af34f422b44539b5a36bc3fc893f11ca1612092c45310be049407843d98dd202e433589a303d6329c1ec408f811e287a072c0e5144119ee1bb85648b73065c2dc8c1a8b4730b42d146798afa0dde6a38d4e8343024c02c82e101620dda025c1a1009519d64c186fd084512de2bf841b096d0c8e2b386c7071d0a8651283230b35065e15089a110c2065c167451998ca28644548519098631f442f4671802622aa335c9a103c9199e48c89071205198e42f81e4884f109c18086fa8cb3139c17146579436185c1ba464980b21b42322ca27042207a231fc9a30c29188e258875c8adb289c2bf856c8c030fec0a4449594361f0424a45b389d213fa2d7cc85057d0ce60ae848b0671169e43989e484b309644d08861032e0f5a2d1c331186a21842dc8c1b07ad163e21189830656306a21cc5a70871116e25584b10b52093422d415b82b6287205cc331017115f66b588d88adf35ac48f45659ad615f22acc84d0b65153e4268d548a73212c2d9451d9096355215bcc9d056d146664e8968850b0a1463944e3850a31d2005c2850015099e1338c728963099c63a44ab84ce002a250c77d0941114e3be858e88471df463842a18542114a19dc2a10b45096612c845283fb05f40fe42c7858e) (ReplayFast.packedGroup 6 0x1b3427d4007944a19cc4bf882712da288402c8a23144e151c3d48a1b0e0a113400385f709ba183c007810d06d210d42fa8177007a222a007c827000e17dc26e860f1446293c51287a9144e19cc4bf84f51442286c3828d471b3231ec5d48331098612ac226896d1a622e641a08e290dd239446e185471b0a3854013806d03f602e4258868f0b62003c001801b0db6043c27c836906b610d42fa8177071e074c2e386970ba6157c04f84b508763924473881d0cfa0f0446689a3194e098c3b0400f8ce625fc0248827144234c463d8ba90662286c26184ab144a2e6437487a9144e13d402c87051446151c013806d03f602e4258868f0b62351c6cc844d082a0d047148e511b86361470a85ff07e208844248153001e11a41ac8d5b0bfa014c0038a251446289c2a3841507e20ebc4db40539b5a074c02989a3194e0ad413c81da807b286c407878f069a0dfa017c1e50171009e3d48a1b0e0a11345108673004e043c1b4835313d1009e4138a23144a1ea4513867312fe13d45108a1b0e0a113402484150a8e0fc4007836108d2054c17c400f8bfe212402c827b012a08ea003ca250f52289c339882712fe13d45108a1b0e0a36642268d3117321ba45d48dc31446151c6c28025001e203403681fb004e001c339897f104e28846988c7b17520cc450d84c3095628945cc86e90f521c142268025144e13d45118547001e01b40fd80b909621a3c2d88d471b320d047148e511b86361470a808b18ca12fc63785af0c2a23341ad802f00061b6c26d86e4805f23346cc8a27144a10541a08e291ca2361470a85ff109200bc51380c7144500be6d685c70d2e174c2af809f096a10ec72488e7103a19f41e083230b09001e1a183cf05f600f40178a251446289c2a383cf05f60d0c6988c7b0662286c26184ab173207ec05c84b10d1e16c420a83411c5239446c28e150bfe212404c882712fe36bc1998007121e059204cc0530b5e319463740539a8e1854466835b0b8e1a5c2e9855f013e12d421d8e4911ce207433e83c10646161201ecc7b17520cc450d84c30956289437480b909621a3c2d88d47144e36641a08e291ca2385421883d90c2a0d6c1dc811900a5009e51287a9144e19cc413897f09ea288402c8a1b0e0a288c2a3844d004a003c0368415004e19cc4bf8049104e28846988a1b144a2e643d48705089a009451384f500b2003c6cc84151ca2370c01e8b9912fe19cc413896d1ca2370c0e88447083e24040ca890f0c7a026a01ec171080a0da413d810f012a17fc424823a804f0d0c1e782fb004e0164339882712fe13d45128305088e107c0994027804e10141b4827b021e0b8404a85ff0472212446188e5000e243c0f64027904e107c4808391121e1e84003c67312fe01244138a250a8e088411c83b10b76140c0fa816702d2001c4cb8100804b01645118089021a0d0c03186f71009003e01e8a250f52289c339882712fe13d45108a1b0e0a11340248a230a8e009c1e782fb05ea003c0178059144a10542ff83f1044221240a9846906c209ec04a823a801f28846988c7b17520cc450d84c3095628945cc86e91446289c2a3803d1b861ea4382844d1b32009c1e782f503f602e4258868f0b6202741a18d47068238a47288d851c2a10c41ec861506b60ee40078024805f043c01780df04c6010c49288f10a0d009e51287a9144e288450d87051a8e366463d8ba90662130c2558d3117320d0471486e91ca2370c6c28e150116319425f8267049a16c4013800300360ff436d84db09f202e41ad8c6f0b8e16bc34b81c0804f288c0428a250f5219cc413897f09ea0164382844d082a151c1f880c70fca026404e82210dfe054c2fa8469045e17f41b0821d06d209ec01380e903b5070646685d307821b22063ca2507e210542a383b5136d00f651287a914361c142268a210ce6288c0f5803d01120a34086834304c6070201eca250f52289c339897f1442016450d8705089a012420a803d080a0da413d810f012a17fc424823a807b07e451287a9144e19cc413897f09ea288402c8a1b0e0a113420a8a230a8e0c14063840506d2043c01e40c792fe19cc413896d03a20c145128a2709ea28846cc8d31173210547288dc31446151c20f8901032a243c31e809b018e04ca0fcca250f52289c339882712fe13d45108a1b0e0a11346988b99082a39446e18a230a8e107c4808171018e1e8402c85ff07e208844248153117e11a404a836104f505c650d83911a8e366463d8ba90662130c2558a27144a10541a08e290dd2288c2a38d851c2a022c25f8c6504ce09342d881f91b5a02640fd80b918de16bc30a88cd06b6171c34b85d30abe027c25a843b1c92239c40e867d0a9e0f0422f808f194e203c0b841f9944a0ed437a83b082671e841f883ad0441026e6a38c7b17520cc450d84c309561c1451283411c521ba43d48d851c2a022c04d84bf0ad231940fc86e10ee6099c4ea863b0b0a09341ff80b90b6209d463785bd026616bc1ad84db119a1b962e383c10d2e0bce33e825d8ba6207439041eb944a1ea450d8705089a28843398a23144e151c21881eb01120a34086834304ba07020f5ca251446289c2a3841514361b943d4867312fe288402c8705089a01240f5840504f6025411d41eb944a288c5138547082a286c37287a90ce6209c4bf84f51442))) (q (ReplayFast.packedGroup 6 0xb5435b83c11a76353c4c98d8d1b32175203bc4f11446289417783010a4a161c052861f00ce26e2023c46f0fd5003e51080250e2621f45118a25008e288c51285470b4a0bb402084cb09a6007c51084f1144a288c012887d0e2617fc424861f05f205e403b830501ea01642ad85571436003c2e7817508020ab4346404780ea17fc424861f008e01c203ac01f05b901c602c84f10e2628942ff82f91092008c449806d0cfe24cc49a81950aa5011e51282ed14be06bc0d8828d01ae0fc404282731295009e00f80210a5500960038a23144a289c2a38a2109e201cc0138181098212840918075003227a401d81e101da0e141c481c905b61a340128379061a034c0a88579008e11cc038846c80eb288c5128a27144201cc01382430982060427885a500ea122415a8139096e166426b4075944a289c5108073004e048c08f8075016e123a03ace29144a0d045138007144201cc0138dc31c2a288c6cc824304ae361450f84c1173202fc60d82691752096425886e9084623dc65389a30c2a0d6c2e386970ba6351c2a3859b0246047c261828303ca020c6988c7b00621a842a78d4f0cfa014c40e8d8d11ce3684724876509c2387404f84510df501ce278820d0e0a0dd450d811f14a205742ad817f0a821212013ca2100b2001c5118a2509e2289c2d28547004e12240be828f056a04e413f806d003e04342cc837f0bca00d410e82db0159009e0038c1b04d22ea412c84b10dd2288c5128a21143e2e6421188f70506370c72884f1144e07946c28e15194e02fc4d1807303c234c429c835b1b32009c0ae82a7032212f2039c007183609a45d4825909621ba45128a21143e2e6421188f7194e268c05f82831b86394451381e51b0a385430a835b1b32009c2ad82a70c1a17fc069808280db17f41cf8220804f351c134825909622e6421188f713460d047148a1b18f6117c26186a10afa353c0138d8d00a7286c4c9812f026e198432387c1011e0524028c34f0caa11dc479400f8b4a28942a385ff0b3608844248551099605e42e787770d9e1da2003c0070a42003a026c32f0715003e50f800701f6003c0038a21009a057427687a90e26289420985cd00b20af4332853d05be13fa026c00f009a001c50d87a90a020322026c88b1435003e00387130ce625fc1fb8049075224d40ca86cd0c49001e50f800f000e289c3d4804d0afe0c92026c04d000e003c5128a231032220422a404d801e053c50d400f943e289c003804d001e014c38881e70faa014449586ab0d960482029ca27009a001c00787a900a224940f340518fc61f52026ca1b001e25fc41382350bc1012e19884b10c4623dc38286d4807b07942e04033896a027a007c673001d00961938642801f289c51280070836288c007856d14420a9c44580250122020c0598656804b0164274815d0836156c39182bd0b65003e50d8025001e288450f88810e0a043451180890f52113441383690b89003e0038a251446289c5108059004a0e4c1ca819314361c1427487a9089a012c1d083a505ea00f41708221001e0da406f861d01f200cc0ed815905b5012e0038a251446289c2a38a21004a0e4c1ca841b018500c663d8c851436130c4238c650cc5009e2d58da10d2e172c12e402594361c140038a251446289c2a387a9089a288402c8027021a00941b4800f0bee287c202808d00ba018c4bf88270d320bec17785e310f6141c0ca8043045e00c410e4027944228940038a23144e287c4bf8827009617dc01382fb05ea14b42838043009a289420d8242809b0b84110838d00a1009e1f48a2514361c143d4844d144e106c2a3804d0982009c298404b800e28845128a23144e151c50d87a90e0a113402982ef05ea00f4110804b1115014e0038a21144a288c513854708360f3c31380850185013602c84e9144a106c16983350aa2128c24b80728097289c2bf804b08e100f6512841b0485009e45781bd0889001e5128a23000e053c50d8a270c12186448e81e90fce20bc41688c70991003e339844d0dee0422003c0070452287a003ca1f001e289c5118007072619cc3d4804d012200f4013404d944e003c2ad815d144a1054339882712fe13d4391848b08ee0b84003888107e20134029867312fe01243d480b709121b3423d405386ba10d45118a27001e288451284150ce6209c4bf84f509160fc402684770ab6057439182e106ba100c20082aa807b02cc05b8489087e195a013c0831441003e50f8a210f52286c382844d1446001c4408673104e003c044810d06d21712007c67312fe01244138a2100b228943d48a1b0e0a11340038881144e1054007843506d209ec08780950bfe212411d400f97520cc43748b99005e12c41268827144231ec50d84c3095628943d48705089a288c0038d99068238a43398e511b86361470a8d471a6216c4013801b0db6043c27c836906b610143f3800f0b8e1a5c2e9855f013e12d421d8e4911ce207433e83c1119a16bc6328c6e804f2ea419886e9173200bc258824d18f6286c26184ab144628945138415000e288469885b11a8e36641a08e291ca2370c6c28e150bfe212428d83d90a7223341ad8027073236b42e3869700ea0f041918584804f288c5128a270a8e10541f889b6801f36b41ce87a0800f287c5138a250ce6288c3d4897f0092001c0f4820b041a) (q (ReplayFast.packedGroup 6 0xdc00181e708aa21fc43d862f0925001e01b891d0c12289450f88270fce001c26e85f7003a12241944007800e2894511800f00d6151c01b8609123a287c41387e7004a115443f887b04a607fc1ef8055006e05f4194405583ba07f419440378006001c5118a251442287c00780550982048c413805d057a016450f809103be1ecc2408a270c1a00da02ec06300ba01aa031ca21000e01540c08a250d16000c0d0812309da130415e8059001e288c27f86b50442055c14b829913d205441b7838507120bbc035854705b615e421089610fc901560018a21057a01645118a25143e003c413806b0a8e18340c8803700c60bd401289b707260b6c06780cd0182252c112805500ca1f8c31640659102209c26e849f0a160f343d9836b0116025427985b50fc20acc1d38307107a01a2031c00f143e018c3f1862c80c7001c0078a25143e209c0358063144628945108a1f104e1374007818303fe21141ef86bb02f605fc001854703220b6c4a5800105de0cd43e282e100ca1c3c388806680cb209c26e81ff108a016431686cb125a050431b85f50436019420f406389ba018c35a829b051e18b433f84d9125a24ac0ff82330e22211403340378a8e0af4044808303be00da031c06303b901ae51387130575019e365863680cb025425440638cfe0fba01bc0b301a6137416d82ef0f89000e00789d7006e001c5108a23144a287c26088270246003c0018a1b0e0a21f447782d700260c5c250805d00ca127c193801900ea02c40698063027e14bc2144037801e000c50d870510fa288450f882705ae24a4377801307a627144e1848114361c1447c81f1060607140b1809509122252001c0071442289451380370982048c001805d944a288c2a38021004a03b416d4003944e28940038a21006e288c50f81810982209c0078a1b13e2016419184a10d16151c38282e100ce183c30580b70fc6000c00c807500ba289450f81810982209c00c807507d2022420185c510f617d40c3822f028a039c19681cb088a02340f183af01fa02ba02ec10700ba02341c983a10185019e0038a25006e286c0328a1b1446287c413801909ba17dc03a8489091d000e0078a1b13e21c1400382210bfa000c01d878b030e21ec40186eb015204ac111406394460224260818100b2019c1a182ef00c60f8c1ee8151027e072c0f1840305861eca032c1810d1613040fe848e80bb1f8c05b8a1b13e2040c083829d012a017439b82fb0ca2019201bca231442289c0358007144a287c4138037001e07741ef867f03fd01ae2d28a1f104e016450d800f05c20734216809509120dfa01bca1b143e209c007817d085900965118a2505ea1252007ca25001e009420a8a270972287a012ca1f001e12e45118a25143e209c007891d0c12289c2a380251436156c01b87e70a6900de194800e804b001c5118a270b4a28942a38a1f104e003c48e86090e0a1f0c2f8861106da009424487e709ba14d42fb82eb0eee05e400e86b4804b003c382819b143d0076511808900d61d52007ca25001e10bc20a8a8d0832105c51380d310fa1c4c2728753063627144e18a1b109227840ae8a2109e2287c0418465104e19fc17f885d0bfa14440be836708de0c0c241400f800e28940128a21143e003c00c801b003a00ec0f080710302130401681fd0f06286c01b80b7115500de4f3803b0302078451284c10f0627a443e8037080a12041a983c70c1e0c5c03b4071800e289450f88271ca2003c698801b0032009443e8c1b04d22ea412c84b10b421ba46c28b99084623dc2d88071016e122434f82cd09ba268c4878d4709f223341ad8087144201c405b84890166123c08f4087810e370c24480b1144234c427880250e26060c4a5853d0602161c04c408784fe0a6c455407784b6073a038ca231442287c413800f13d213c4012871310fa22b414d8037080a120421a8359078e183c0388d85001e1b6c0038a211a62079451189e9115a0a3c6538c1b05061ba45d48b99084631944f985191a7628946a38d4f132636341348259096223dc4d1854f0b4216c429c835b05320a5c7288389070a043c00d83411c5238543aa8dc31b3216ac34b85d31b42172c40e88e71c9210ec19f809f099e114470e87651b5a0ed40ec84030fd21aa2038c587048900de087867f048d003e0128a23144213c4512807109821c4c43e82430bbe043450f882700b2009c2028357001e02dc01b87c10ffe12a201bc67f0549003e511802510fa28842788a2500e2130438982430bbe287c4138027080a043402c800f0e561da41f983e90bee0ab41618227011a18ac14a8473006e13f409f836e80e3001c5118a21143e209c7288059004a1c4c43e8c1b04d22ea412c84b10dd236145cc842311ee026c05880b3016e122434f82cd1b86120424f84dd017e268c4878d470c2a0d6c038848f023d01c603b894b09b234c44668071010e0262038c71310fa28942ff856300e1026e5118a251442287c4138059004a1c4c43e800f07e60fa424f8699086a183c30589171236096c04d802510fa28943898a23083a288402c84f1013a0434041872b0ed2286c15682c3012a089c4f387eb08e6118c23589c50d0208fc346409d8cfe0a8204dc8930ea6212450d895b0bfd02663d2891b000e289450f80250e2621f41a08e2903ca361470a84eb1386) (ReplayFast.packedGroup 6 0x61a01bc037143501d600c8074818b198c2f940c3840e267a004c923001100560968a1c801b005400640c1805e163a05cc997008902ce1b28a26811b0234148401f944e271c385801e810f19d43ba8086804b22e46cc8024805f00bc01140b1944a166c1f883df0c2626da057c4c108261c02046c08d127d02b6513825b00e101665d483fd00b1019e19d81970962108c47b89a30a9e0f0403380ca8157108c64240a9927e020a052c76501de020a045ca2308c2022a04ec8e10816110202ac6c10656102c60d80548137286c2f4877308c502664f886530f82147a048c25f01e601b2046c1311229022e4a48532810f321407b40838bba08f203dc2a30b9501de1458a1a80e7286c10f871b0c9a0d3a036c3a709a901ae33f8977131e0122033c131026e245202fc1fb095d016608e825080af39240394023867616e2010ca2710fa227200fca2713ce007a00dc4e30eb9001e5128003143a006c157817d000e289c510802100ae24cc02c864104aa008a02cc42f125213c42e6815d0a8201640364057800e289c0108003143a0a3c0be830f016a1d0a011c5ed001d0086510801b000e289c0018a1d143e209c0108641004624cc49a80668047288400d8003143a00843208a23143e209c0018a1d00360abc1478007144e21f4038806b093a1bcc42480b702ba017a010ca210036000c50e817d000e289c010842f1252057427885cd0bfa1442010c003143a02d45108003143a006c157828f02fa001c513874306f60a1c103820900d20abc0be815d09e2150443e83f109fa0ce4232841705fe015a00fc86b09d5006e00d800700d1006e0038a1b102e288c5108007144e286c3858003143a279c50f8077126624d400d801f00420224413887d0dc6270c01182371446042c2cb86e703ae0f9c13a866706fa23aa011c0b5056a016417085c50e55006e0038a2700ee10bc5108a2314361c2c51289e700062874147801b10fa187c17c80b5115d006e278801b004601640be82b500d901de0038071143501ce037831880e3289c4f3806b80d6289a004c9e1001101766d68daf0ff20f8446f81fb00b901ae43e831a80d3289c43e892906bd019e37385ac80cb1b7c51340638a86027a02ec289101101560c288a880a7394421d404b9c9210da01bcc7d0c4608042c940318c0e17e2016c87d110207a2012cdaf0cf9003e12a825a800f0f24001c003000e093c50f4007800e000c512800f00d60094510818100f61a2c3068a1f00b20af44338909104e02aa012c007144a003c035841b0006219c50d8705004a060426081dd144213b402c8a1f104e097c04089a7032a21bc2028917123602dc3f1865110f218d40a2802d05c20da43d58785045500b617e8449091a143a012c07b1441003e003800310ce28944e48031057a00b40078031144a001c01284c103020774274800310ce272440b848b0c1a11d45108123006d003e510812300b2047c00781ef0122077c06240378342084a018cba90662009460d8259096216845128007098206040ee800310ce27241a08e290dd212ec70a8a1b049a1c140d48dc31442351c50f8d31134e16c430780c917320a0c4098ca70daa00c44d185bf1a7614e433d8d4f00a60ddc2e486970ba6012c6328ca71436130c63d85fb11c200da025ca25068238a400184bb1c2a363c0cc881d11ce3924270809f096a10dc2288e1d0eca36646d04037927e191c0a44025800e000c03d8a20800f000c003824f143d003e1a3855b0bfd001e0018867000e28840078083016e269c50f400f944201640018025001e287a012ca1b004a02dc244848e804b000c51288671392286c0d487051b86288402c8007021a1ba45d48e51097638546cc8d47143e34c404089a7080a183c5cc83570206204c0178ca7017e012c36a8409134615642df8d3b0cf6353c2e380530d2e0ddc33b8e15144a38a41a086dc800f000c4338007144e0e0c18889331352287a003ca1f0006001c433825f134e1f8c43784d4803b3574097883705e1003e50d89f103521c14433882704be02044d38253080a245c48d80b70fc606540ff86350ca225ec34080ff0455001e0018867144a272400382bd02ba156c51084f1054e10f40e380eb0342252c2a0400797520cc40038c1b04b212c42d08003144a219c4e483411c521ba472884bb1c2a286c12687050352287c69885b11442351c02c8dc30102269c202860f016e2e6440984230b5e14e4466800f0db6043c1388103081234ec6a780530ade172434b85d30abe027c25a843b1c92239c40e8d990cf9003e6988d4717520cc40038c1b04b212c412686e9143e2e6421185af119a16842d885390006286c0d48867134e183c40980b7010210146e18a210e0a28944e483411c52394425d8e150bfe36644248557001e102469d867b1a9e171c02986970ade0bca007ca2507e22884278805914361ecc08180950222044c231877702f2088417f82fd06d626dc1c0853e800f000c5128867139228842788007054e10f40e3815d0bfa068425e4007944a1ea451080590006219c4e480730ce6001c29e8a1b143e24244bf88270d4a0204202891712361ecc0818095021e044408985ff07e221242ab84630d02099411f852d0a7e0bec4db4007853a0ad427d4003944a000c2098003001e10bc3168a1e8007003c0358007143e)))) (q (q (ReplayFast.packedGroup 6 0x23841208c65020103b634b8c1b1436130c0038c7b0dd205d445486b9175230b42c8816300f6020c632829081bb0a3c05a88af144a151c20a85a5187e0fec02082e107e60fa42f281b70376069422586a30615005e044810d01c203740e181bf002e2622062c15501d502ee1a08e290a9e10ac34b8063103a366433e407d80f604aa019c02d143e01f4019849d016e11f45128a2104da00b450f8413104e21f4015849d0c0602dc48e828f001e0c6c4248155015f22bc295407d83160a3c01980b505620a1c10482070c36289451080b5051e19040a88659115e0fc2028c10f021a166a019ca25005a286c43e8a1f00a2127448e8031016e180c01980ac80a313041478a1b017200b450f882703aa21f44f3870b0c3e186c05a803300e201944ae89c5115e0bb42cd85f707d204342f28a210086262426682fb04ca26dc23186a30b3d00ce0b88a20805b287c019807d015e19fc41381ff07be122411480510c5a10bc5108a27144a151c147802d0b4a0f5432088af044102be0bc805080fb289c028820b006612242ad8a250a8e07a420a80ff07260e5413180c304ee22bc01a818d05f205545104051943e00cc0578827143627c43828433027219fc03e8a2500a101f6035862d03fe1f8c4bd807d09b902be0198a1b0f821c145138a1f104e19fc05c8a250a8e014403580af08aa18242f885170de222043d58681101e159a057ca2500a236646988007185a286c2618c7b001600cc5cc814f00461a242d88ba907761ba40ba82bf0a72028c4238c650189028e50f864714361c143e08a27082a00e4698851d1c2a0d047148dc301ce351c35c40399442286c097803880a30a3c50f8033104e286c3e0870509120184260818b0c66137418a85f7144201d41f8818b0982289c2bf84150a8e02bc091832708e209bc16d813b027e010417a844e807304dc0a4808f0cc20142019c0a3006628945138a1f01da0492016c91d051e209c513820b005a07a406185a50de600c420f8393072a02ec16d86030fae00d41d38695007104964ca828f104e151c05a82b10322181418583d10af615d434284ad05de26dc1018143035a179424382e081db232c51340a39442001c01989d70dd22ea450d84c318f632a46988b9902ea028c5cc86e91952238463285f2814722a422b8033143e289c51280c1143602d4413828f014622bc513841513e2194c2a3825f02d207fc1ef82ed077e0e8c09640a39b0a197c60d8e151b8634c46548007185a286c2618c7b00160cf401989d7175203f42d18689134614e45128d990a9e035c34b828f016a22bc5cc8a270b4a0d041eb86e90a8e351c051857b0aea03b461f83fb02e60b8402085e507d206ec0db829281db34c450f8dc30b22085c0b1807b1b42207408c876508a60292051c9d71752286c2618c7b195203b463281250145030605a8170806700cc5138a25041607a41ca83930ae20ac41e84033944234c465480071436130c63d8a25143e370c0bd80c1123a02046c28023006622a4632865c806732a40038c2d1436130c63d800b067a053c0118689134614e470a8d99068238a428e854f01ae1a5c2e980ef013e12d407a88e7103a19f46d68daf0ff223942c280331a8e1ae20bfc023185a1dd405540c1800e2ea42d18ca91436130c63d80c11152319432e40c19952001c6168ba901fa168c34489a31a6205ec6a388cd1436130c63d800b067a14e43748e29144a0d046cc8e151b861ae407386db025e0ccc06986970ba603bc04f84b501ea239c40e867d018231945cc85f282fb31ec50d8d31143e04244b88601042d05ee5128a270ae205c62bf80af042a163204ecc2d02e202720bcca27084a15b20bbc60b0c1e096a0bacba90b4630b41dd80ab81561bf44b341718dd217ca080c85f018a15ac5d4890713bd03063538101018105a6342859482cf1ab411886ec81db286c4f886530bd2026c421827c814734c46a386b91442287c47081631b4216a440e80ed0eca028c3fc85851299058e4b8810102110546180815082bb01744be400d87460f0c00641598d021ef43a54157850a15da0a9c4e30aed053e01e84e281fb03f427141418dd2285204cc0990ec904e648d849a826715744ac850e825b151c20a889f08b214d208cc06f0bb60462029c76500a504762e9881d023904ae34b8121903a018a08fc97d00650476473811981de03d4085c4b5013d03fe20a8350813302646d040e78d4e039c01986971b0a174c25d80fe8213115c35f406391ce01bc03141079b4220743b281038bb61a0c0778103013d03b65128e15020d018e07680f500c5041e2ed868301de0aa4081c4b5068203d2080c131026e0fd2017c33b005e12c43ae8c7d04c202ac15b840b057d020e40e808300a7239c3588e450bae014c08040338d4e25c406f807b0065040607980e9013d03ee72280fa81bf366406f40338d2e207401940ff8cfa03bc40e80ff013d00ce473806f01f203d401940ff91ce03d425a403d867600f401140fd8b460cc433540539c96014a07dce4b086d03e672484e081eb392402940f39ca2133a077ce510abd03b6728857281d339442ce40e784e216aa06fc5650b55035e1ad85aa81a715942e340cf84e21722066c42311ed03264c188f681830c4c2b740999326363a02ac0c100a9009e38280988033006401340c78e36) (q (ReplayFast.packedGroup 6 0x29c5128405082a00442ad8641087a0d8c15880eb044213cc1a589ed0a52038c17d82e907da16241e840119a6230b450f8a2310ce008c0a9833d014e1ba42718a25068210545d485a7080a38544c889c7094a38a46a38a21097624246c18dc3143631ec34484c30e16279c5cc89a30eea05d429c88a90a9e10ac34b85d30022288c6a386b918f6385425d8d831b860cac6cc867d103a239c07a80e9013e03cc72286b10eca36840b18c6510bd004660d802104721dc423c8463053a025445d880500520c2408682e105f60fc417f8011004a26da010cd310d7231ec50d8a230976360c50f8c2d011e059c0be8217033224fc01040258a1a11b2010c81d0bba014a00cca1f0002288c510886719522424003828f001e209c0408a25017a160c202891b082a00642ad864106c60ac4302843d018a0fc4110830b09e62a0c233868502be25bc4bf897712f6038c17d82e906120f4423080930f66016c32481b90dad00660038001143e289470a8d31068230b45118867104e008c0a9833d09c61a244d185391436130c63d89090b061ba45d484bb1b06370c00c8b9902fd00664548e290a9e10ac34b85d301de027c25a80f511ce20746cc867c802f10ac34b85d301de027c25a80f511ce20746cc867c801f2884512800d816a05c2004c6410019000600080690002287c01680090dd21c4c43e8d31000e38a400b828f143e00b4004848910fa018430d8a21144a209c24f88af00ea003c50d826d0486088200bc06b104e19fc0598a250682006461684b91752168c0a9833100d619fc00b887d0e2602cc0108355126624d44e28195083e152418140178c4616c45cc8e1510fa1c4c05988271b86183c30589cf04b6144c6c28893081a306c6a389e112f600bc4668539004a25ec6e18c2d120e20e42b58d5d058e005a012c901122e22e42b58daf1b320b1c28a854f0d2e00940904019883e137448786310605005e1e086b900f9003e2c0824305f1000650f802d001221f400089e301b619fc46580130e26286c21989390e622192000ca1f005a002425c848910fa0a3c5128547082a209c00082b10322169403b89b705de09dc01a85e505c210f451040018002288450d8a1f005a00245128827001e02e403589e70f820a3c24488af082a151c389887d044a183c0f884dd093e243c03a82ed04561a041f88a5f02be118c359827300f2025429188c8800300b40048a1b13ce1f0438980010252182c2f7852707ca0b9a000c02d143e286c51288270012003c2d280b900d6279c3e0828f091222bc20a85470e2621f412d840d0d2a1fbc4bd805107b6270c2f2852b060600d448b876f0456118c039815f012a000403c826f1191003e1478489115e209c20a854710fa0184260849f05d900361b180c4801300240348009143e00345128125001a287c413802d001224a4206897b051e28942a3869507a6265443e8a1b008a21944e180b5001e22bc00c85090a61003e50d870b122e0564181400d944a03045104009995200b443e8d31143e370c0038c2d1c5200cc4138a251c2a008c1a08153067a00241478a1f005a21f44138a250b4a10542a380170106127448e80b70c06003c34a83d5015d0026006849d123a00c400480a70b06180c056825b1b0a241c487833b0c460fe4206831b1346306c41c89d90a720b3c6ae856b0cf214742a7807d1a8e1ae2006ca21000e30b45cc83bb051e02d44578ba90662287c698802d1c5228941a0806505621ba441380230c820fc40068a2510fa1c2c4f380710c3e10bc17c859b02aa132c26985610aaa05ba006cc7d0c4605d44d180f7001a351c35c400d8176361448489c710ea0384106871905021a140c4807f093218a4042800d01261b1406c82d9075606b4221407f851e02d44578a2501da289414780b5115e0fc4061825b028e02c42a5854d07560f2c03f831d022604443eb80a1011103b626884f701b903864578a25061e1b0c21780c502aa0be427784df0d7902ee2a7851d185a008c0a9833d0a7228941a08e151c52370c03e812f066602ea06ec4f30189022626382e280cb30b443e802302a60cf42718e151b86286c63d868909861c2c4f380b9102e01c403289a30166026c6c28933126a271429c886d17322ea41dd86e9015622a428e854f01ba01f404440dd9a8e1ae203ec0df12e201f2044ca1b011e0b543de8478810728942a384150b4a0a3c413887d016a0ac40c883d105de26dc03bc477115e02bc08283f0802f287c0198827005a21f450d870b0172005c24e85830f9e180c483890f00ee003c34089770819005e5108d47016a00b450d870b13ce026c50f8a250a8e10541478827115e005c6c2890910ea1f4c4998935010602d45128547082a0a3c0448075021a03841f983e9077e26dc351830b035606c422240838a620fc42cd80b1047226dc1ef816b05f607b43634017800e00cc65480dd1a62286c2618c7b0dd22e640ba88a90d7230b41dd802309c61a244d188cd02a60cf429c8a25068238547148dc30a9e037c0768a1f005a001c0198e151b8632a4616887d104e008c2718689134634c44668153067a14e406f8697051e02d44578b990dd2286c38589e7013602e42618c7b144a151c20a83411c520fe4125897f126624d400b85850b3625c426581b309a6070c03d80830616179449f82b90b9e) (ReplayFast.packedGroup 6 0xa469840138002287433f80251446219c50f89090026000450e80330272209c282825f046606543f1870f10ba049c27d836708c2124200cc69b003100ce512841b1c2a00945118867143e24243748001143a000c616855b1442139c1368d991b86351c4138329134e10440118b99016e101448b83bb017e1fa40628249046e00cc50e85050e26271c315836710ba0452019cc65185a138c1948ba9068238a45118867097624246c18ca70bb201544d185590afa145433e8697103a174c47380110eca368400f803302ce00aa019c13d0d3600ae6168ca704a2238460d86870be5009651081230322289401a802b0065004e51280131446219c50f8909004a000450e87c90f722ae4260882704be141404084dd122e1e243f1819510ba193c45e80d51466022c1028949028a0e6c39982fb0265012e6a3857c802728840918a25032200940008a1d0f921ee455c8a1f006a209c50e8713002619c443e89290f5607c442e8344808b1cfc0694035806a0e4c16d818f0c9500fe33e807b003e319402e4025884a156c0008a1d0f8e0a7450f8a2109ce28940228001143a28945108ab9007e048c012803505b612cc32540459446219c4f289a7080a02dc0ef804480930264008403f944a0644510802b024600ce01983930a5e00fa019c55b07d60844019403f807e0b6a022c7e9018900960c88123084a156c310820f0422185c16d815103e60b9421382f706e60f141de82e104320ecc012869d0ba20584110403583d21914019c80d0c2d00c616880119c520d04008402987ae015435c8028805b000450e8003185a0eec3748ba9194e319402a402992e2058c09881371355009605b8754804328740bb87d8803f0424698401b944606a448488270cfe204c1c3860f0b6d005e34b881d1c520d0403140118d6203e407d810a801f209c32f400d9c520d0400540059b8616f42be80d70cfa0012005cdc308560664002400984d6001e6e185590a2a1a5c2e980ef013e12d407a88e7103a19f46a3857c800b1a5c08e4001944a003400287130002288c43989c7143e002400680050e26000451189c7143e001c51088270015002606d88270b4e029c43a84050c1e182c4e4825b053e19b451084f30012288c4e3825b0fd6286a005c45d0c82104c439890908fe2404162840506c6139c36180c4800f003450d80050002288c50f81a910ea183c4094005944a001c00680110cfe287c413806b144e000451189091b0634c46e18c2d0016288400b843d082a156c0078c1b1b3212ec22e802309ba02046a38ba90c82138c0a98b990f1e101448b891b0dd20ac407280cd1c2a0d8c2d883f1018a16f435984f30a2a057c02486970da21b64324897b02961ecc0d1822d18fa00bc002400f8016289c2ad8a21001a12240088a1f104e0004511801b0c82003c3f484050101006e3d48827121218242c185c30eae21c44634017801a004450f88270002288c16587e310ce269a005ca1f002200340038a270002288c6c18d311b8630b450d8c7b09861c143e0800b1732008c0a786890b62007c71484150682006c60d82cf0976117432380391a8e2ea42de86e91c2a02ac15f88cd0782005a00dca1b0f821c1433f8a1f104e288c4bf86330092265c433801a803f00440068a1f104e0004511890905961f8c26e400598ca00142a786b90cfa007c0834011944e232c51280011446219c008401f92e21afc098805e8023287c4138a270836001c6168a1b098631ec005800d0f821c1450f8001144624246c18d311b86160c5cc8ba90046053c1dd86e90d1202ac2d882bf0a72004471483411b3212ec32380390a2a351c46683c10cfa207416485d3003a211c35c89711b421d9416880f9013e12d40258e451c2a1ac200ecc650be5006e323860b0c1e286c3e08a1f14462424203897f00361fcc3f8819500e6067c132865a8037287c0b282f08023003450f800114462424480800714361f043828647066e27c445d83090fe61fc43378026801f19a44bf84150cbe03744b7400d801a01a40068a1f0002288c6a38a2110ce12ec65489091b0634c46e18007185a003c4138081144a385432f8023017a160c48b891b1836138c0a98ba9051e0cf437480110c820ac41858685122207fc5cc80cd1346233429c806708561a5c00e81350d36161400d401d92f6288c25d8d83185a007400c801a8023287c0008a231212219c00788270b061ba46988ca9000e30b40118153067a003432f828f1752138c60d80811236245c05e8e1504be28946a384bb1b06370c50d8c7b0d12130c32989f112aa268c0b488cd0a7207fc4bd8b9900ce05d421588a90d2e007c34d8010803f288c4848867104e160c5d484bb1b06370c10b81090332207408187651b32368200dc0cb0d7225c40cc881d02061d946cc8da08033288c008c6ad0ad627341b8400d943e00045118d471442219c25d8ca91b0634c46e18007185a38a40068a27003e271c50d84c5094a0cf400880011446003400f8a1b144e0a3c0c58a1f0002288c51084e7138e219c2d380a710ea2894202864108260d8c15880c505021b0a008c0a7144a38540118ba90c820d0400d86e90b0a268c2de88cd078210ac34b8063103a06644b886b9173203c4369400d943e00045118a2110ce32a4484800700320044510800d1449004641389910b4e))) (q (ReplayFast.packedGroup 6 0x19fc50c8041006a1f2400640098012288c0108a1e8013287c00882bb142a38a40058c2d1b86351c413801b0042008c20f84dd03e22ea46c28b9909c6246c4878141077628640008037016600e430d8043194e306c5128e15048615ac63e875d056e18540658441068216fc025897d003e366406f807b1b421a5c40e88e700ae1ac43b280a502da04f4004401180222862022c003013a2852021c001017e2852020c00106cd00fe00080d1144d00e6000848e806f00043ec8a26806b00041194033800a0e0a018c001111500460088a14805f176421c863e8003000450a402d98ca28640018c2d02ad00ae6328a19000630b4142402993ce289a013c0db144d00962a28a26804321d4513401d8972289a00dc49d144d00664998a26802b21cc5134013926a289a002c0051429004600286ae801f206c513400d809a289a005c87d144d000e50a800100062872003c93f026e0232002c001143a000c0028a1b0f821c1450f8647000e194c4f8871d069e026c50e87c10e0a19fc349880109f6179c013872d074e031c3f687ba800f000450e8003000a286c4458c1b04d21f0438284c318f6287c6168ca7000e000450e867f0015001e035867f0652046c19080b9034e13ec2f3801517522e64271845b0f561ba40668175134622a42ac80070cfe289450d87050f82105431c806b115e16940068a25104e21f412d87eb0d2a270c1ed83030a5500366cc80a2800f288c4338006801738a46e180050002287400186471436222c60d8269098631ec50f8c2d194e2e64011814f08b609344d1832917521ba40bf88a90ab200340008a1d0006001450d888b183609a46538b990046116c616814f049a268c26183290dd231ec5d4817f115215643e087050c72179c08d8a1f104e069c2128e291b86191c4578a251c2a169412184c100720d042a38d3105c208840b680410a3a179411b85f70086003c50d8a1d0e0a179c08d86470f8221ec2fa80730c9a002c0ad400f801e351c6c28d990d72204c1df80450d4e111434b867d036e174c40e8c3f11ce0024024400f9c5228941a08e151b8600140008a1d0006191c50d888b084a090c0b68c1b04d2329c5cc802308b630b40a7824d1346130c19486e918f62ea40bf88a90ab21f043828a210c72069c698851d143e00e41e0842b0d2e174c45785a5008217dc05c8827059e13ec3d280af122e351c6cc86b9007e05f440e8da111ce1d94008862b10ba011a006ca231b06006c25d8a25003a351c1a088e10afa366400f842b0cfa368470a8697103a1d942e98030801725740a64009973231944a240078f56286c3e08a2308c20c243f880730e5e1cc429b4005800228740098005143e000c1948b99017e329c6168ba901fa0eec2d180091212219c040891b0a0a245c00c80c91346185451289a70c16183c0488d47000e360c70a84bb0dd2002c0008a1d143e219c4d3800306522e6405f8ca7185a2ea407e83bb0b462424040891b0a0a245c00c80c913461854305860f012201ac2078d471b0612ec37486910afa003400f8c650055002e60d80cb0afa003400f8c6504a1001e00288670002287450f80131212141403589a70102182c3078917000d00260008a1d143e004c0028867001218b43f189a68013288451285470002287450f8415000a219c194843d134e020405b84050fd21694014804103be045c1f983e9077e0b0423989b6800f287433f871304b60d9c19787de800b36140008a1d0006004c1948ba90b461ba450f88270cfe01ac6168ca70042370c5cc83bb017e0014316800f027207fc3f18c1b1c2a25ec6a3848f0466137463e802f0f72241c41c817f0c2a129c29d8d311aba03dc466854f0d72033c4b8869700f6207408c8033015100160008a1d0006004c1948b99017e329c3748c2d175203f40028c1b019a268c6c28021144a28846e1802d0ab238541a0843d1c5231946a385bf0afa009400587f904ae039402c811e800b36140108013143e000450e8b99144a000c61683291752168c1dd8e15068238a40a980fd0662209c33f806b194e222c4bf80370d220c7c4d18997001200046538a1d000630b4009832917520cc407e888b006e268c2d18b9907761a443d48a21144a10f46c28021017e288c70a83411c5219fc6328007000228743c48d990009001e27d820d03d236640038dad04ae0e5c1ce87a0801308cc26e87b9121e129c6cc80088053151c21e8530804336140008a1d000630b40098329175203f43748a1f0cfe01ac653871301b60d9c5128e15173238a405f83410042306c066802d134615646e18d470afa00d40008a1d00062e6450f80130042306c512832901b600b465386e9185a2ea407e80cd134636146a3857d1b8602fc2ac83411c52385433f871306ce01ac305860f04b6319426883b7004a265c4bd807b094e207421582c911ce01bc07a80e9013e00a40794035891e136411987ab0f92129c019842b003e1a5c03d85d3103a239c07a80e9013e03cc72286b10eca36646d04021943a209c010819c800b00046538a1d000630b41948ba901fa168c2ec89a3143e19fc305860f1c2a01b47148b99017e0eec6e18d851446222c2f586911a8e185463e829d0b7e077c072800502ba039a019cc7d0dd2000450e8003194e319404e40299c8a1ac43b28d991b4100965cc8d851752) (q (ReplayFast.packedGroup 4 0xe50a80171836288c0068a190036370c2098d8518ca00b400c8001194e00ac0018c2d173200f42ec89a31b321304305860f00420f6c1a08e15016e287c00e86e91752288450d8c7d002a09b402285590096004c34b801f0492095c33e8d311a8e04240038008803f285426083db04da0b8401d88af009e1fa414b82990806100414a8473036a025c32c4017942a288c0068a190036104c260860b0c1e00841ed80b7143e00745108031003e286c14e826d03be088445787e9052e06f414c8403002d00266cc8da11c5238541a488e700461ac46e180a48007000c50c4005800a0022008c0050021003e002800e804b00140144023800a015a010c00503ed007e002803e803b001400e400b800a002a00dc6af000b001450c401788020a5200acc7d002d00360068005143100360068011002a208450c40198002329c19e8d30802f00046538003185a021a009cd851b32035a006c00d000a2862006ca1f1432000450e8003004e1abc33f8ca7185a00ac6328a151b0a370c004858b0c1e182c00883f900462ea45cc8c1b1a8e00bc2ec86e907ae06144d1800d000a02b2006cc7d01ee01142be85bf12fa38545128d85003e0032008c01900260654004400d81be01ec00b40098012000c50c4009943e0024413806b001607c447d890f004a) (ReplayFast.packedGroup 1 0xc50e80011431000e5128a19000600440194003800a286400d800b0c1e182c0018025001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008804000000080001000000000000080044010000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008804000000080001000000000000080044010000010200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008804000000080001000000000000080044010000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 76, 86, 90, 103, 156, 175, 206, 215, 219, 228, 235, 250] 0x400081008804000000080001000000000000080044010000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)

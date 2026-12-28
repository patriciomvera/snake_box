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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179451143c3944a111422680a108ea07c21a0c3250681021e0428087138e288a0ddc8bf037623121e0ca1b13ce1d821dcc21b0e2e18f431b43b782ba118a1d8ca270e2e0eae4e389b8874f286c0a8823c8747193c368439b843618f433786368723200c45f438f850e29dc140438b918e2b1c4624387938e272c1e74381925e24c40f74375884a0d762ad853086b7245c48d8a3286af157c4f98a1a8687233c1a14355921624145194353861622ac1a1c8d303e50c26183830906830c8c0f54087810e1d0219eca1b0ab6024c11943358c9e24c431b43318db62abc36a432d8ab615743b343199436289c298805d04650c5e2f28a1501c20c56086810f03e10c4e4e889c70a710c46434886d03dd0c3e50d823d14ca08e2186c09313ce286a185ca23114e06f44554309942a0c1c1f781eb05d60d1a183ca1507de021406c4303872a0e4c0f542fb880a219c47f42f986ee0df40f842e99d763b2a12fc25f19e90b8e12f8cf285c3097c67842df84be33ba16ec25f19d903ce0798c0885b703cc60342d981e6301216bc0f318050b560798c0084a309445fd42d384a22fe2167c25117ed0b361288bf4859709445f9425384a62f72164c25317b50b1e1298bd8858b094c5eb42bf84a62f5215bc26d16fd0ace1368b7c855309b45bd42a584da2de2151c16716b909961328b4c854309945a5426784ce2cfa137c2671679095e597826f04ae2c8214fc26f16390a765098806852b283c3fb4291942617d2145ca130b890a1617c8a2484ef192436c426b800e1ec43bc87dc84c3085c2f088750bbd097e674800119d50966042807e84ab24cc49a81ee80570d1c015834e84a72f4410d8bd284a32fbc5f8815f8caa057c50d424197be29845f04169981630340c640f397fa08845ff40e781ce2ea2005c00b17722ea40b4800b04b609b45dc80f316de2dfc5c8800b17762e645d141699706296c5c240f397522d945298b66801709dc079826d1702096c5b9826b16c609945a9816904a2094c12a82590482002c7648ec715c5002e0058af08483090457f425984be2c2212ac259162d094e12a8b2684a3094459b416984c22d12079c26d04b6059c1328267172a2e5c5c18b8516fe2dbc5b88b6516be2d3459f80f304ae094c58f8b2116362c3c0b48b0c81e72cbc0798b2884ef2e645d3426f84de2c2c0fa8b0c84df094c587426d96ea08745bb425b82ce09ac5b0416784da09bc12d825704a62cc45998b2b163e2c8458d8b0f02ce2c32137c267168109b61328b4e84d709ac1338261168509ae1328b5084cf2ce40018b3a84cb2d1c10b8b4884c3094412d8b3484a309541288b2484ab096412a8b1484b3097c12c8b0684bf097c1308ec71d8a2b82130c00b15dd097e1208afc84b7094412b8b2284a309541288b1284ab096412a8b0484b3096412d8ec51d862b7a12dc00b15d909661208afa84af09441298b1084a309541288b0284ab095412b8ec31d822b7212bc00b15d509561208af884a70944580825304aa3afc75e8ad884ab002c573425384822bd2128c25104a63b0475f8ada84a7002c574425195ee09065088af280172834572400980122a6c005423180122a64005422d80122a5c005422b80122a54005422580122a2c0054007801229ec0054005800a290c0034221800a2904003421d800a28fc0034003800a28f40034001800228ec001421b800228e40014217800228dc00141f5800228d400141f39426283c51741f19422283451641ef941e284c51541eb941a284451441d98016282c00441d7940e002a0eaca030015074e4fa800a8387268c00541c1924a002a0dec817000d06ee4088006836f203400341b38fd2000a0d3c7e7000506963f2800283431f8c001419f8fc2000a0cec7df0005066632f800682ef196400341758c66000a0b9c62f000505c62fd800682df175c001416d8b92001a0b5c5b3000505a62d6800282cf16ac0014165800e16a40024163800e169c0024161800e1694002414b800e168c0024149800e16840024147800e167c00241418006167400041378006166c00041358006166400041338006165c000413180061654000412f8006164c000412d8ade0022095c56d001104a62b58008824f15a400441258ace0022091c501001104862058008823f1024004410b8632001207ec317000903ee18a800481df0c4c00240eb8622001206ac30f000903461868004819b0c2400240c7860e0012061c2e3000102fe16f8000815b0b6c00040ab85ae0002054c2d30001029e1668008814b05dc00240a382ea0012050c1710009027e0b78004813b05b4002409b82d6001204cc1690009025e0b3800481070594002407d826e000203dc135000101e6099800080ef04c40004075815a0012039c0ab000901be054800480db029c002406b814a0012034c0a30009019e050800480cb027c0024063813a0012030c09b0009017e03d800080bb01e4000404b80ee0002024c0750001011e0398000808b01bc002402f80da0012016c06b000900ae03480048053019c002402780c60012012c0610009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x288a1ebc3d7144518ce11086608c63085c03f40e181c2285206cc0d91429036e06d8a1481bf037c50a462f83ea00c218dc005063518ae2268a248887110c512444988922892223c4471449112e2258a248a0b08ac2824629800601c2168c21b0c6d08de11b8a1a847308e450d4235846a286a003c00705a108ee11d8a1a86d70dac5104627846228121b9c37314410da61b48a208c4b26f451346218012282230fc9b7144d18763d08a1c8c371d0450c4619937e289a308c9bb144d18364dc8a268a6714cc5134283850628721c7c38f1439177e10b85de8b1f1e7450e447b8f322872163c0090b1d0aa623d84811461099e1638267178e2efc5de81151429099e1548a1517322e7413385fd970602dc5c245fb85620a222fccdad096a36ba2faca1d0f362ae43cf45f3864e0ca40f5441f91f22b2447f43f5987e1b9c6204045883e07aa013c045004e0fd213bc6df04ed00be01781f08bcb26542eec971159625aa2cac595165910e621c8e8e8bb710e474642a985522eca2c2c58516b116062c08b688bb326344b845d79cd213cc73545d589de137c518437f9ab60dfc6ae45d399221ddc64945d194321dc431f87488b9f36b446a8dae8b9b0acc48f85cb8c4a04022e4c34701aa0d222e2c83111f516f637a820303e616ee00281f08b6b333c1598ccc8b67327c6508c911926321453c8c7c8b631d8450d40d7942a036452a80d68b5f2434484831f068d16b63e387988b5718243cc45a982ba11aa2d3c34f148e0d2a2d2c2f71445168e50d823b046611ac03285548b43056c3e08a1a8b3f27144e18a328b3b28944e389cb14460bdc222459b86aa23fa2ccc8d1119a28ca1aec35d144d165e51282f308ea11221c6c5e506df28540708a4701b90aee2768181096d0ace3e582bb143909fe50e828f04fd0a8e10a821303d509b632986d084b70f8446a8a2284a70dbc51042518d0e1a240f74241944a106c25f844482cf07d42da40f38d0619ec0f740e790ea21c40f740e59ab60e346ae40c591fa2b3c47c400b8482165c079825104ca2fb412982b30546002c0b3825b04da2f345de8bcf17062e640728b83177a2d540628a1481cb2d745b880e717062ef40728b6481cf2dfc5b68b7d17262e8c0738bb485470a8c5c68b9917410ace5cc82b317462edc0058bce8b2f05a460b4241985630a42cb82411835165e1328be905a60b6c164c16918290996164859705522edc13282b31749165e5e582a917622ea45e48bbf14ba2ef2154c26517322e82133c2571711099612b82a3171d095e15485970b320994133859504ad16662c28b5a8b2f16045b545959652016c595459399b6001c66e45919a2a001468b458d9a4620c4692458b9bd2247c6f34549944a397c26b8e608873289421c8e8b0a923a2221cc439144d161e75582311d590ade75980091d690ace1518b93056e160412d8b6e85470acc2c385850545161e2c08b6c8b0b2d5450c8b57011628520b4cc0b02d228743458c0c8b07288468483051a0d08ce1198a1a8b032d9404a8b668ae3192436b456f8e8e2862245ce3d091638fa2b6c8a5144515ae6488c930f0628622b4c203038908f611e8a1a8acf25b455d89728a93152451245378a6e289a1b8ca2105f207c402783708acb289c4f18929136d06360c68675143915861a7802b144a113422280fd014207c2261c4bb098628c22afc7ad142a010406d455d944a130420e84448aab11d423b81f0886702e405d81ea886310cc21881ea8a8328841b78a4d06e514e642d886503e51496002812d02560c6a28ac099014a11a2288c2f90691140e4538a228a03151c20d853c89ff25fc4c18a2505ee0d1a27ec8e711d207ca27dc14307f513e651284770286112227bca2508ee050c22544e594460c2c45382850529138e50e82b502fa0e3a270c693039629a40e244dd942a000c01d81f301c2036c527830a80b7016c510424f9922093c64943e591160f9226dca1d0cda1c943cd44cf904607ba266c889104623ea21cce891d1610e44e48a2289731b6454f86d6896b239446f81f289632094499896c806700cc50a44af925a24ac0f7436d86da2882254cc4518b5129e4578a228947232455288c684ff09fc50e44a1892228c224cc2b50211125e739822b1ce9123e539827e891b106c29d4487857a0422242c1f30fe622ba23fc91d071511e620a8a2488df294408144619afe365222fcdf5044a37da228ce9508a1117615a810288b72a2429c44598ed6286a22bc41b0a65115651084ed06d910de21b8e9e88a310dc74e43d387a6288a207c6630c9e0ee21ffc9df13ae28ca0d9c1b307fd10362078a1a87ab27c420643d387a62a041ea444f8cca1ee437086d8888338f423c8e3e88733a242a78e8a886f3a641168e9a88231c9c39281ee881f2794206c6530ec1101e44284068817286c43e83c113ce06ec3b3817703e50f66391872103dd089e0af822707b110263348974880f220c0f743d987b2286a1ffc17303dd0ff64ec89e114650fee2248a8108950916648824519250fd60ae84e903b50a061408a1c86a70d4c511427d84fa28721f6c7c70f390f9644481ee86e328841b88a8306d90f7e413896e86e30dc451043db845a15c204ac0950be6286a143ca1d056a0a1a1ecc71f07810f2e1438a1c879314d451343c786420c740f5408b8116) (ReplayFast.packedGroup 6 0x287413e8a69050516de2db8166890b286c32387710cc50d4e51183530686178c24247df868607cc3f986408fbb130415d47db8bda177a13fc68504fd1f6650d86530be227c42d847d385da07aa2a7c9d10a9e288a0b8c61b02e215ba3e5c4c700820d1a3e2c1ef0f3e059a325c64b0cc51ef64bb89728f6b1ea43d8c6650f4510762a3841c8f5f072452f81ce8f4f1a040c5847a8f4311ec55a86548f3f19f433c81ee8f3b061c0f5479b8ce219b40f745b98b72059a3ccc419082e07aa217c937085e289a3c9c1590c691e461a48a7f06991e163d486730f451dae22c8ab10cb51da62a785470c211d9e014802d01bd1d962098a24883b153c3064045883a01123b1c6490f46082c3e18a1a8ec3084410781ea8ebf00e43a6475d85660abc23d475b82fa060c23d4759851e0a6c32a475785da07ac09f8423041e1d560ab8634885b10b421581ea8ea7071453381c68ea307740f081f08e9b0bdc3a5c4d5068d1d26157828f02fa0a222a7c54f14491d1e01b819b0c5d1d1630085de8e8720bc47c43f1921a0fc45114741921a242450a84c700820d2239fca231212140a39bca1d0cca1ea430e472b943a19f4307847a8e5328540708a4f01b51c9e0ad84628e47022406e47219c3238ca170ce091bba0b82380cdb31b8d1bfe6c48da28dfb36246ce46fb9ac235da152c2a51a951be669b8d4a8b2734dc6a8458d8b261632377cc9719591b9664b8cb28d3f1a34640469d98d6320234dcc6b190d0b5616a8c5a82d305a461b4583983e30da16ec16918610b3e60f8c30854b160c15282cf05ba33fa2c1c5831a710a9634d82a50d3e331234dc6910d3a32ba348c68f0d363262347c68d0d22320a346c68d0d1e31b2346c2d50d1a317216ac2cb05aa311a038c01b003a000c18a804f020e0d6403842cb82d20b2c6194259842e004c181825882d30afc0b48c208063003c00681f500aa0f1c01845bd8dda07ec2de4227812a0acc11345f793fe202a2c3c9ff0bed15264fe88ec892f27f43fc429f93fa262a12bc257175a0a7c2c38bc4857f095c15f8549175d10e624b84388b2b165421c46a1892e1a82370c5950d411b7e71d8e4e8dbb38ec72646db9c72393236bce111c4d1b567088e248da7374c2c046cf9b563702362cda91b811afe6d58dbe8d7b36a46df46bb9afe365a35ccd571ad91ade6ac8d6e8d6b0b7c6a1425f9972097a359ccbb04bd1ac66478ca28d5b323465146a9991e3292353cc6318ed002e0058c528d4b002c62842578d4a095c5c546a5970e2e7a15bcea3056d0b6e75082b685a73a8c75342c99d423a9a132c26518750a861328c38801709940058c3c84cf0a8461142658d4a0b2416d82d304ce09945f546a58542309a351c2a118490ade75282b6886f3a5c21b44399d0e10e2350ce850871176e74185da8b6b3a042ed44979cba125a2cace5b092d164672c85948b17395c2ca45859ca616122c0cde50b010b8e6f182e288bf378422f858b1bdd117e22f8dfc85bf341416f42d99a060b6216bcd0105ad163667e82ce8b070b742c6859119f6160c68545918b2234622c6c58d1a4d097e665825e859b332416642c5998e0b122c9ccc305490b7634f82dd0b2633042da8cd08b27164c66f469f99561a7664a869b98fe1a46634868f98b21a3662182d5985e0b2e0b48c1c857f2f0c14f41698b0e05a416a82cb17c62f0415f416982d2303a2c3cbab0a932e1c5cd426f963609ba174cb1904dd0ade17482b70b0e3ac215bc2b71d710ba617485490b0e3aba2a4c2b71d6d125e24b8e710a92399a24bc4971cf516562ca8e6f0a9239922cac4971cf116162c28e6d0a92398a2c2c4971ced16062c0858b1be5160622f8e0085c70b8c2c58df085c7117c6ff42e185c2162c6f642e188be37ea16fc2df05c2160c68942e18b22348216fc58d1a5d0b6616c82df0b06344216fc5911a3d0b662c68d2c85af0b5c16c85831a1d0b662c88d1c85af163469542cf859e0b5c2c18d0c85af164468d42cf8b1a34a212fc25f059e16d466c42cf8b26339a166c2e3059a16d466b42cd8b263392162c2e1058a16d466a42c58b26338a152c2df054a16d466942a58b263382150c2a105b2099c5f382ce854305a4609429f853e0b5c16682c517c90a7e0b48c1084df0a942c08585054209bc14f85948d1737646eb868b1bae0fc46ec468b921a288a202c405144104e610d819302ae04e2341ca1d031609fa1fcc3ef14460fe443388aa8ae31b7c2b845a5943a1f1c2d5444d944a272c4e385a5089919de4b884f3144119d610d8419027e04e203fc2170162024c03f448d944e151c2464569807e15a227dca2508ee13ea172c00105da105c172400980122822337c9e313ce27a41db8a1a866b086c19a437586ea289a130c60b0e22098229dc8fb15522402110ca190e922a843a34179844211dc0a981dd028605e229aca270a7629dc29a446f88de041a1fdc3fb1449103e498840e815f087405745318a62289a335c53b144d198e3b48a1a8cc31d9450d465f8e86286232ec7491431196e3b38a1a8cb31d8c50d43cf879e288a32bc0010fd5162611689fa846308c42c440dd81ba285232ac79f143919263cd8a1c8bff08742ff4641915a288a31fc8a914450a4604a82908c73000417246379156288a222c445144918d610d8138879b0f3451143d187a2))) (q (ReplayFast.packedGroup 6 0x16c24a5c94b1381115602c845493470fc447d407d8afe287403e8713143101f650a857f00fa26944d1899b1431269e027846e934728740c38511134617d24d2ca25027d268e3d68a1893432854288408b81162852288c4c70a211cae3958a1c933f1ea43cd864892bf1c4c4e389c0924f1c7c4f289c08f4318d450e888b0b421e82288c041038d053e01e8121863e1442075c04f020d01f62bf80eb0ae615e428985270a5601f42608a2480fb287450a8613144a249c0458a190e26257c03b807d029e1684225810b025215542388737062a00a406e82970241257e512813f0c6a061a493ca25027e112c2228555050a061c0858a150c6a222c0a78315143a286c38f892712be2862090c1211461257e3098a2310e6271c4a2895d87e2140a4aac9c70c35251e51282f70ac10ed6401865681d7251c1da857f0a26149c29580ea846f286c11d8a51046d24fe309895101b903ae50c8187143a1c4c4ae83af01d6257c3098a1501ba0c544aa893e92bf17d44af89550c6926761f787ca9337287438987a90be9262e4ca8409904e10224afc07d00ee287450c87a90f5a00a40e6809712bd22d650e82b3057a1e8645a87a0930f28744c2c66505a9260e1f88909079d26060f783811006259e4118656929b253450e495f80ee07c4075810b088d251e2608a24893f0a5c47443b5893e144c29383b5128e11124aec95508891cae3e0872a9297279c4a54955827e28924a9c9e3138125460878a14929b1f0439b494b9116286a4a3c13f1449251650a87ad0076036a4a0c145039524fe0a781870c6924f6081806301fd05160a28a249277183c1f24937820a11bc048804f0aa9249e50e85a10cfe18723edc6030fb51a96513856310fa1842240c31509021fca106c6a5041a286a492c9e50c3d01a606c806901b5248661f8c4103f6080c0f84387870e0bdc512491f85ee12fc1a348a1838e02740e4489f85e20d3a44ec15f0ca6119a3f9c111022628c2369c10b03e1115e3e387b487db289c2a38456860b0c1451042bf822a0afa16ec3f1080a240216ac60907d9010e44f8c2d142a010c5cc82dd0952221416a45d78bae1fca2cac5d70b291a2e34586d285c3228434582e08b0b175c2c2445f8d16117a351c89f0d45163640b858c85af205c16b4691913e22743488cb285b3205c16c46b5902e1ad2150c89f0541099e44f826682d3227444f816884cb227c13242a5913a227c40b82a48d3f227c44e869e8d1f227c44e868e922b227444f82dc9227227444f86911959244644f889d05a90b2e44f889d05950afe44f889d057d095e44f889d04ad1a3644f889d0d1a321a353c00b0d4d1b862eb86e08873175c21c46a18bae1a822c8c5d70b21162e2eb858a8daf228436b46d591421b52171c68b05c516063458dd50b0123c64508e0c91db228470748e9942a043c01d80e09117056c31a41958c06222c47c4029838e00a40e64191832206540f545ad8b5a2872473c5b318ca31ba3bec7810efa07ca472c28f0316071a46cc7c70cfe1e8a06ec0df148a0372463c63f158a18da45ec37d007a0d32045c08b143122de513871f13ce187a45ac71f14350a0e50e82b1016a0a0a459ca1d051e062c1e548b1869222be1bc837b146122b617c82ff06e522ae41488a9921223ea453c70b0e26286c10682af079522965108d6906fd228e6b2837e913710dc2da845111351c3632c8abd0b611a963868a188017227c352800b185a0792005c2a100152286701842f1c09227e5128bdf17c205122ebc5d7144122760218a1491373aa415b47df8fbe288a2f5c6030bd6177a40dca1d016a0ad440d489980c6018406e4895816a062443148938316224627384b69113181c2e185b88177285405d828f006a0362442c3f5183506f62738462836f06f40db88c689eb13d4274896e91070fc429d44e3943a02d4271487193ca24a44e047ff8fda1ffc32b4115977e04545de486f8c06181c0f7486583de12bc328839a8fc31f8450d486380aa216a430c1bd036e232242fc3c5077a037242eca2710fa216242dc0350c5d216651389e70c21215e27484b6881325fc204485589ae2892406c2ef10a5190e0f780f30c862032429c3010c71214608583e703e114f629f853c909f2874147818b05010e0e1c181f0811f023c402484d88823922174ce311c8909be2a6823084af2e6412b404385d2010c137484b9aca210e69d8d4e83cb30fc0f28c40908307c43a8803b0f5d203612a880c907f158c2ad86109077119c541846a90733874718483785920b6a3bac26d0ca61dd241acc3f0dea3102419cc6718dd13f66d684fd1b5d05de32d81770b6120ae4bf896c90430a9c15c87ea903f081c10481ea903b0244057481b943a0a3c0be8280903330fc3768c408fe738a422086db1c6a39243f9481799ee0a1467c47eb88e61faa146c293051a28c240ac31501b5204e329899504da1dd60b686d88edf1dbc3ba464b94361dc4325481181160362407c2d103dd20360f7863b05a1202e15a80fe8eeb1dd451948079b4a36ea402c0810c611ff66dd8dce8ff30d0c46247f792f225f451947f5932a09b212dc25b03e11fce370858b086e16d4164845105b5138e2718a1c8fd711c451844e3851e138a3f4c77303e51f9e4bf8669132a25ba3f2cc6f19091f8e2f085de8fc31dcc2f4865a84fb) (q (ReplayFast.packedGroup 6 0x35cc4dd85cf1b06370c6a38a1517321d2c08a890902d224042028a890086294c13e86830d3a317c1598e510dde31bc3f084850b1a275465882c5149234f46a98d4f0d6e22942308d7d0d7a36443458da50db636ec51581a51c6a39242c58439086e20dc22885db0b0a39147188e1d08be36dc6d08d8d1af614e46b245f794f223ec50a83f10bed14e66ad85391ab92a2651084f100b20da23a5ca1514422874512827d0082135415c82a70c560d2c1a3847307ee22ba2fbc0410e9505be4f3870b10e2288c45a882f104e09542f789b702de23d44798a590376139414e85f70ff52a1e303860307b209544e04a818726288c4e38a18834f0fdc0d34a7d8c9a0b4253dc65105a129e6413888a8ac3158450a4a778c160942538c70b10e1158600080c3017e02ac1c988810a5214bc28b8a711446158450c4a738c0e22c22b0c70b116a095439588b504aa20bc51289350ac222d449a80b7014e0ac413e4561899a1d0c47d88b1144210141f880b505621354512862b0ac224de086893694e3288c2f78a151432098450e8605051d0ede27883b694db153c2a3862494d7135c5124817997e0a6c65e4265902e09945348c3484cb09946264a69987e31045388c2c8d0328743e0868108f5299e25f82ed068d0ede2ad83b694c7063c4314a61942a0fbc02080d694bb120412c47158e2a286252dc1e303be28c252cc8bf159a230252bc973156e25aa52ac6950d2e186a529cc4907ea123e60d85831892312c0f28c2d059d0a0650e848f0501293e511890d0c6d292e3f880e70cad0f9605b83e511f123b63e7826c916321f448e88f88d6320b441783d88d531ac43548c911926322463e8a7918f5181610582828c03180430282548daf02dc32446d5898622c22c0c5810dad0b5e2c086d4858b0b1416b42a18542313240bc265189d1b5e47686d685bf23b471142d985b2205c16f8d4494930b646a04a4385b234fa171cdd105c527ce4f98563143513ce2798a2085370a6c50a40bd814e287405e82b505011d8e38a86730f521d8a50bc015142d2906099812f105e275a40ec021103928fe50a810f0902037a3edc8670bc21f6a506c87312bd22d64358a0c8013265c00446a58ab61a92444c2b51169199e333888890c702cc43149b3882e203213fc67f04fd1d1638885e10e891d1e19287468b53156c2d44259801a0962429c32710a521960a0886490b7014c42d4793885626ca214c4290f25231e4638a228cdb1c3c31e866d05a10a5614282948b071a8c2c147238e462852082c091020926de38489b6861f0c3c50d470d8e1a286a51ec82f105a07ba51dc9e30c3128e60838a590201132626884c9146128de4e38610946b279c3084a2f8e261832516c4310c71214e21388529457373c1714a2989aa11121d8ca27126a0ec226cc4d90461287e12a861e942f10b44294471944a132c238862a9427289c43589c70e162162507c86b141d0c3e158830e8c4f273c3134a119002204c0f94a0f84aa28364e3870b1351282e43281ee8843108421181ea941327cc4f38535082a289a4dbc5e1136d219609a81310e0e219205bc0b71429281e0828a4b020d1a2e34586d490b702cc0bf885a940b0b2c48884a903ca30b24ffc9ff0b9e288a501c105149a0422478cdb708bf23c46e5845e94031c6c23d445d80b2117238dc71d0e3607ba4ffcdad07ce36ba3fec58f15861922380cda50ffa0b8a170c70105c127f644088f893f720b412844cf9052133a4fcc60f0c1612ba4fbc687125a25aa4fac65b155a19822a7c54f143127b623b8155107519ee33d8995125a25c24f4c9b903de20b447c49df830a06240f540dd81ba28524ebc99501e625aa07dc0fb03e1275650d8c7b0ba6274e6428c9a93a328545cc82be93970fc450a80690081272612a882d0cad00263eb8008937f091c0f8481d862a20724dec46301a211aa4ddce9306ae3a421eac3d5143526e643d887f03dd26de43f85ef0bbd26ce1c989ab85d60c7442949a1806e0d1a154c11102260aa418a48ab8c12254a2d9cca10b6631ec64244cd921221cc45584cd03dd254e43e891d083d22a6202887d083d222e43988a885ab0b5450e44a19c7a38fc24584a08f5b32443be8c928f430a3c0e44349869629f41a446138702254a2d0c4bf024112760fe82011461120605880b303d5069e1f58a30834b23b4710407d82b620ea012ca15144a14ac29385130afe15e42b98a1d00fa26ac4da89af034a061c01285f514321eb44d040a78c1e182c0f7402994460bd44a54025830e18d40af84c10c26182427b844b111616842aa84710902286450d870d007600a404a81cb014e00943f58107080228820d2c9b5135e26cc2bf85730af2144c293851d0a56286450e81a50c16266a0d2ca1d093a1ea410d81ef034a1e844a68737034e0acc2d088ef130e08ca3d0c649031a1e824d6c08b0e7d267e07f8a550201261e04a88be8f27064c3c9449d943a183c4cf41a7943a1ea44c3821b0bea253439b86130c1e286c15981ef034e24044458405093a112c23b8471090224dc51049ab827e28924d4c9e71381252e51183d7149e0f4203ec07d0a2614a44d4894b138e28624d4ca15144626a417b8a24929715fc50e85270a5628643898187129604fc51249a994460fbc1eb499f826604bc4cf8a1c929721f44a549a58f86) (ReplayFast.packedGroup 6 0x324456f8c928737193c1cd4b0d8f921882585ca1d0ce61c4c3244b098c9a0b4230dc62b0892153c30d49db93b628ca583c7c10f452c1650e86730c912c0e106820b0c91228e61688a29097351c5108d3306fe212a451c91511452c062c8889a95cf2b7c0f848a38952221450246f59a8e288469e8d4f1145053649186208277053409d46ed8dda1bd40f946198ac6156c30c4ae59922326a56ec9650c1929662f889f114b116d62da8450954714fc2a18a30940b2b745518a0480872a8c56e80428baf2b9c2eb46fb95ca1bea348caa315ba1a4235dcae50d751186572846082d32a8c0b442a595462b74152469f95462b7434f468f95462b74347491595462452489caa315ba244a488caa315ba2442165caa30595095e551825689532b74254468d95ba2a8c34646a795ba1a9a005cadd0016318c63c443795ce10da228cae708a12bfe5728d7a95fb2b746304afb95ba317a57ccae51af929d6513866b14ea14ca57bc20d041617d23f4c7710fd100e601c80308c6b04fc31a461b828a186a57ac2ab022e0412093c445024e112244dcae70d42226a579c69d0dcb1b941624af1808204fc0e3c4d5038d2bbe3e187050f092bb618e8790839f028c05081ce827704ec31a4aeb89aa0d12574ca2710e628da573ce9113e63a4a572cd71110235ca2d9cc8b0b65115622a8a2095c71e7c3e387a295c3151c513854f083a2b5c3084adf8eee093450d4755827e1d5256ecc55041a315a473ca1b18fa32244734adb805a07c256cc1a51c6926861f789a0959f19fc2f24abd87de2af2566ca2505ee09023cec18f0f392b2e377858c959307c401e85a0958f289417b85470c552b1617b834e957b00f41a84abb992209246494ab7849a31946498c6f13a52ad650a808907de0372559c2b103160a3c05a857f05112ac615880b511652abe3a8814303952ab65518ba9022a0b2a460c8c315a2230232bc1ef1372195a555ca2109da0c7c1b44aa9947a25aa4e8c9d115472e0c05b8b848e2b31c46428560841b083438a8a1c81cf039c29d4a9d9486354a54dc54708360fb453a866a92cf21ec4b34a998e1e1c440f7456d944615b4567863e9053288c48484a68ccf20a43334a978d0e0b423ecca1b0f9e1f6254aca2503e20bd41e14a8b942a043c4454a87943a1c4c2fa4a81858a326c65849a99352187a539ca25028611dc2214a53827e1112036c3cf00da0f5a40bc15b0ce90b1640b82c48b1b205c2c642cd902e0b32359c8170d65097e40b825e854b205c1524a4d944a151c20a862a9453279c385861e937f285445088149377288c4e3850293532b0430c4937944a07ac09f8a250f3215541fd45458a8a08c2445ca1500761ca242ac87d135120de4f9887d13810eae5138873075520ce02c880a8fc3289c3efc87d0c3d1df664f85b30ba620ca381c3f107de23ec4398a228dbf1df450c467794361f0438d81ef0c9a11622fecc3f0e0631022b0cc9d18ca1a721c1c705129903966ad8d5d01ca0e0a0b1c14b02c61f7a2a0c3f112121f2a29cc71308ad148650d82b1047202641194467837a139c04d846c86e7289412084bf05070284315416f8b8623b2055ca150156278c0b78a1b0a5e14a4440839314462864494895f143a0a0c147434d8122280a189c9f7014d0afe4178a7284ff209c484853a849f28841b98a4d04a5030e1f882fa8157288450c80ab04fe2852055c52902de286c1898a190e26030c1c98a230a4214bc056816f1442145c05580bf0002285423380a7049e2ea445887db105e07ba127c001018602fc05680ab0a5e145c290816f1442286c50a8467014e0afc6488c93048a093c124824d05f201041a683f707d6150215fca25102e36641c98a230b9e22046b98d831a8e28841bf8d330a5e315463286a7142a17f45cc82bf0d4609946308c730d52030c056816f14360edc6168c3514a6317c63e8c8911ce1acc35a86b908c21af46378c85022a010c34e8c9d196e0b345218d531ad235f46c88da51b76370c51585810dca0b1469d8d4f1aca35ec6c68da11b6e117c16f8e291c6a1b7c50c87130cfe14a42908517137602ac05f844113da39242b08e150a710c4e50e8a150c0a0a3a13fc0c3015a05bc50d88270a5e14a41c98a23111602dc13f80011102148418989090cee029c49a8717141a2764307860b0e26190c1a98901080a14ec28b80ab0fc22894001827f05620a3c144818b12d625b4279885508da24dc1e147e18fc225ec3a5835a8fc324d405580ad018625d44b684f308c6057c16881450ab91d2e3d287b90c391c5e4bb898f12e919de50e8605051d17de38b871903dd15062ea854088cf286449a87130cfe0104233815f05a228940a28a2888cf286c2338463046e139c33b80a5025629ac1a5834706f20be41fb82430ba9158650d847b0566010426a834b068e0dec1bb837d06f20be41f883f7062a024447f82fb0472173403a824306be0b1c51887eb07b6092c4df45398882288470e8e311c8a164421c8437106e11442ed85851ca212fc449416f8a5e145c29488810726288c05580ad017e030c000856115022864512816f0bee28640b789e7144622d449a8d99150e029c5d4881718f6315463286a71432174c3568ca904be02dc5c182570d4609946308c731912327c65a82cd05b21c2c43889e7144a110470a8e291446)))) (q (q (ReplayFast.packedGroup 6 0x2ec648e8609083d027e11983a70a12029404f844a85d338a422082e88e7b190439e84a6975f247430486d7018a1c3c51e4b918fba289237dc20f02710c4618886fa8337066c5c845058566192a244c4890a092eae4848baa975b1fcc51882ad14052eae4138900974f286c15e8ba695f30d6457c82f895871edc30e415382a6076a330c6590cc22b0c50d48cb8be20d0c40089f111952e9e50d855b02ba08ca5d2c7a9153219225d1cc6f13a62c8a5d0c4c705752e7e2c183f509c12e760f3800697370e041da4b979212133c5974b958126280a1a6c10d06992e4e0a984771075035606380d5049d2e460c981ea95af1c4c3d486d68dd7319463786eb14312a9e3088ad70c19041608681048daf1924553861c84f709ec36b4b8f99360b325a3c251168d2dc650d89f116e11dae3b58a1a971b28545cc8aac91cb05144724b8b8036006400e8840971335a435d4b419596174c50c469f94321a7c2e98aca93df15fc4398a26909f02d442749d58f820a6c30e48c598de27523e8c5f111891bce5108d4706fe2d02310c3430de61662169c91b13de1f4431042b785a60ada5c3c82712dd273e30489ce970b184c30588fe9707278c50688fb126224bc0534b45841a1c4c29846e5841e205a242ca1b0f821c1424242c58dca2d141624b81859a0b62171cdb705c52d2605a8b4896c71f1c5b147719492354a323c003068501fe108807e8a8b0a642a244859436191c3b88484901f1e7c4074aa5954a11625bfcd4f159634f2572c7050fd20882375c69b0e290b6e45081f085930b2416d45618ac22b92242c459154a1212374c9d5164517fe37486eb1465178e2f185e90bfd2a46548853296930a3c0be8b4896fb095c1674b7b9ad22bf25bccd990df92dde0278628969f2d3c5124b759b4e36ea5aac9ef029907fe61f81ff18812026108880895430434088810f16a920a64848829154219025b3c2970fd52be6048899e956f247430488fe9013286c15e833c8ac331f450d8809156e15823bccc91192615ac3bc835a94bb277c1c74a4b8f260c1c0f546ed987e1bb462046b18d6221524e4c013002a2972411c8230282292a359c133026e2722322c92d0e1e191216cc6b305b1097e12f82d88d6b1acc35a443784be1ad2169c43705a50b2621b82c88d772be435d4b5395f2364a57ecaf91b210a861508afc84cb099457e42cd996e0b3257dcc4b15f5190e2fb864295672d4c50e45ab8b5628722d6c5ad14392a6e1058ab2942f2a6c513493f9442101402c836c8a73182429c46058c0a2872008c011142d21d649f8a14903b007c40e47558826060426088568bc321d42f0438388461d52018c0b300610a761c18a1c8517016c1454189860a0a7201cc18900711c7601d810f03c20134314458d96ce1632224c449144917be33f8b5287ab286c38e85ef0f820f524d3c10f134d2dce04981ea96e319444d245b78b7e16da4d2ca1b0be2269217ec2fd0c712dbe14d828f0c912db60bf817b03d5244e489858c8927124c71e4b6b994e2c8a0e6ca1b13e21f040e647a38f821c143d1423b8466019411d4b0d93d62c325a9c7c10e0a11ea589cc9b0dc91c565a987148d2336646d042c58d220b124e7c91d139d058e589816286cb0d8c1b280fe82c312a434d414782c2051a5b4ca1d0562082c13e4b6798ca244a5b2c909104e24025b1c5c30da1235646a88c696bf0fac2504a45943627c42f887cf039b194c38641cb839a29140e5448f891e2bea57fcd6715fd157e50a80410abe2d7a5b0c2b30c392d7e06d828f0c392d765138255145d175e0d285d6969f1fac5a74b5b885e10545174b5582262d525acc28f030a2bc25abc60b14792d56512841515460f0a583c67f160d2d4e5a28c9a96a30be41a841a39242068c2cb4b4f954603025a6c55501812ade2548005156e248208ecbbf023a2ef2060ca250c56297c2234039818200e25a5c54f0a8e140a5a4c2b505112d1e25785dc968b174c63e46ef8dde1632573cc9119260924573475582f61d525a1c2bd01fd202663e8c9b0ac220243d6424d9922324c126824905f12c7639c873b0c6d16ae3e185aa951f077c58e42df85be38d2377cb2b0ddd11262248a8f08852c3e6998a211a8e0dfc5874809906a12a22a4c54910112d066a78b38967f029c53c4b3d9212209c47d4097812e20ea0e3c041038d2cee65a82cc89c3312457d41fb83f6138244fc185102d17ae1bb889e8bc317842f54b399aca2bfa59bca27138e1c643064b3580821e82599c9a3068d2cc616784a8965f10144804709921214ea2f5c7090bd50c6e1bb831a8927124c71f4b2d895231c2595c4a90d39176e2c284518bb61142594cd3d1a9d2c9e6b28aff1b191bd637a8afe87ff0ffc4e04b25987e3104490821d0dd9226e0d28e7f11352c8e65882c4964312a46388c84913738d4724858b11352c7e51385f70755212e0948a30892b212c57f4493892612540f84b1d852e07223a3c05301661d1a58dc091021a121a322c63b0c8a2a5a3aac20f0ea929c64e38a70963300040534031806e00c258bc0a711f52c56327866c939f242441389028e8b273c4e68a328df707bc2f6c5ed0e8916b63e385ad157e163a152c2a50df60dfa589caa106a52c4649489e312bd2c3e37c86fa8bcf1fc41da4147828e0d0c2f3847e945f289c4e38a2e95bf) (q (ReplayFast.packedGroup 6 0x1f820bbc4d304dd05461fe89c08273131c44940e99436279c1e088c302be0c1423140cb8f3a131c25b409f82ee1fe202ec05d063d020e2ad83c880bb01745138a19010610bc4358a2e810701745138a19010621ac53f408380ba289c50c89c70e261ea4512809f09da020c0c080e9010601745138a190e261ea451284ed142a032c02e8a19144e020c38984568197016444488a9133e02544358a370fc627cc5c980cb016a136c26640e9897e19cc25b8b0b04f627bc308826315ba27cc47d80c5172628541f884050b4e0be444c88b11065032e49e8103021e0c54064c55505fe11b2041ca15016e286402e8a2709da020c50d815d10d628dc2b189bd019201745138a1910d6180451740c980b20af41a68bbc810701745138a19138e28d402e886b144d017650a80cb144a106c04f84ed00ba032402c8a190e0a1c3c3888a1b057a020c2768a2501960174064805914321c1450d82bd0e221c3c04f80e910ee133c48488fb120202dc202834d03ce02b40a88bbc81d31c1450d82bd0e221c3c02c841b09da09242678867121223ec48080b7080a11bc0568111022605445e681db03d20274074408390ce12ec25f85a7096e28f42bc857f02720af402c80b7069a0be40418bce82732efc599836915f22f340df844881d32a8c22340ad820602b418a40c980ba032c512841b09da28643d48711179215fc3398bae80bb032c1068a250836027c07484bf0b4e0df41bb80c90272286438287130e1e1c4450d82bd00ba02dc053818d069a0004287850903e2066c0a88318831b04e40658a190e0a286c15e80e9013e289425f85a706ee0df420d80b7069a0dcc0f8405d94360af402c84ed00ba28f45df405d8326017209cc0c90196182448e89fd14321c3c3888a3c819303a404f8a25097e169c1bc84bb032e0634065820d083613b406481970196063450c87110f522eba064ca190f521c1438781390a7e150c1248bc515461fcc2c784b30e221c1450d870f10ce0af402c85a7168a28f459980c5177e17341b4846f043e2be40648b9c827328643828a1b0e221c3c3898059097e169c25d820d08360f2429985590aa615cc3f9845506b218e40cd8139176511563828a1b057a0164276836906e62be2124c705143615e42ac8b4481d324240658bb700b22864382870f0e22286c26782bd10ce23ec48080b7014e101407f80011721032e50a8a190f52032c05b80b51609032e3398181019628643d48b61144a106c04f84ed0492060450c87a916c20164512809f09da03a40658877080a2eaa074c6fb06da03a45e84249897e169c25b837706fa15fc287861d05662f520f3c05909da02b2065ca190f52289420d84ed097e19cc0f380b704f6032a0f3c455013e289425f85a706fa0ddc276841b0ce612ec50c87a916c2079c22a809f144a12fc2d3837906ee13b420d8673097628643d48b6100b2065c12482b317ae065c1bc837d06ee106c20183590c72066c5e983730a7e150c5d68093053a286a5ebc10302220c541b98aa30af20b1c2ac829d1435079e25b85790afe18741598bd501070de402c8aa317ae0be45e681e7010611225ebc34d053a286a5eac05909da2f3c0f8834d053a286a5e9c31503e20234501445594321ea422a80b7016a17d222aca190f522d8402c8a25013e13b422a81810ce61bec1b680e917a302b418a8bcd0982050c2244bcf979a111c04e80838106076a22ac40510ce2eaa141c283088902b60568454979b028c04d81da97970e0453d46478c8e07c2405c29b06d91bee40586fa96c318245b0857f14321ea45824b61944a106c276818117910db602c845d16c2040a066c36d015b03341b4405d86d20174056848080bb03fc1b4805d015a066a317c0b30c5d2f2625b84be978f28545df899e978b286c15e80b7014e285400084bb0b4e0d340cd837905f2024c0a882330aa62eb25e1c60915dd2f0623086bc897712ec1bd85a6977f10140624bbd83022eee3a881da9773298c0f54bb790ce2ec25dac9c706a5130e45784c3069d027e04f831e954f289c38983aa94ff289c38989c7154d28d6513871f1469027e04f8a14818f03bc063409f813e289c4358a7f13c628dc50c4bb38126121a5cbc05106d929fe04f8a2710d629fc2178a2f143129fe53f8b97057a016404f8a2710d613b450c8713138e28bc51b86a50cde28945c98af9127e2ecc307860b04a92ece56e80c4972f027c513886b0c1224740628a19144e1c4c4e38adc818f031c2324a37944e1c4c51b4b918126066a574c0ef018e05742344a7f813e289c50d89e70e3e2ba450c46fb96c203fa04fc09f063d0e9e4bc89748493065c30e40cb896e065c582409f813e106c512409f8ce6285450c8b9110ce28945d980cb0e221c3c38282f305da29fc2bf809f0e221ea45d7409f8e8e0af412482bd10ce064c0cd8481013d09263ab80b1013d04f630589b682730af402c84ed016e120409c813d147a0314202893f15f20da2065c2f305da29fc2bf8a190f5209ec30e86d70c920acc3058747176a032c0a2863d013e1bec0f540cb8e8e0acc17982ed044209240cd8756813f01641a685730af2024c1088a03133e04440898315172e032c0a8809f00fd0926049821114060c5412483a6976b0a7450c4bb3972215fc50c829d1435032e50d80cf01961b540908247074d) (ReplayFast.packedGroup 6 0x289c22d85308c4b289c3128ad30c191ace4fa8a1a8cf31acc50e407f872a01fa172c31d05c911c633c847081d702c40754177853205da436ca1b154a198a07fc2b301fd1ff63fe8a1c8daf1b5c50e48238652298a3eac7d516a917b643685ec826704cc411425b84b636b24aacb9f091d251651d8a269263007400c8920924b008c00f8920922729ac28747bd931a1ef22ebca251c2a175a414c8291445238e14289ba87ff167c1ff4081942a043404080dc91b7167c308474b8e96287243bc97f0cd225ba01fc03f10ed0f661ec8b08805712fc0154357841a0d5c4d88530914326442cc4899943a19cc5d24889974a287243bc37d0f21214e4f188c88f3728743cd8ba49057131c02083ef02420c7c450899d05d61e72407ce451cfa2c02402c46d14ca11a23c6ca1508ea0c543c6829916cd1fe6012841b0fb901ae035806104691f8e03a806704691f4617a80c084b736bc4ff825a8c37289404580890aaa186a3d3ca150082028221ec43f028610f44a5806d0da51e3644587230aa91dae51284130fd60fea39fc10d0e450d262638348888f0bbc223411790ce273a003c2ad022e001a11fc07500ce08fa123c315048e1fca359c58f157e11ea287c50f12dd1a062638b34832328b40f5407f810a01fa02bc1eb0322015c0ed465f897e2b12172c30105c918c6216862385fe0eda300ca1b0ede1c143b545c58ce620aa281c4e107ea123a252c1090206025420289e710fa22fa24fc8db11c628ca03ec55b00f9035651080d506ee169a24ec9951252102224dc5cf1b09032606481f088e31c9419a4463944a07c417983c287232874389873686b3285401e810f01b50cfe22a8b22861b2894176824086170bbc1e84233930e04220d0c3590c5104a615e834c823f289417b8372819f24741c840c792aa2862012c0251431028650a88a1062a1ca2023c08901b900965108047004a288c51282f6813321f44c04025952615fc02380a1142a287430085290a26147429585730af202642738025018e15fc50e80250c16183c2958601008e285454982850a52144c08f815f143a02dc4e3887d01d604a40aa807f01160214281831f019d04a650d89e70f82289438684c1012a13dc4e486310116140c39f83f10082168208fc08702b6283c50d40c7818e11ac2318305016e0a1443e860f0c16047c0758013138e01040948a25067e0a142aa82f7135a28fa094c041098e03ac51284f70aaa2b24239831505f2013c1f5849d0c51047e043821b0d6607ba067c2f90e8100962bf852b142a028450e87130a5217d44cd829b14f2131c020867f08f62acc1598a1b004a02c4075807f067a024c0aa8a03019e0482012ca1b0c021474295879d010e14440128077012208ca04cc87d143a278c5068a25126224bc05384c1050a2874389804105ee0bcc08f879d0f4e1a0405882b31436024c50182330472026418a411f943a1c4c2fa829b1336271c578862309020c541c6895d137d028650e87130cfe1692043c5f31771011e51080470142288c0438a148143011c1f88a210c0214a42898a15010e0f3c0368085004a17cc53181ea810f150418f404790fa2a4c2bf8a21010e23ec2e28a25142a144c260812311fe1804294852b023e14ac29486011526144c51284c1024612045108a6303d603ac0608445014215fc50e87130ae615e41868093008e286c48d89170caa25944e08a0d0b3e288c4a583cf04560fa4085812903e2127c518411f94c612040f58a1d0e2627243188a230116271c31b896511722702075c08d1009021e51086010a262a4c50a849b14c6021c0f580e9944a130409140879526144c0608a250982111405081450afe28743048a15016e288438985290a5615cc2bc80e9010e23d42bf8a1d0c16183c04a830d012622fc50d81a1014e19341e0878d04aa29f2043c9c90c622014511808b010e271c185865f0eb611c41548003009e251450187e9020e286c08f82ab169d03a651284c10afe287451085290a26147429585730af22a4c59780eb09ce03a2075c0c1144a130422280a10c12285405b88050eb60aa4075449b8afe28743048a15016e288429485130a562a4c418849b165e1f442bf8a1d10622cbc5108329094a126c30085290a2614742b98579152603a409181ea8fa3048c2f988050eb62544075412394a62892074c095142a02dc0468093008e048c50d8609142a02dc3898b83088a11c43ad81451542000c474804f02060a6c1598ae5119e03a2091ca2312960f3c1f480c1088a042c09480a103e200ec474804f093a0a5c5188123062a18a23d7ca25027e09023adca2509820f0a38ac81d0486092c5184655943a1e943db86548e0f00ec06b46018c020bb451246fb8f721f242cc468d862a157a311ca1d0e2617d44cd829b11411806294885314411736327880e8107020c5134563853629820bbc3f302ed14ce1ef850f95aa25b2073ca3d01cd14263838b0889b731bc4738c8b0ef9133650e828f14b90f46030806707a112ee14d820d04ba192222ac9d10d4630d42708c710d1a1c5450c43698e22177a162c68f05890c6637582cc84f731f44894171828a05c2137c0931685092617a8750843f2ea408a891483d31c143ad41e7923a1f4207fc0950c4603fa0dfca270e3e24920cbc7af11422b6a0c9ca2710fa15920c6ca2713c6))) (q (q (ReplayFast.packedGroup 6 0x31f410c88c491cb2cec1668293194d231664889d2915b10bc212896c8eab286463286eb16461d541058ca68c3321ac30c48a5947a12bc3a64891864618e2446c98514391ec63e087b0864b0c944d0401d8042008c00e85c9944a151c4e7402f81b61724017488b92522b3a410c9e310d627023efc0db00d2065a3ebc78f11f1129e5118867094d1f363c981ea86af1f3c2f883568f7f322464f47af8f7e1f5c51946f3944e082c17e42eb987e310437886f7146502e605c843306820bac3e5458580a207840ed445f928a289a228cd991a8e29246a986b7114a118457e8da50d9e1a2c36d8dbb1456069471a8e490b1610e416484510b0a39147188e1d08be36dc3798da08f5b29ac26389708f4328841808a88845f057c11789a4837717c448e81ba8edb07cc3f485e90ed90bf6513855b08b50b9e17382fc8f2f288417c84f1172e22b202bc75100ad1bce69d86f28f0723f456888fa8f033194162414d93d61f344c9814c847b16243c1823c8de71bcc6c6449f893e36ba2ddcabb0b761eb23afc0b514291d6e4e189d90c211d3633f899512d508d64bf82348c4b153c2a386248dc70fbc020874c8b4712fc27684b6890712bc53d439b8e1e24b41cd447d943605742d14167905e059a04dc42501350aa6154847d09061fca32ccc41187e32446498adf0f0216f231ec1f10ea200ec3d04635942a0a6c02080d88bf3289448f84bf006e022450645e7863e288221ecadf0879178e513846b13e61f7a2e0c4fb14c616e60108046899f02dc47c44ab89aa065c17983770689071e0a2863d038d11763e08a0088b300840118a21063e0be417f84e7049d0d5e22c83570cb1112e51284150fd6112a21ec5d30f5a286c0018abb03e1103609784cf0b710ee62e086e306610cd63f483430bc607ca194c92b0bcd08d6413823486131ea44fc8b06846b19cc28740cf8be227c4067406f925620b44b9406380c601bc11a42a7905a20bc58f402f80d200bc3c84293841609b650c8c65118908c6149823084b328540868ab4845317e4001825a818f219c5b240a1842618d204cc60f0142289c04c8a1b13ce1e5430582550fc102665108609142a0a3c41180c7095602dc158834d013211743ca84e7144a26c406487d10a9e1a92063c0b7031617ec1038209103e17cc21388910982289204dc4c701350286212857f08ba02dc0c58a25136213042a38a630042285414781771442224419383290546011c14483e905720a9c410876b149a04fc1d080eb010d02665128099144e106c2a384c1016e2854305860f095e0a3c22e818b0612262c53180210142010204dc31f112102663ca80990afe182c307818c81332854147845d07da1e5405b878f0f2e0ee451284c10a8e106c1848099115621f441382dd1536265450d840d04da0254531805b021a041a04cca250772106c2a384c108ba02dc0c58099042618d409f812307f60bd404d8046813302dc50a828f07720c245128929098211743ca87870f2e062c063828505de286411481f5006a0cd4305809884530c0c0f582a304b20a24280809504520732063ca250836151c26089e3088a030450c81450eb600d4181843d12be2234063475b944a106c05b861b01b106361c0818c861328942a384c107de010417b87af0ebe0c221dcc7951252063219ac64f066a0ee44724755943631ec2e98af288bb02dc50a828f12a2222a1f6c75b1436289451f8a2307da297451d87551062130420980b70c1228541478a8b14c628541478a8b003e117205dc0bb0605298e27d87d094bb153c2a38a3487db28fc5118a2514761304209860f10fa26e44408a2707da086c10a8a53144128fe3ad8a1b144a130451d8a191426104c50a8b49042608545298a20947715fc513887d0c1e182c2bf8a270eb6286c12a88b688bb0084086804705ba117451049d5944e0a8c4ea4857898e0d0442b475b94761e540c582af147e082c304860f0c1602dc5128a15004e289c260841304aa18942a784f70eb528fe51d82af0f2a02dc0c58609142a009c51284c10826297450c860f0c1628fc5138255154d297651184fb0eb72854274875b03e204a4510402783c20134087803b004e18a251fc0b70afe1d2450a4a3b944a28ec51f8215042615fc260841b1442294e2f982ba947f28ec2bf8b4914291cd60f580450c69198e50d865114f61cd43314a3b8f2a182c513860f070206320eec1dd028607422aeca2505de1572041ca270a8e10540414a2d8ab610544f648ad915a07c2506c045128d25164f189451582187a4fac45f16f236e24f7c2b3056a19e2338c713143116e633885b893ab289c5488536939f289420a87d1944a07c42aa87d09393151c51249bf84aa17124ddc2bd00b2076a4d8ca25098213ea023ca15062a011c0f8475b8042057457489bd0d4a153c3ad475f864a1d7a4d6c14303ba072a4ccc20f042217ca42bc18110ad262638f8b069223293c14283468b8707bc2e187c485430a8461f826504ce306c5378c4089af289426b89888f1b11dc3c644c3863e130a0f4c7c303d10b161628a188b9b04c42e6445593aa28721ecc13107b105564888454814b286c0aa8237014a20ea4c8c13117950cfe488833e930f04dc5cd498195ae28724aec31f174115161f9854490d3266458645ef8bde28722f3c8690bcd14c64358b1088b7) (ReplayFast.packedGroup 6 0x21f4142816b08362884012800d13c602dc25f831f0b4e0df41bb8037080a167413d843504820dcc0a28315033a000440188c3012a041c02a835f03d601e425b419d88e2029a01bc19d14420a140b5831f097e169c1be887d001a0fc44778347006e0a4414284bf0836223c511854705b50a4642983051006029c10d8386833b2884142816b063e12fc2d3837706fa19fc43e860f0c1600344f18291086a10440ce89008523278c43e88610c16183c1c082850836214c1c58803014e104413d829504820dcc3fd814503e2161c4c8821d052116763898a18886b12fc1c082850836184c13d889714460fbc16d438783d602ac0c842db94460dcc56385f910a20f32119c103080a08ca13dc54f14da2084511426f968209ea0b5c929001a1d3456789950cfe20c40b5897114d6182c43e8a3d11ea23cc3928471170a0514512826f08420b6c21a89a1144614c450c42db88920bdc5118531143109be2ce8a1880270164137400d801a288c43589e3042e183c1c0895f1431003650c89e310fa01fc50d8929124e183c1c385c90a622724042800d00260c0c16d8285079e0fba2e4c0a714361c7c49486870f82198a1c3c929010a00340098303042e278c43e8a3d0e4a0fbc4e08387143114b64bc85d88a570d541ad89008a471edc3004249944a04fc0bd81230492072a228c79d02b61cd2223c4471449101e2fb87da87b302d4158834c86af259415342f1816a269a16dc141080e261a154c2f1098e0b6a111c357144d08562f8891d117d084657f8d470df10816102852b1062085450d82110a5e14b427380cb05ca2892102c2151436082c65389d10d4609946328c73143214ac4188223105a20bc1028899091e239c59d800b0d52209c6998437001e39446998e29142a370c5128e1508821b8c5118d830b9e1142111ca25042a286c1058a1d1432285441888270dc614c45114205942a085450d820b143a08145128a191062209c37185311445081628c852b142a136410a8a1b0416287430589fb016e2864291852d041a0f64159822305560b0441d82a9040a1fac51243d98a46085450d820b143a182450a80b7069a20c4413860b02d620b44798a190a5a190c1ec8a2489b30fdc14c84d88b7b100c27782c687b313544f686e305f2288c2d389c7050a0bcc32384a6842b085450e8a151062209c1ec860b143226dc51186e314490f6610a8a1d13f608343e0861d1432287441789fb105a28f412a83d90e761ac22b6c7c10f6908562978215042615b40f582e5144915b650a88311129117623b82f8826f0c041db412f826e04bc09a8a1d0cfe029c22e453784ca2744351451f943a1c6c2d5451d903e205c0f5449f944a0bdc25f841305060f0c17c8abc88d302dc3af847a887726344bb8974881724d44998965162d0f260b286de8783289c4358a3686af109417e43379a8e288435c837e86431bd46c6428782fa0a1a167c6e314490a8e151857f0d050a4e61683f5123d09d626d8b3a84e3319426d425d93e6147430f424f95be2aec3cb422f8a6e2a4c1e442258ec20d72102c3eb0abd07fe451869c83a719fc4ca897481ef200c32b40439752285408a804281e3127c6d640ef85fe11d440240c398fa321204fc2dd01b9005e35b8d471aa5003e50a8115001e306c10686851732274424787550526281413885a5175100564e882ce801f274424787550186003c5d48a15022a010a007c48f0eaa306c0618c2d059e12a400a89a5144224c450c8659130a2494149891d002e0a4c0078931124a20d450c8659130a247430487c1187e310437b820503fe083433f85ab160e12ec50a8275041609cc3d58863128a17c43ea809f0aae154428f832d00221fa439787310ede0a14002822511ae28c42b683f3008d027e3ea85f10002182458387ab0cfe1f0461f8c410dee1bc441a80ef11020c0c4fe8a23105e17842cd809f03a619da077c7d50be20c0450a8c3f18821bdc41a8011050a03bc357835707821dcc3f4872f0e621dbc33585bd11ae043442f856c81df20d4368889d01de248410e840b0cd610ec51240178c12083433f85ab097609cc078400f801e005c4a240c38186306c247875503ca12a450a8b99155a0a4c1908a1b041a19fc2d58213042a0f1c51040f1906223f406289cb0b92288a061ca21091e285442d89450eaa0c8414989a5060213c450a8c1b03ca12a45cc8aad14361f0410687a1049e03dc07887d90c1208bc07e80c30f82083433f8a19066e157a061c67f0b56286412e87a70abe030c51143218416123c3aa81e509520a4c60d820d142a2e644c98aac802b269460d80151436082c2ad8a1918ca329c59189d1091e1d544c28c6f0cb22b7c46284a9059e30b40e7c4f3132a26f451087511375005600a829313a2123a00ac321039e25cc00a801714420f1a0e7c321134a13cc4b98995183608345108301049e27441bb848f142a2e643aa8115008218bc502825d04e62ea411781cf062a036c1f883330c72220455b422f88da11a44f9822e8c5f306c50a8b99022a274450286ab0b562ea2190c32100aa2882190ca15006a18bc51083208d571b043558c2d18822cc24d2c4151449264e33f85a4930b286c63e820b18ca329c5d145618ac22c8a149ca1d19520a4c5914973928a2744247494585462dac3b0826c923f30d427048c59436)) (q (ReplayFast.packedGroup 6 0x21fc2e1821b1495010e4e886a304ca30b461a850306ce010c1c386eb170109d64e886a304ca30b461a850306ce182402183870dd62e0205ec367017909c661a82cf09c101160228a1d0e2609c433289d10d4609946538b99130225341b983b50a0602f2138c045194e306c13382650016319463986a904be2cec26d89d1091d09364238566820b1aa413a402d80d200b41548b50817b097c21b8b3a808b011405e8a251252093c6998435144225fc49989350cd210bc05a83df020a32a41278d33008a10d45cc89d10d4609941fa8935126609c44e886a309c209341b9427186ce02644e886a304ca31d463284da820b13cc1278d33020a1352126c86f12a502f605e827104c609340228435049e34cc02083ed0f5202d44b28a790e06288c2ae80d884e3093c6998435008a2744351826519520b6c12f8b3b0d4609941fa8c6518e6136c27082710cce0954301895284e32e641b9424d886a27443518c2d0542093461682a1086a14e45d482570d460a4c1b38043070e2e0429c8ba904ae1a8c14986ea849b32a416d825f16760a4c63a8c6509b502f60228435049e34cc12680b5051e05f440d8b49114e1ea4332817d051e10bc49a893312fe02f43da87b10d9a286c5c382070412215a126cc2d054210d412685391752095c351829306ce31d413882d900860c62126c435049a0a4c4e886a2820b1c4c3d48539014e1ed43d888a90566286c08289a710fa03bc0f88555145a27b422689f30c21093629b8ca906ce31d412f8b3b18ca136a04ccb3b04bd011605a843518ca01141278d330b0e026410687130d0502663538a25050e14e45d482570d46099463986a901321a8c14983ed0f6a1b34204409989b62e042c3818b051e01043d484bf18ca02d4637826d153617ec55382070412288c1a083ef05ee02641a887b118fa321464d824d14410a1e3538ca90a6e31cc354825f16760e04158884e808b10d405a824f1a6613fc2c38045041a1c2c50d82b1116501161278d33086a161c2bf83ab14460fbc63284ff0b3a289425f8ca9016a2744351826505b631cc12f8b3b0702136c149828f050e082402283ab1446289431283590b8116766548747185a274415086a305b631cc149827584ea097a2c3c66908f113fe1318713086a19941278d3308f215fc43e84fe8abb289417b83ef097e1c4c05a876506b2186a27fcaa71446289420e82f707de12fc05a876505061cfc1ac8a9488f325fc238c82712d910d621a89d1091d10d621a8ca91836099c132836718ea097c59d8c6509b510de63a88e6886b093c69988ab1752045460d826704ca095c24783671732281437583871701104612b86a2870f31d463885b2849f093c6538437070e0ed2207cba904ae0a74247438784ca2744351424f849e099c132800b18ca31cc35486b509b627444aa4381943631ec2e987be86bf043404480e2859f2b7c49885fd0b7506de51181b7119e190215dc7a90e0a1ec4207893b0e3e2794053800d125e187a14ac2f30b4d093e510824f052a306c15d8c1b059e289c1af8c1b07022744351438185260794270875f10620a3c0208b9906e618241c0838314490e061e3830714462474062435f94360d7c12b8ba9178628621afc6a30a060e0450c42bb85760e1c63a83670d6a319426d42bb882209944e886a2852b32a421b843500161aa46328c72849f306c4e886a304ca002c1af84711442093c26382bb06be27443518265001611e428186a3052911e663a86a904e21ad215dca270afe0aec20d8a2488e30a4c63a86a90d6a239c26d85b318ce31c43828c1b0f522c1c3048042886b09944e886a2876b002c3548c6518e50e1e13286a304ae2ea45e18a18859f0b3c50c89d10d46140c29c8b9906e50b3e1da82cf17520e1c5d482570d46099463a8270870f095c35a86a3070d0ed61da841198ea0d9c47386b4876b09944e886a2870f09941b3c00b18ea1aa2167cbc314310a5660d8b9906e614e450c424f94320d7c12789d10d460994005829518ea1aa435a8c6509b50a563518c1b0a0614e45cc837283bb13540ee41bf925206fa127c35f13a21a8c1328a27049e286c63d82950d6a0b3c3518c1b0a060e0450c42cf98ea32243be424f86be306c339817d144227443518265001601041578a1918ca1ea463986a90d6a136c281838118fa322464f8abb15be0ed430488d90e1e1c4451e8479070e031447e8a2307e20b3c27f83b70c4613d40ae824f0ea20d9c0ed43b58a061a8c5d48115173205a21c3c4050f2d0b3e60d8235059d0e063d48705160e2e643048373975204540b4435f93a21a8c132800b195210dc3548c6518e50b6e00586a918ca31ca14acc7b1436002c35686a90ba6319c6394291882603ba13dca3d12e909be14d828f0dad09060ac8674835b1a3c13741ab9c2a1afc34587010bad06763d48b0a81c306b40d580e0801b28545128609001905ae260879d096d04ce2ae8086806f182c099400d8c1e182c1c0887d006e05ac510800d13c60674043821b026506761c0800103de10442e6861304f605142ae8a23138e2862099c0a7147a0ed201bc60b0c1e0e04142816b0836278c0ce80370c16183c1c082850002200c0998a2302d60034510841b0a8e03a20cec0a7082209ec2e68145088a1302074c0e9010d01e618f819b0b4500de305860f0702) (ReplayFast.packedGroup 6 0x574404423b8c62286c216815d0ab613c40bd820f047510b6216813703d500de30789b9006d1a1e48e86090bda28f406245238c12247434389690d1226e447c43418a46286a120c4d50c720d02091c1231449084e10982408abb286c63d85d30ab915365b689ba864b0bdc19244bd897a15341f9823086832abc0f8406380c61c8a054c0b109020d0405483468a8b34cc42144c5898a15123eacc6517451d6638287c30eb1191e60d8ba904ae31946378ca7171a0582069c67f0b59014626a8295135a010402882f91082034c3c842cb8596109a24fc647093d1f361be871c8f6f1d344fc85ee8f63289426a825914c5014617c805103e11e9e3a48a248f4719fc3d147818eaa1f320eec28f008207723bec7a5158502f664980bd1921108e2118d3c84e7083405b827316091d560bf80308e9301041f782f70dc62a14575473f812a1aca30fca1b0e0a17a43b9861e8e6b241c480423b84762eea0b0c161081908461088d8c8bff30d42ff464b943627c4325454b8ede21b2221c54b08851c960be81830cf11c7e105875f0e911c063898a268d3731f434d42c583020b12211c42315951be633986788de70b342e98b8e859b2cb416641d783ae276a375c10b01811b7e59c849e8ceb288c43586748c9302dc3af864880e701cc1e943a78ce60e9a36bcb9301911b4e63284da859b31f46428423059903fe07f86b28d9f0bdc2a3806c8d8f288c1f78085079d12a63b886a281f734ec254402b94460bdc1eb865f005601b407d469b965a1a6a360cb2d02c112a622684a88847319459541238846048a35dc7c304750f5e51182f70a8e0f5a1e7ca2305ee151c1e746b78ebe329a358c75f016e2c12290c20b0a411abe048810d021118ae51284210c551aae1f88900895b10bc34284ad12d5030e50c8c650e1631bc06145598ab22872353c8e709b60a7463346a396f60dfa34ec3f5165a0fd46538a19053a31f434dcc8508191a3e43383528d07155c2a88a308d0310144d3467d85ee0d42148c4e7052119de69e8d470dea353c6c6849f1b4e1b3c16b85cf1b7516b650e86090b5919d65da8a2284730acc3e082388cd713044d646679062101447c466390620fc447d405183c2014431444359a7610d22f1c05b0bc5196e14e8c7c858b106c162459383de094453d40e380820fdc14c80e2891334f42c9405380a61d820fcc1f90911195e1bf8a2081cb0394510429386320a4c60d451d985a1472254c4a90c8f351c6a744878126016418a80b1090d190630488b08c7b12fc31c429586ee0a521a5c8af069518e61bb82f3069512de2bf841b096d18be106820b07562862310c90d0a75120e41784831479187e32d86c70cc1186e51284d514c50c6618c84e115f629a400a44f789ee118a206cc6514322a0420685d318fa2caa309c705129915660068a868aa7154c2ac88ae8c030be401e87908bff13840f245fd9232241c4814427965607920dec427060206f22fdc4e710090276340809d0a2117e650d8761174d178e02c86d08bb323442ff86208baf289c4cc80828b9b19f45b145c9868623022e1c3b511cd090e1558243012208e22ddca270afe1bca2d8c58911c223740f945a394361f042d8459d89d22ef218dc2f30635160e56382830da515766428b8e8a6f05742d485e284af095c2708afb14d22df228ec411186a2bec1498c1b16f9140e1948b2d07ea306a082c6a7020902661c383b50d520e0404c44ff870e0ed435488e7013105a62088168895335ac57e449f9ad62d4a247cd6b0d75005e5248016889b29246aa44379486005a21aca431aa90b3664e82cc881b327459142a1854231ca1e4c2a118e9002e150800a84cb099463943b584ca31d21c3c26500150dce502869a86cf281434e4329940a31c218cc9d10b050c264e886a284af095c2c142db863e127a16cc17d0c7905560aa878085ab1c141844225844a289a167c9df0a3906360c68a26858b0c7c2d142a982aa0b12144c1410b990a1e4398a7084db1cfc50a40a188460282098c131081906fe0df8a26848305ec120419d833a2872117c9a9144d073e1178a268293209419440bd82920f22021c9d10d46099402181e5039e306c2478367050e02f43af8043017a073c0be828f008a289c1278d3304da082c3a4857b0aea15fc4138609144e19fc144850f108e1e0a144ca21008213c451284d5082a03bc54785a90fbe0fac3f5426d839e27443518265091e31d41b3838104da2e02143cb8d09520e1c18c82d8839f0a1c05e8043008a289c1278d33051218240be820b15362bbc4bf8673104e2e9c5c385c50ab60574048842f039d0a265e18a1a850f02f40218b9913a21a8c1328045144e093c69983730a0631d41448381153619944bf882714422e1c4568286851301145138043017a2e644e886a304ca0dcc2818367056a02d40be828f049e34cc16c8b8111ca0a242bf897f0ce6209c5c385c5085e2884136828782fa156c0ae83d9039d02f65cc827513a202f424787a90cca0b5205ec9d10d46099465380bd0e0a19fc2d54275994e2744351826517520dcc08a850306ce02f412f870516760e1c502894d1835010e4e886a304ca30b461a850306ce31d413a8043144109d6653825f1676319426d4043808a289c01c804304ea0a3c020875f049e34cc5db8a23104e1e0c5d8884910f6))))) (q (q (q (ReplayFast.packedGroup 6 0x28845cc8ca704ea2e346e18e51144e07946c28e15066e11846cc80750ab604dc1c184e1090204a203bc75102a607c203acd4704ce095c1da8b99063216cc59d84411c52286c63d86e90ba6108c1948d4f0366363459c865680670074512854709c2298c0f889f30aa2132c0bc87f30eee1cfc503402b805614e4019404d87fa236a019ca25144600cc5108748806700ac24e803300562884026815d09da1ea43898a25082603bc02c82bd0cca19241a68bbc809b00cc026802b14361ea44c483ec809b0a7450d403380561c4c339897f08f22e1c2588935014e1b343c2402b8f52288c5128a270a8e013420d80330c1201d41f784bf023e0c9403b8a2109da0c7c339802b128e0e541c98303033601e43b08157096e163c28d86ba80ef2f0c50d40758066013451387a900ea15fc446407580ea01340198a251446285c4408bb080eb00cc5e18a1a8067289c512804d0836288c2a387a91442016403a8a27009a042401981ed0e2204c438f407587de12fc17b8acd023e1d1c18f85eb0056251c18a839507260c0c044807900ee01ec1e6851b00ea019c0298705046d04c64c581db12561be4365813083db289c084804d00661ea40ed8b050e3d076e4fc898a82b323c470e877d109a162c3678439056d042650d803312fe209c16a81d281f3079448f40f58d9e0ada019c6730065037e193880c8067289c512804d0836288c01985bb144204dc14e80df012204a405985f881bf0164274815d0836156c4de82bd0b3900ce5138a251446151c3d48a1b0e0a00cc044810d144201641f782f700a6019c1e64033809a28945118a271442016407a8393072a066c50d870509d21ea435881ed07420e9417a8109062a07c4029836d01be1d9c07c803303b6056418141ed809a28945118a270a8e288407a8393072a106c07441b38d52368434586c503d903d65128a23144e06cc04480f483672884512804d1446289c2a382da8213289420d89b081eb288c1f783ce809b2894511804d1786286c51386090ec6247404189fd105e20b454c845680a719cc35888090211013602682351442288c5128748809b19cc5128a23144e151c3d481b307260cac0ae855b057a014c1958a27144606cc1c986730f520134048833b065d0136513832b0ab6057451284150ce6209c4bf84f5137a16a423b8315036622042aa804d01ea19cc4bf8b870f5202dc3af86cd0b1d03d623782dd1446289c1958a21144a1054339882712fe13d42d48555009a11dc2ad815d137a0c54237840308021e32029c3ef05ee03d4044810d01220f3419d810900a608fa07aca2514460bdc1f78a270726151c1db80b70ebe192419d858f0e1e1c4407a8a3d0786006c01e879714422a141a28a6b0d9a25ba1dbca2514460bdc1f78a270ab6105451084f1145a0edc06488bd06c2269a1e1ca25082a15541e185a914d613d219dc0b3016e1d7c3fe85f8865f04a4510432b944a288c510874914421ea450d87050d62288c0d988810ce6209c1958089021a0db404f432b9442286c51287a90e0a1ac45118a270366220420a86730a8e016451282f706560df401e810f0c520782195c4f1144a13841e189f306760cbc49f845c836728940d98a2314421d22139c1e502d106ce339882712fe28844b681b283db1b6c515889a83670164339882712fe13d45138a25082a1ea451183ef05ee0f5c2bb89ab0656160c0f687a9144e19cc512841512fe0cac41384f514460fbc1eb85770b0624fc1e7808b0d8e01642a387050ba21ac41298305101609cc4f98a0909c22c1430e80030c161d3c25a865d0366128a139c82709ea016451284150b06094c182893f0f0107b650d855b010628b415e86230b521d842708273062a040c23980330c522af4201840103da1322405c7050c1e1f043c24583944a0bdc2a3837d0676160a22ec059144a202c18280c108ba094a3c0c705144a0bdc20a8547101626e410d87809017289445f80950182202c2aa432b944a288c2a383ef05ee0f5c2bb832f0656160c38e480b821e0134119880989320acc30e4805834a226a21cc4390ff711040d247e99c3a1df236ecc3515f506960d286dc8efb069471b46c59b4e36f2354cda50d89002e00586a88dc339f437045b59cfa16d2375ce7f0dc11a8673f86a08d9f39fc2da41c191f2070447d45cb880a0acc2e545df8116177a1a0c34d144107660ec834081ef03dc0f74593895e164a2ecc8cd0bb1184e382877c83bb05f40ee45778d9e288a290c521143509d613a8a1c851304d414444bd8aee12f2262c5730989034e0698a1c83f3132c0fc42438486286a254c61314390dce18c83728143061405043298952288218cc31906511ad6513886b07822d6c4f984e08d5b184c3cd43878f5625ec31341ab9cfe286c2e98c7b070e1ab41da83810d6a1ae423081ab16f62a742ae8c6518dd08ce087804d04651b5e5cc832889c313c436b42cb97320b2a014c6eb005105a60b484e08fb7202c06d46bb85661aea215c4610d7d04de21581368cfb135433e479b98360c62013c181057a009a364c7a91609168e36485a28a97286c382854a826304c43cd471f8afe1c7a009c4ed0f06240405b8405002617cc05647d98c1202dc1a64723976221fc5d8887b04a216aa007c6e9001e2d2465340ad880a02b211dc05914360af411d86319436) (q (ReplayFast.packedGroup 6 0x104472885cf06fe13543e684e10aaa27cc5638d831a8e370c037867312fe2e1c0638405133e02542d1406f9a66019c286850b0a0e2d2420781aa80cf289426a84f680970acc15a861c806720bc416813d141500a6062860b10ca00a2015ca250a8e251a014c867018a240430789f9014e03dc401888f0945000e51280030826000c5128033085e288c5108acf0e91000e01980af005228845118a250e92019c001871f176221fc43d879f0b5900a6033891d0c12288c5128a210e92209c4fe80290f060fc4025875f01a500a60158a25144600cc057854700ce182448e8a210e92209c4fe8029176221fc43d82510a1e29ac037806702fa034a037c9ad05b2034a033c0030056288c5128a210e9200cc03784c11046209c03882bd00b21d2404887d9133e22a4513838300cd01c60388073015d01c6510802b00de0604512866b0006121c41184ed09820af402c803314462ef442081f102ae0a5c14c871d010e294c1c2838905de02bc2a383030af218ac425894a80df000c51082bd00b2288c51287490066209c0578547070601fc033807105ea00a406083930606042c07e80d116da07d4431806f13f22b3a037c881104e1e0c4d18667079a267c1b5808b012a13cc1b489f7168e12bc07b883d00dd01c65118033144a28843a4807113f22b3a038ca23005600cc5108a250e92209c0578071144628945108749104e1e0c01981830a1e2114535872502f605fc001854700fe0c0c5b6800105de0a0c4c1831500ea1c3c388807a80eb209c3c1850f108a016456786cb125a059c3e289b90bbe01d420f40718f0601c4420829b051e2b3c33f85f5125a24ac28786790e22211403d40678a8e0af404481290fb2019a038c071135902be5138713032501ee36587c480eb02542e540718cfe244a033c0b309021e0c18182ef1305000e0198a4500e200ac5108a23144a1d242608827104600cc0018a1b0e0a21f457081bf001a1fe4262807300ea268c193801900f602c42408067027e14bc21440718066288c0018a2514361c1443e8a210e92209c0df892910e200343de89c5138622a450d870511f207041ad81d90caa02543af8832800700ac5108a25144e01c42608823000601ce5128a230a8e008401482490605000e5138a25005628840388a230e92060426088270066286c4f880590c3e131433585470e0a0c5405f860f0c1602dc4fc8003003201ec0398a250e9206042608827003201ec1f480890806027c43d89b90b26086c0a2813307f6072c222808d14b60ebc09580ae80e7041c039808d07260e8407440bf805628940388a1b00ea28945108a1b14461d2441380190f060fc403d875f0bdd000e0198a1b13e21c1401581f10ea2000c01d89410b2621ec40187ff046614140f9406794460224260818100b201b41e982ef00ce0f8c1ee8087027e072c52d84030586267a03ac1810cd6130416c85ee80e727e405b8a1b13e2040c08382b3012a0f4438682850ca200da038ca231442289c039802b144628945108749104e01c401989ad14d619fc2874073803a288c5128749104e016450d8033062a07343db80950ebe1262038ca1b144628945108749104e00cc0be87b68053288c51282f5005100ce5118a25006601c420a8a27144222ac3a44071944628945108749006622ac5118a2514421d244138033123a1824513854700e2286c2ad807313fa14d2039c0d3006501c60158a23144e0074512854714421d244138033123a182438287c30be21d640f480710ebe27f43c1853507e20cb43bb817900962102038c03314421c145118a250e461d22025ca23011201cc06e403394462894019842f082a2a3420c8417144e120443e87130c1a22dc11789c51386286c4f989e102ba2884278874902521194413867f05fe1c5c3a889bb02fa1d2c2cf835b0e6900ce51087cd0056288c5128a210e92209c025871310fa00cc05880b70ebe22a44d1807109022db42fa829b15e100ce5118a2514421d24413805900961c4c43e803307e60fa44d186ab05ba183c30589171236095403a804b10fa28943898a23083a288402c84f10c360434094893d140e286c15682c3012a089c4f388550fd61acc23589c50ede08ac34140758fc222dc4f98a1b16361382038c4f11446289417783010f4219bc05f876900da2d32019ca2100961c4c43e8a23144a01c45118a250a8e00742e080470996134c00f8a2109e22894511804b10fa1c4c27089f30ed21f440bc8515060a049402c855b0aae286c01987f3094a1004156868280e301ec27089f30ed201c403a407b803e16e203ac05909e21c4c51284e10fa227cc01187e100ee19fc4998935014e27ba038ca250b82297c0d781b104da035c2aa8085088e2db2025c02b144628945138547144213c403a818109821314411807b00321c7401d81e104920e141c48a8f06061a0c06f848d039e1204043857900961fac038846c80f7288c5128a27144201d44d884c1030213c400e807b0ebe0ad410984b717a617ca03dca27144201d4411823b00f602dc2f7407b944a289c51185470f6101e6278820d0e0a2e9c50d823b14a205742ad817f0b0a11f203aca2100b200ac5118a2509e2289c00e854700ea1d7c0be828f056a084c5c58077003e04345e984990e5200d40f58303061501d651087cd0056306c5d48115144a) (ReplayFast.packedGroup 6 0x20b44178969147a164c5b781c68053133c5df8b33127e2aac199837b06f202a4551813f0895009e003800f00062884512801909820604020831f0f9a13b44d6802701aa090418a8029144a001c001800f143600642608181135a288418f84ed004e035418a80af083625742bc8041151e1f3409e8705105a20bc4b48a3d0b26086c0a281c712820a6c0f1836d009610045e98aa3061a021a014c029080a281c04a81cc8053130443388f9120227e448685af14ce02041428087043600da013ca21000e0c7c0018a25001e01642768a1b003213040c089ad0e0a219c48488270292031c59e8b2f14ee02b449f80cd05660ce4346401980ba2882007c0070006219c5128b5b00520af4013800f005228940038019098206044d684e90006219c5ad8a130b520e0c23a8a21104600ca007ca211046016411d800f06ae02443ec8bc68067121c21640299a8e28846e180031436284c2e98ba90822006460d8257076a0e0463d8a25000e13040c089ad088238a408a85cf10ce38540218459058a0dfc3e68d9918ca15fc01286b918de0b2c653855d190a2c4c56587711a7a1bd45c4849f0d7a201c3458a2b0db62b6472486a1056e1b3c2c882e91c3a23c46d08d8d1b1e360c58783ef008e02dc59e4019800e000c02e8a20800f000c51280070c1224742f680c5105a20bc51e89fb1532006425780290006001c48e8609018a20b44178a990bda27ec51e801916e21d74257814d10ce2d7455b890b120a2f0c3b187850cda14b43dd859b0b32075c3a2815f08fe232404a8943047900a626a804104de1d4c0a282888033000c003891d0c120314416882f1532219c2f68b5d13f620c455b890d1442045c5128b5b09e200640018007123a1824062882d105e2a6422b401989aa010413783470ea6050c21f802f0b521d7c28f8a1a801f1ad42ad84e0800f000c4338a25001e007c0108a2100b2001c09483d901220af424380b70166267c59e8bbf05f6199c416882f121a2a6444c84d500820d1c17681eb16da2bc414d85f4800f370c5108059001e2b7c5d48411022a394400185cf1c2a289450d8c7b0e0a0794003853100e634cc3a4804306fe360c00c80b70ebe1adc36486ad1a8e306c32383b50d722e3436b8c65092a34ec1c08461165615746c6844d15960ca45ba8b0f0cee28ac37f81588033000c5108059000e01cc0208a2509aa1d5450d813d14261c14007810d0042007c00c802900a620c4416882f147a27ec2c9821b028a1d4c14d82970532012c1b68bd3080610840f582ed0065014e5128003144201640038073001e043463287491b060dfc0f280530006219c5128a2100b2001c039800f18ca1d246c1804106fe0794201840105ba36640348071052e0a642504053940e040c6cc806105860ab403880e316be0372019c127069500a638287a90ce600cc1b684050051001e50d8007016e1d7c2f74007944a000c0078a211a8e286c5098d99027a1c146e18ba9082239442e78e1500860dfc35c80071836095c63283b518de136c2ae80651062209c41786e31a66283c6c18a9d08c2014a032cc7b001e288450d87050006284c09e800718ca2ea460d825718de321420883b509b615740218d4706fe1ae40208d991b86043456f81151ca2173c70a8b99156a0d9c6c18b1308c20ca435e88070d1628ac0378a0f0c1e1a245df87030fb5014e5bd86bd100e1a2c515806e800f1d54512800309e2219c5ad8059021a1ea4339805306da023403280610806100404f80e3106228f410d81eb06020bb4129837b169e0a5c0ef800680df38545128e2908822012007c00310ce28940078a7f14421ad43e6400f8006219c512800f00de0e0c510807909aa1f343aa807b10620a540f8814303ba02fc512882d105e2a6402084d5000604f401989fb08aa1d4a05fca2509aa2d6c31887d309f101ee5128003001e01bc51080790eaa010426a805907060af4433807b080a267c04983c703d600041768b33132a0c4a03dc003018a27e43a640798006003c4338149167a27e453b85e480eb171c14f84d680e7286c4f8813d0e0a219c4138149018e2cf41288405122e246c05b89f9014e143c21d865112f61dbc07f854a80df000c50d813d0e0a003c0f28a250882288402c8073143627c4001813d10ce209c0a480c7167a01bc1288405122e246c4fc80a7133e143c21d8651012a25ec3b7866080e71d2426a804106fe1f346c18d9918ca01c441889fb0066120c120814502fa11543a940719752104413283811b8638540218d470d72118400185cf0d7a1a2c6998a1b0ba631ec29881151ca22e640b48c6f0aba321454e8b7b100e28ac0d286eb056e1b3c2c58e490efa38744788da11b1a1254589836718360b543a6406f943604f40a4825114361c14159807100962d1c2c9894f0e5a21b2007c00310ce28945ad800f057a05742ad8a2109e204dc51686230192121c5b68584801f286c2e98ba9082201bc60d8257076a0e0463d8003144a219c5ad84411c5204547288e15008613546328c6f0aba28846a383370f9a3664270855500ce142c283850d158e003c5a48d83194e0b2c6e1846106522b2c19081b280e3183c34489ee80df000c512886716b62884278806f026e28b4311815d0ea2121c2a6406f943628943d48a2100b2000c4338b5b00f23664339804b1752))) (q (q (ReplayFast.packedGroup 6 0x28ac4038d4706510a8e32989950cd214745d4816f09721a4c4b842098d160822122c03d06fa2dda0afc4bf064a1b8c19182a2827f091455d8adf034e0342050c0a1027e057c0e886e70db10a7e510831f144e15fc09942938a7e1752140cc6503fd09c6334897f082a1f9c138896e84ef288c41a82eb139a0d4a139c2f104dd09c6279826f93da0322132c10f021a298a085c057185a2454085425d985a092408442578f6a1024129c60b04a3183c12a424b97521474616821f0217042c4428b20849304540ff424192121a3a0eec669132a07720b1c83502c61bb20b7c5e102de12ba11fc5cf16e908f6439870884770c04043407980f22ca20f4c343024d06ce36781e90365002e1e4800a81f303e41e441bf837e0f2211bc115142908ce360840c817f265405f41db900e038c2e781da83eb28ac0fa4231923621a2117cb15114908ae2c489590891089e24b85c683eb16040fa421b8f262752104c6db1456082210ac68b042728ac03d40f5965203d2104cad9031201840e3c6cf056d05fe36f817f01ea1a2c6c286db0b9e071a0fac1f5144904960928a26840f122410841f59c2a077a0f6ca2b03bd07a62208e4480f72b640d2807a83bf1fa43fd818903be0ada0c1c77b12ae18ca03dc18300c201ea0f2c97112de20bc25741e38a122aa20f0c63b0a11077e367844100c107762b88a9f04ed03d636f8b2702fa038c07a41db9b0a2c9a0ecc18103360b220e5ce45036505f66cc817c81eb1a2c51580f4838f201c0c48a2b038e0ada07acad9034a06c403080f4838f2b6403086ce80df052c0b2806e81f30c2407c8056837f147420885fe8377392c35041b39c9616420d8ce490d4101867248060835f387439041ab9a7a11320cdce510bb5062672886ea8307394437041819ca216520bfcb890d5105f624786a882f71184354417997121af20b8cb890d7d05a618c85b282c32cb42d9411f854a2882032c11f00c9040e3828102824f231c093403793f200da0aec71b0b2503460688ac8823b15fc08e405d80ba286a0acc42703fd055e103889e8013248c004401992fa00620a9c6131439047e08f8502829b265c16941398f3a026a09bca2505ee151c26a812300720c0a08ec425023904ce212813882631d6c5134129944e271c385801e824f244431f403391723664019412590f22cda08fc27300ad047618f8138823705c40f941198982104c44940ad944e09540564063975224c4031411796f6195a085c319190903a6478849b01d103fe511859901fd042656586590b1901960b083f50cb2306c0324107943617a43b986b2820727c432987c10ed904060a480f3019d03fe3a2863681fb100422540f78c6616c2074c6ff13e9038e34886c481bf286c0f7871b0c9a21b206aca2106020c7412940cd9c7a38fc24584930922046406640d1897e0c7c1798377069d033e25785e4802719a400940cd823628c205fc0f302dd02ce3318344815f0bb416740778cfe25dc4c78b8680c704740d640599c9202ba02bc30905250086513887d1451007e51389e7003d006e1e488e6800f28940018a1d00360abc0be8007144e28840108057126601641ec82bf00450166217892909e203bc0ae858500b201da02bc007144e00840018a1d051e05f41d580b5114d008e20380288043288400d8007144e000c50e8a230e92209c01083d9004624cc49a80808047288400d8003143a00841ec8a230e92209c0018a1d00360abc1478007144e21f405680a912a6220c4f980b702ba018a010ca210036000c50e817d000e289c010842f1252057427880ef0ea226ea010c003143a02d45108003143a006c157828f02fa001c51388a705020f2c1038209011a0abc0be815d09e2161443e855504ba14dc232841705fe015a00fc86b0c21006e00d80070119006e0038a1b1426288c5108007144e286c3858003143a279c5128749016624cc49a801b003e0084044882710fa21744e18023043a288c0f3821510de06ec1f381890bfa15244754023816a0ad402c8315013e24f200dc007144e02cc2178a211446286c3858a2513ce000c50e828f003621f43b487d1016a2a2a00dc4f10036008c02c817d056a01da059c007015a286a057c1a5101d02b651389e7015302a4513400993c2002203ccdad1b5e27fc1f088df124201e2054c87d045d024617b8a24811b289c43e892908bd020643788b080f716d415b4079887a1bba039c0b700d101c62a1823080df247443388ca80cb0dcc54040619ca2162a02ecc7d0b8609c43df405390f6033a028c6070e85012e1d280c0806736bc4034029857e0952013c4151449006648587b30c4d004e4bf88270a65003e4e389290bee2082003c4e30007000c003800f00262894003800314420174260800f123a219c18f84ed0302182420d84b70fba045c47f86870a4623e42b9857900a224342a087410e1e11ec13785ab12ca01041bd8379056614440e38a1b05a22a3c36a8aa3087e057c2a9824b0fc60f6a009ca2706ae1902007c0070006289400780af00320af4510818100ba016433584c10706208c0138059057a219c48488270025009e18f804100a20a5408680910fb2121c08087570b5e0bea00cca2100b2001c2768a250006003c50d80190982060409e80af0836219c020895d063e2a3c2b98579004e02dc59e80290e0a) (ReplayFast.packedGroup 6 0x2ea41ec81150a3a06fc0bd8c1b030a005459e8d33035227dc33d8831144a38545358295124205846cc8c6517821b0434586f3153a2dec4038a2b03be23c46d08b2710862e6415441a9944e289420a8a230026219c09b813314420f640bd8185167a00e4020828f05621d7c513855b041601c40d5817b09aa2d64511801310ce04dc0998a2107b2061459e82b10ebe289c2ad821704c204f40d441ab947a2efc3c182f107e2019c06d80d70a7e044c08884ab0baa09e41ae82c7009222bc57682ce82f7004c1cd8007132a04cc009867f035604cc51284d5026e055c009823502f60ac45118a210ebe289c2ad8217035209820d5c1e50d2625e4020828f0346288c11888670ebe229451e8a410f0607044a483f10db2113c408878b0e8a29520d4c3c7012a0a5450185210629068e307860b13f208ba0cbca4112921732099ca270afe179c5108132830b01041478007132a19fc307860b0f1e1e544fc810103ca22943d6874d0c9e2a5c4188a250db2051414a856903f607c2059c04109aa0a5417980b280a3182446c891d0bda1c3c02889e880e30fdc268857500e105ee3e087050f0a182c3078865114905be41c81b10396071a0a3c731024d04de50d85d318f6001c00981471446010c5128a211a8e04dc714837f144a110470a8b991b3231946c18a230b9e370c35c8bc10d161b6c0c482b70d9e018456c8a2b100e2dec61680f90f7e015c3f28b8f00a62a745898d3304922edc5d440a1830a028209bc867000e004c24284d50cfe01041478a1b0f82194c4ca8813148a07342f186d90686040c04a8137000a200425184051472267c0868269032d051e513811d144104de4ca867f0f821c143c2886505aa1a4c305827a819b289426a82f7060e0f1c33e837705f21f7c25682828177289c5128547007204dc10d406d811202ec03640bf964e02fa009c013144e010414780b5144a13542a3841504ca1ca2009c01318fa32a40038c2d019a306c13380150dba051c2b08c650fc9051e70a8dc31446173c6c18ca9019a306c1338013000e30b414f80150dba13fc1e488e71676005c6a3832908561a2c510837f028e247451280c71a66210c5938b751456077c4788d991b41051e65480cd1836099c0098007185a0a7c51180150dba13fc1e488e71676005c2e78e15143631f46c18dc3175204545108d4706fe0ca4215868b1b3206ac0a381a3144d051e5cc858c819b370c6cc8a230b9e28841bf8d831952004c0038c2d053e05bc07c805711ce2cec6a3891d143631f45128147051e05ec0638d33153a2dec4038a2b10ce014451385750af6385418484ff066e2f0434580b505620e3c0d481e1019a06940c482b70d9e018456c8e29144a286c26a804118fa26540db88310c72079c5408c650fc906de52b81b70189079e55d8ae7062a09120f0cadf0fa906de30184ae82f71814513416f828e001c1fa8013195230b45d4851d0d362e6410f40cd819a091424941479b32288c0098d83053e001c2e78e15144a32a46e18c2d1442351c1bf8147123a031c184805701f234cc27f88e710861ae459d8b27065202fa0a3c5cf1436289c6e18c2d17520f6405a84110a3a06fc27f88e70d722cec5e083290d16201c51581df11e2368459388431a66156c13840bf9b4223c405f40f39c52110412740bf9b423854512817b0d8a1a2c0f6401380820a3c51182a3002630fc6208925103220d437886f7029a219c48e834303ce27741aa88ff016e17c45118615066a001418b81b680a7370c35c83290411004e0098c1b04ce32a40038c2d123e00540298c650465014e6548007185a004c60d8267123e002c1e4829f144600540b08b3b04be0a8c48e85cf1c2a28946c18dc3002e36645e0868b00a638a422086db03120adc367806115b228ac40380fb018e34ca029c91d10ce17843e7899514b2014c0a380f3017e07bc0b781e1142108260bd880704110a8e0098c1b0ba632a45138007185a2ea428e8b7d14420a8c54082ad034631ec63287e4855b32a463282328547004c510837f1b32288c2e78007185a2ea40df851d022a385460d82670ba6360c14f8ca9144e370c15181a318f602641c08b3b002e2f043458b9903562b2c63283668547004c510837f1b32288c2e78007185a2ea428e800b18362df40df81151c2a360c14f8ca91b86058459d825f002e2f0434581ab173231940d641a3987e289420a80b509aa0a3c15883d903460e3a0d5ca230b9e38545128d831b8606ac5bd88071456077c47882a31b4109061208a2285472c9c6a38b28849f370c2158b750411004e51185cf14420dfc14f80071b0632a46e18c2d144a38540098e2908820a8c48e80c700ae34cc1278d99055a03e436942ad967610dc5e0868b0db6062415b86cf00c22b64515880716f6351c54e42a39c52288c2e78d831b322e641514271904e031c3408270854b097c03742a3985a2ea428e800b037e28942208e1507ea32a410f81611676097c0378c6504650776087824480df370c00b82a4802738545128a230b9e0a7c003811514420dfc1fa8d831952370c6168013054601bc69983c917522e64127891502c22cec21b8d991782351c3458a9d16f6201c51581df11e23684593884318ca08ca037c9950cd21f3c03781dd11da0ee430b8334854b2f0434586db03120adc367806115b2)) (q (ReplayFast.packedGroup 6 0x1b6c054cd99100e28ac56c806103020adc0cd8e45107223c46d08b2710862ca4699869f1032058a039c0b516d20bc41ec8072812f10542ad89ed07de288c4398a470c420b741ec82f103e209bc028863881030fbc51188730c4225bc16e83d909e609ca038c041051e02d45108009000a2894038841506b2036c03481110226019c289850d0a7e146413e85d50572032455188af03f101461ec82b1082a02d41b2836301260bc402883c680fb156c20a89ed0c0209ba039c51300cd00ce51080090239004605582ed002100a60a18477012e0712011c68b14560086714844100f5002651280051c2a32a40108a230252001c61680091752147400d8b3b022a00a4046844118fa173c6c18e29008a370c5cc821f0496158400b8d47065210ac345807b145636644034015985a2ea428e801b1676173c6e18a9d16f610ac345807b145600cc5ba8901164e2e6448589051086087c175869a801300845118005057e0024499802280130014010828f00823854003802901aa34cc0228ca9144604a4616805700362cec21b8009123a0afc510808d0882286c43e83b11b0638a405481250c5e0a9c2b389d901ce18841f281d5120a036c175801512f21a4c3fb87af0c5a09ac076830e802b006c59d837f0b9e306c00a869b00e500a651084d500820a3c0028021144604a450d887d0762271c04683570052104c18f887d057e2474040823d0c420f9430c89ed005d00a61ec80b5156200a4106883e80e7370c06a8d331a8e03ec421842b164e1a2c5ba82128053104c27389ed04de269c20282dd16ca0342010ca2507de001443e802914361c2c42c80210a9e10bc05a828f0082135413280da80530bdc51083ef000a0a3c02081570e921354039810f1952001c616800514421d2402b83c9011a01f463284db16760fbc147804100e613540ab844105ee0dfc022820d0e161c640618c7d0176306c0148ba9016a0ac45be83cb0ac21a1400b80c5104e38540468e2910fa370c05484710e2e27644f0884712f6351c4808771122e1de41758d9916562dfc057410f816a031426a815705ee189453982f906a20c1c1e340ef8e920fbc02084d505ee02ea06ac827123a065401440c5885e13e418382f9078e0d42014c82710fa14ec014824c8177209c147858710ee10bc27984f901de02d440a407d800a0fbc14780410e9201cc26a831f097a04640c5857d00f901ce1ec807312a502be36f817d03b60852040c933126a259404040a395762b7c0a78ae6805b072418f802d01b501f651282f70cfa0be40a181d103ee028c22188ae8027288c0b2814b09fa195c6c18b75164e09042a24005944e289420a80050a8e004c05a83ef00fa098c136835900cd01f60028a21017501462aa807c800b28940028013015e18240a08a231442289c02081350e1e2b8c14d875f00a204dc51684d5018a20c4413802f07e2009a062c609123a0312057ca230026001430480af105e20b418840af923a0312013c867156d00160288137144e009c00284f3144a00f6510803907b20ac405a855b082a2d64077826f145a0c541be804f140603545b94005944a009c0208a2310ce04cc09b82b1016a01440098a27000e2d6426a80af0e1e28841ec8a2d00720be40028831104e169c31c82ed062a2e540f5400587b20be433f896b02e605d401e87870f1e1b64368816d000a080c0ee400589aa105403381f10442153c00285970332046a057c02709aa2d64511886700a2004c09b8a2714420f64516803905f2043c4188827147a169c10b80ae821f0f6451682f9007201c415880b5007a10542ad80a7000207ac0498a0312a2044c0888067052609ba01ecb3d177e02cc17881f0804f289c0138a25007a209c51185cf1a8e004c0218a2106fe1ae46c180511b322f046998441026638a46e18e150d161b6c0c482b70d9e018456c8a2b100e2dec54e8b99000e0fd45d4851d185a06fc10f81610de63194360403d944e00f4009870f1446219c05a8051026e156c33f810f09e628841ec8a2d01de09bc18a89a7080a0b743eb855e821f289c00987a91446219c02881370ab6082c0878007002600f40998a5702ea113c33f896f12f2288c4338a2700e21c3c00c8137056202d4028855b0f1e1b4402d86af02f60fc41f582dd120211bc510835b12a2044411685d504dd043e3d18a21014a061201eca27004e28945118867026604dc15880b500a2289c2ad8013021e13cc51083d9145a03bc137827105f20c5401e89a7140602540498261147a0b740cb8790821f004c511813700a2289c03887a910ce0ac405a855b0416043c0098a23026e0144513807110ce04cc15880b50ab619fc3ca80a716ae25bc52b8a6b033e0d040bd83f107d60b745108a2d05e209bc23184ef09be14fc5a5828d0fe60e32087c7a3144202941ec82f9030a20bc4168a3d153209843da80950472280c087811302220c5413785d505fe0bcc2924197878e0d84393418587b20be459e8bbf05e207c4059417b816a0a3c02083591022019c2a78a54826704dc5138a9a80a3001c009867f14462654099875f10ce08c40bd860900a22adc48e85ed032e2afc3d287ab07e203140f288a5095e18d44188a6b0c9e2a5c020808b09721cec2ec812682f7004c51180070266351c0218a2106fe1ae443385cf132a04dc6c18dc3185a) (ReplayFast.packedGroup 6 0x288401e808d1046289420d876105da0c04448403f8f520e6c01f40519b4223c43f487fb0dfa0b840d781bb03660ada018c18f006100fe57b8b190ec100ce36782b6803f2df403288430065004e159834c800f360c6998001143a010c653800301a62ea428e8c2d0e26271c00f801b167610dc2e788671732087c08a8c7d0216158407d842b0c1a00a460d844109aa010471486391a8e370c003868b164a01ec0098a2a807b34cc0008a1d0086329c001803d01a604545d48b99185a06fc01f8c1b02d22cec21b8027005e28845128d830b9e3854220837f1c52351c54e8b7b02e201144218b2716ea370c16b8a2b0db62b640308181056e066c722883911e236646d04045800228740018c2d043e04545d48ca718ca019201fca21144a000450e803d004e000c0698441005e360c2e78c2d1732087c5d481bf0a3a0dfc71480431a66329c353869d1c2a2cec07d84371a8e10ac4218b271b862dd43458a2b0db62b640308181056e066c722883911e236646d0403d9442139c18f800101a6208c01f8a27084a156c512829105ca27b41128761062a15e425981cf0dca14fc0438481012603ac50181f1007a01f201fc04100022874069867f004e219c5108713138e1a943b28a2505220b944f68315007e0a444f6831505ca208c273831f004a04e43b08093016214f40758a0303e201f4160803c807f18341d8801f15ba24cc053847b16de1c0c15985a101ae036c035815b090100f615581dd0402069a01ccca7037e1a9c59d80fb0d3a2e6448a4033964e195a017ca210e922892016c0b701b900a650e82531335009e5108a230e922892010cb2900230dfc593400982161582002ca23027a2424413867f141e19d430785b68003001400080090cfe24a44ca8a210ebe004415d828714461eb401083ef00820a3c0c5809d0059008644587a6802300140048001002214c451140118002288400280090022222c3a48a2480230fbc510875f0022286c5128009000a127451083ef0122000429c83d912521c4c25f80d1082618941414011851e0104263818b013a00b2004ca25004200140008029001222d409e803f126a1e1c51e870280130004010802907e2009c002887307ee00245ad8a210072271c3af871314360ac435283d913da0114105803d09de137c541805100220b3c049833d061e280c22982470fe604b418d4029801213540008005004221cc5ad89c714421d7c020828f102200a40008a210ebe0a3c020802110221354002887316b6271c38986a513da00cc439827f0c8220c4017403387b200ca014ca1b146a0d6403480670a1a00a4019c2f906b20364064855503e22a0c179831b15d60eec46a400989aa0004002802110e62d6c1478041144200cc4e3875f0e2614e43d4803f143603bc1ec86a5001227b41f882f9008a09c404b88310c72169c18b88e2801300140008539004221cc5ad89c714421d7c020828f0e260f6435289ed06b20be44398b5b019207c427982f300122baa022c87307e20be41d88a2f12662cfc05380b305f6198c1b8403f916a04f412887a2806721cc3af871303160474273831f0eca0ec45178a37144a102c49989f307e22424053806901b600fc13784ab0ada286a010ca25144628843af828f0072003e1f7804106be1354183872914c22a2c3cc893704ca0ea44d5400990e61c4c59e878f04ad001e6e185cf1a8e001c215868b004228ac6cc8806800f2df4133891f07920584166832917320552000c005000e28940008831104e20bc41686e3001e288a000ca25008a2d640048005000e00cc4398a711436082c4e3828f132a24a44108a9b0e3225ac4eb8685000210cc15883ca808b00240028007006621cc5388a1b132a24a454d8a56806700140048007144a288c26a82f70a8e048c01983ef00820a3c4ca8a2100da02d40664033932a24a424e8a5707de02e40af4007944200e4147800500e20fbc5118873138e0fc452380b5001202045358a25082a001c4188827105e20b4102895b00220a542fb88b5106e286c052808b16d1001e51284410012105470a8a2106fe0014022807107e2351c35c83ef1446173c4398d83022a00cc7148ca91b86001c616862105ba2ea403981bf143631ec1c085d30e16279c59d81071732092c54087710d4610ac34586db0142001403883ef1446002451088730c42289420a82dd00e6286c38583f11202246c48b8081138e1a5434b801912f21dbc2b740a1983602a2040ca2100720a3c03883ef1446291c05a8009000a001c0408831105e289426a8011014228840408831144a13544138295000a00240088415040a20b44178039051e01c41f78a2310e6271c1f88a47016a156c5b489ed0115028650d88b5141e258c4b0821703d613345ac82b30141022e16785290a260c5418b8217011e293c321806711a61372040ca2106fe0014022807107e2351c35c83ef1446173c4398d83022a00cc71480091952370c0038c2d0c42159c16e8ba9085e26bc4da81bf144a38545cc8441015e00140198567144a135403883f107de288c43989011236245c00489b5135e10bc14789c7016a2884334801912de13cc4c7808b0ab60202045ca1b0ede1acc45d83f9094e022c1c6828511d2043427c80670a1a0322057cc1b02d22cec0398a1b18f6041c2e9810b15021dc4351842b0d16)))) (q (q (ReplayFast.packedGroup 6 0xa143f786930f96169c21e833107ee0b74632805b1656351c2378acb108604442a98012802b2874417882d16ae2222009c001143a001c51087a9004e00c401f8e150b9e1564254837f002612fc20d831f07de0bdc32f83ad073e2b1c015845b06f2207412185730af204ac26140139b062c9c11f80331b86173c00380010ab22c3c6cc8050800f000450e800301a62ea428e8013004e289c4438a25088238543898e2914420dfc0218d33185a329c098801f1436006c0038a21000228740098027144e221c51284bf063e0a5438987650cfe01043a48a23145e284c1e083b106ae24cc4f980a713da1c0c33c8b6f062a299c06b80d1056602040ad806a800f2cec21b87491446360c1e0800713c220c46a38014803f287451387130e5604bc0564013944a11047148dc31c2a004c50d85d30002329c50e800318f6034c08a8b9904962a046168ba9037e0e0459d8d3314421d246c180fb008610dc51185cf08561a2c36d812f0e0a1cac507837f00d9004e0098049000228740018a21144a1d245118b991b06110470a8c2d01a62ea40df81151b8638a41bf80431a66329c2e7805f144228943a48a230b9e004c0248001143a000c61680d31732087c6c184411c2a2ea40df851d022a370c714837f008634cc65386a700721a7459d8435086e05c434586db0312007c15b405f983605a459d8437008a10d407d81710d161b6c0c482b7003f1b3c0308ad9145636644034013804e14a40008a1d0092000c5108a250e92288c5cc8d83088228b470a8c2d01a62ea40df81151b8638a41bf80431a66329c2e7801f004e14a428b84d91442156c03e8001143a1c4c512841509aa19fc3d486490026118c0ee89a703fa06e407e401f983605a459d84371a8e2a745bd801f02e208fc019868b15b21b6c03081d91c8a20e44788d991b41007e5108a250e92360c08a8ba91a66000450e8003185a329c632801e8093000450e8003004e2884512874914462e646c18441145a385461680d3175206fc08a8dc31c520dfc0218d33194e0a4418a8d990b9e0214273831f144a105426a855b0a5202ac28b809b09b201f40b5818700be012404080dd01c20a5c1f5844a810b021451087491446173c0008a1d000630b40698b99043e360c2208ba9037e147408a8dc31c520dfc0218d33194e1a9c01c869d1676201c21a8437145605e42c08ad90db601c44788da1164e351c4214085983605a40228b3b086a03ec21b8179100e1a2c51586db15b201c44788da1164e351c42140699836000450e8003194e01a2040c087090201241b7407d858216f203dc823063e0e541c984c501961d842bc803c80e70a6c02080270ac61ca41d4826480e338a4220816e802700041c88981002501a6632825c807b208c2638041063e0e541f78393133a0c0c1a4879d074a0e641bc837b0e2a04ec090403385c636646d04027800228740018027143604bc382872b0f8219fc33c861d01a600f44ca88130fea27e4034807100022874001802714361c1433f803d132a01a451187c10cf227e43d688130ca618745108041063e00ca038c8a503c61d340a0828b0e721cec47b88f3044e1392034ca210e92289201ec001143a000c0138a1b053a1c14395812f01a601a401e8071144a110470a8c2d1a66329c3cd83c907022cec2e98c7b173204541258a81086a2ea46c181171c52010c21b85cf141e093c1038acb18ca07fa038ca210e92289201ec001143a000c0138a1b14420a74382867f0e5604bc0698069007a28942208e15185a34cc653879b07920e0459d85d318f62e6408a824b150210d46c181171b8638a4021843706fe173c507842b0d161b6c036cd99100e28ac56c81b1056e1b3c0e5883911e236845938d47108501a65108a230e922892033c7ab1436194c3e0870510ce08c443680330e621cbc3ba88a1024d00f60008a1d004e286c14e8a210f821c1430e84550ac60224042882a8067192c433886d06861cbc0a3402f88562dd43458a2b0db62b640c480610065009e033803d005e009c510800986fe000450e800301a62ea428e81151b06010c6998c2d194e366429885cf1a8e1ae45e080690bde31f400d8b3b153a2dec4038a251c2a0b5c0048001143a19fc33c87b9056608c443380d3132a1ea41cd8019160a1c440f28a3d114a25e434986990d2a1d345df86fb02ce016c36185bf133e02541c5891706b6075c3a281830b92200449c81f30efe03da004cc1b16fa370c51581df11e23684593884317320022034c001143a010c1bf86b9000630b40698ba9037e04546998ca70346306c5cc81691676370c54e804516f6210c05f4067807a02342ad803d011a01a42598001143a288441180271732370c51284bf063e0a542e7853100ce00f404680690af2000450e800301a628844118c2d004e2e6410f8dc3144a0dfc2e78531175206fc28e8411022a00bc6c180431a66329c14e805d0d3a00e401f8c7d1c2a2cec21a81cf086e05c429f868b18ca05646a38843164e2dd4515806d15962c3c6cc805080cf306c63280671c2a36640008ca7143a000c6168d33005e360c0698ba9022a351c00f837f008606fc0b48b3b086e011407d843502e2201c515858100a22c3c17286e5035a12040f5808f124101b625f831f052a079c5738201027d01a60008a1d004e00f4298837500cf) (q (ReplayFast.packedGroup 6 0xca40158001143a000c5cc8007001a00a460d8a2501a6222c0228ca7022a30b45d481bf02d22cec6c28d470652006c2938a211b8609d400b84411c52385433f87130e96144c03b80b70c16183c12a8c650bba11c4009899712f6038c0788a2b0856160456c81a500c2060415b8019033500ae2f785f50cf21eac3e480f1004e10ac010868b01c61b6c5158ad900c2060415b819b1c8a20e44788d991b4100a650e88270052171200dc001143a000c003800d144a105451185471b0a034c5d4851d022a209c33f8077185a329c6e18b99043e09d40158a751102366400d8a23144a151c0008a1d000e003420a802b14ea0e4c44080d3104e19fc05b860b0c1e033c2ad82fd0ec22884516807d00aa05dc00e8035062a1ca423782970802027c3f5804a803717bc33c841f0f0631f400d87b90f92243c5108d4702162cec0788779066e2f045408329100e288c6cc8d850cfe0bf40fa8b0318ca23c43d481591b42306c0848020805b00046538a1d000630b40698ba9037e147426d8b3b000e19fc305860f1c2a033c7148b9904ea087c6e18d8514460a7439b869d1a8e0cdc63e82b30ee21f64072805300f205fa015c001143a000c00680d3000e28945cc82751b8636145d4851d022a19fc03b8c2d194e1c4c445887d0e9638545108d471c5211040158a2500022874001800d000e222c2208a23144238a46a38e150cfe1c4c3a580d3173209d46e184150a8e36146168ba9037e04544138077194e02dc305860f137e095460d85dd08e205a44cb897b008a2cec0788017065210ac34586db18ca004c0718a2b15b2018400c81d8805717bc2fa8679033a107c63e801b0f561f2460d877902162cec0788a81066e0ca4215868b0db6009c01080e314562b6403081d91c8a20e44788d991b41009e63e8115000228740018ca718ca097200cce45107223c46cc8da0802736140108b991446018c3d8400d8002287433f80131446219c0038909001a000450e80190462209c1c381490cf2029c4fc870f0e2e0a2430e874b0b322c72012c81904ed0066512841b1c2a004c5118867000e242408a8001143a000c616855b1442139c1488d991b86351c41380d3167a2eac02b8b99016e101448b821f04ea269c1378ae7043a006450e83870e26271c205874b0e2e054200ccc65185a0f240698ba9088238a451188670b9e24246c18ca709b6019459d801706522f04403868b14561b6c56c807111e23684010801902c6005200cc0bd103200566168ca7035a2b2c60d865b03fd004e510882300fe289400a802500250036512800d1446219c00389090032000450e87c90f722ae4260882702920e1c0638783122e1e244fc80a70e2e193c54b86fb146603fc0eb8745028a1cf439982850455007e6a38328801b28844118a2500fe00640008a1d0f921ee455c8007002a209c50e8713001a156443e89290f56070438b83fe802b00541c983030f3a1b9200cc4250ab6000450e87c70566001c51084e7144a007c0008a1d144a288455c80271046006400a830309661b9200fca2310ce2d9459e8405016e1f6400f4027944a01fc51080251046004e00983930a5e009a009c55b0a022664009402788a20c0a00fc9a704dd006603f8823084a156c111820f13321d84181823b03220b9c0de8a7508ce0f141de831504320ecc016881d09761c1c0f840158106175c009c9b30ec1002616f8070800f000450e8027000e004c0008a1d0006001c4ca800914361f0433f86530db21fd43ba870501a60a74395812f0c3a1eac00a8a21063e000450e80030cfe001c4ca8009143604bc382872b095e1eb402087c108d2054c30e842500e6019c511401583ca070c03a828a8027289c38988870ac900260038a210012004c60d8001143a000c0698027110201040038a210cfe0c7c26380151446360c5128b99008a00640138a210002287400180d3002a288c2e78d330086329c0098c1b022a30b45d481bf000e14c45128b9902d22cec21b8d83008a03ec2158dc30f8231f40348489042208fc5158581161e38546cc8050803319e44fc80191b32370c2e78001194e287400180d3022a30b45d481bf173205a459d8d3301f6201c5158043086e10ac0038e150d16288418f80410c7a14c401b80a70fde2c9463281ad161e12241088050801300245108749144900260048a228033288c4ca8a1d0cfe1c3c327864505120e8c30e86d90e721cec0b681e8802b208c1ca8393098a10c43b0803d09d601ea009c007144228943a48a230012000450e867f000e0e6c00a801f0ab6000450e800301a62ea428e8c2d004e22045108007144a1d245118b99043e1a746e18e150b9e34cc0218ca7037e1a9c59d84371b06045401c842b0d160c7c020863d09aa0a7463e83f5132a00641d389f911f6351c1f888430146004c5658c65165500660008a1d00061ee40698ba90a3a30b401388811442001c512874914462e6410f869d1b8638542e78d330086329c0df86a7167610dc6c18115007210ac3458019053a31f41fa82310a5615ac6a3884300262b2c6328b2a803f000450e800301a62ea428e8c2d004e22045108007144a1d245118b99043e1a746e18e150b9e34cc0218ca7037e1a9c59d84371b06045401c842b0d160c7c020863d0cfe0e6c00a84d5053a31f41fa8679016e27e401b80a703a6) (ReplayFast.packedGroup 5 0x194c4f883d510da041c50e87c10e0a19fc4098a110c3a1cac081872d095e05743f68966800b000450e800b14361f0438280070012000450e867f0009002603b867f025e053422a861d0e56054c004867f144a286c38287c1082a11a454585470f6100265118867001900167148dc31442002c0008a1d0006121450d829d1836099c2e98c7b000e30b46538b9900ae03e404c83811676034c5d4811502162a0400b8005000228740058a1b1442208c3e0870508d21154512800e800b288c6c180050b9e28941408d4708822b2c1948d99004210ac4038da11c2a1a2c51588f10db60022009cb9918ca047a006c7ab14361f04511859910521fc406f872f0e62231a005c001143a003400580070006034c5cc8275194e30b45d481bf043e147400c890910ce031c48d8387122e00940b08b3b066e28945108b3d0c16183c0808d470026360c70a85cf022a006c0008a1d000e219c59e800301a62e6413a8ca7185a2ea40df821f0a3a2424063891b070e245c012816116760cdc305860f020201dc3bc8d471b06173c08a869d065203cc0108c650029006e60d833f065203cc0108c650359004e005886700022874003800d12120e1c03b8b3d018e182c3078917002500660008a1d000e0034005886700322b3c4fc8b3c8033288451285470002287400384150016219c0698a2d167a031c05b8405134e007400d80470fb22bd41f983e9077e0b043f580c08027287433f871304aa1d2c1fe895e8017000450e800d000e209c33f800b159e143c4fc8783108d002e0008a1d000630b4003800d01a62ea46c28019173209d45128a211b8606fc08a88270cfe01dc6538e29088238540058c1b02d2011459d8017004e000450e8003001a034c5cc8275194e04546168ba9037e002c60d81691676361400c8a251442288c6e18045002e38542208a2d1c5210542a380b718ca351c3b883290026093c4ff825b01ca018c07a40278bde19e43c187b90f92243c01380f11a8e0ca4010802e8017361400c800d000e000450e8b99144a000c61680d31752147410f8e15088238a400581bf0822209c33f8077194e0a744bf805d0d3a0f7c59d8997005200046538a1d000630b400680d3175210440df829d00ba2cec28e8b99043e1a743d48a21144a28b46c2801904ea288c70a84411c5219fc632802b000228743c48d99005900ae30e820d010636640378dad04b60e5c1ce8874805319e43c187b9121e03c46cc82a48037151c51689ce803336140008a1d000630b400680d3175206fc08a80070cfe01dc653871311161d2c5128e15173238a413a84410052306c0b480451676005c6e18a211a8e))) (q (q (ReplayFast.packedGroup 4 0x19fc6538c2d005a319450a8d851b86002c2d2860f0c1600542c3805717522e6460d8d47005e136c08a8b7d06e62cec00780050159003e63e8561007e0ca43b88b291c2a28946c28011001d005600c8015014e002a009c0071431003e0be80e30045002e00580031431002e00580071431002e007882700ee00240e088fb121e009c33f8a19007200cc3e4800a801f003c5118025000e2862007c041001e064c50a8e29001230b46e18d47104e006c0128057083e1e0c0e08ba91b0a2e641e4891b121e08dc10f8a19000200d409880370eca00f46538c1b144a38544d882eb18fa239c1668337067e16342208771003e2ca40108d9902fa038c6d0868b14562b6402c883911e203a411480bd002501060038a18801f003c50c403f8006097450a403d800209d450a403980021d2a01bc0010bdd00d6000899b144d00460088a20804300845104033800219e2018c005154d003e0078a14805f041419b400180022852016cc651432000c61682a0800f001c50a402b93ce289a014c88b144d009e3388a26804b29e4513401d9156289a00dc953144d00664998a26802f21cc5134015926a289a002c0051429003e0028700801b287c513400b809a289a004c87d144d000e50a800100062872002c001143a000c0058a1b0f821c140038485000a) (ReplayFast.packedGroup 2 0x13ec148831500762a2c02789a7052e0a6420184010ed61fac0da81a10bf50016002800a802b001400a400d800a003200bc0050055004e002818c8023001400e4009800a0022007c701000b001450c40038006001450c40038006005400b8a2f1431000e00180051431000e0098a190002287400180290e02)) (q (ReplayFast.packedGroup 1 0x1450c800f0012183c3058003002e0032001ca230006286400784130982182c307801309f602dc00380111442286c148800b03e20962005ca150982) (ReplayFast.packedGroup 0 0x18a1d00022862001ca251432000c00a80308007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008804000000080001000000000000080044020000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008804000000080001000000000000080044020000010200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008804000000080001000000000000080044020000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 77, 86, 90, 103, 156, 175, 206, 215, 219, 228, 235, 250] 0x400081008804000000080001000000000000080044020000010200080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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

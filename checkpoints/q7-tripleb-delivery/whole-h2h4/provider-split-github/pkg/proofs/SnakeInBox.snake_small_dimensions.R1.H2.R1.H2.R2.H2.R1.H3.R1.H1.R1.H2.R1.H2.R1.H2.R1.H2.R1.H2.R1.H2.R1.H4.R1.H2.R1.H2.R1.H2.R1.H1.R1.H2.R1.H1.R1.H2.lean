import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10b139) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c6384f)) (.fork (leaf 0x10a16f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de39c678af)) (.fork (leaf 0x15229c52889) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10d1bf)) (.fork (leaf 0xe21a433829) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021e434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x153876)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d439855) (leaf 0x123896))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a804))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1c22844f821) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c6985b)) (.fork (leaf 0x20220438841) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ca19431845) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61ec39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b4558a3) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc4782f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2b452825) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x10915f) (leaf 0x6604c)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e86c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1c61cc33863) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc31833) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22c454889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x128820))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15587a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c175) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x13224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee62a2)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219422825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea39471865)) (.fork (leaf 0x1a626c49883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1111c5)) (.fork (leaf 0xe21b435865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3d85f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1e62d459893) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10a177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31843) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622a452889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2f45688d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19231c62889)) (.fork (leaf 0x1da1c43684d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1662ac51883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f636c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1736df2a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a625449883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x79072)) (.fork (leaf 0x1ee2e45b837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16ced229c)) (leaf 0x1722dc54839)) (.fork (leaf 0xd219431845) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234467891)) (.fork (leaf 0xf61dc39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4d897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x185703604)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d234464889)) (.fork (leaf 0x10716d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x152874)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1b432825) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043f879) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c32849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021e43b839) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2bc53827) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846c8d1)) (.fork (leaf 0x15e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12620c09803)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe619431823) (leaf 0x19222424809))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437851) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722a453889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2023045f8bd)) (.fork (leaf 0xf21a433849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17def42a6)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x111195) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43284d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16629c51883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f636c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1508f0)) (leaf 0x1722d454839)) (.fork (leaf 0xda1a432845) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x13625449883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10e1d1)) (.fork (leaf 0xe618c29833) (leaf 0x121892))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1762b45588b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x105147) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3585b) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ce31c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15626c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x72064)) (.fork (leaf 0x1722dc53837) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16bed029c)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0x120810))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x17e2844f81f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622b454831) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x184f022aa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e72a2)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xea1b432825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2644a893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x102151) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844f899) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2bb)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de344678c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023846e8d1)) (.fork (leaf 0x11318d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb29a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc758723e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1d22a452889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1816fb2a8)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1aa34c62895)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x124818))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xea1a432825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239471865)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0x12689c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2bc5388f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x610a212422843084)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1d432863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1568fc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3584f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11e23445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x5a034)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432845) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d439855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c48821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43a859) (leaf 0x12781e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6584f)) (.fork (leaf 0x10116f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431843) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c437869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622a453889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1101bf)) (.fork (leaf 0x1d21c434867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1538f6)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x10613d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10e195) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x20220430841) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722d4598a5) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xea1b434865) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12e25449883) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec39853) (leaf 0x121812))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17e27c4781f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e2d459833) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15787e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xde19c23827) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c53867)) (.fork (leaf 0x10d197) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d452825) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6789f)) (.fork (leaf 0x13623c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x6a054)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e8ec)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac31843) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22e454889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x112a23)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1558fa)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xde1a433847) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x10f1dd)) (.fork (leaf 0x15224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x176ee65ca)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122894))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e324638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1822844f899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12a824))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762dc598a3) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2b9)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10c177) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846e8d9)) (.fork (leaf 0x11218d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca592)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1d439833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722a452889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21a433849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x10d19b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e2644b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d432855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x108153) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c62cc51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee02a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1a432845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d2394718a5)) (.fork (leaf 0x13625c49883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762bc558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762d459833) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x105177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c6785f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc59897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1b432863) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15e2b45588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x15687c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c23827) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc39837) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc5382f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc35867) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x4f01e)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1528f4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea19422825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a25449815) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1e638c59873)) (.fork (leaf 0x1622b45288d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844f891) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043f871) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x202384688a1)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc53837) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c929a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4788b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c436869) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x114a27)) (.fork (leaf 0x1d22a453889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x114195) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432855) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21b42682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c629c51883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2d459895) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x172ede2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16625449883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63b47586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762d459893) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x73066)) (.fork (leaf 0x1722dc4b837) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61cc35863) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439833) (leaf 0x120890))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822c456891) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xee1a433847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21dc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b234464889)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x87)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1776e75cc)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ca1d436865) (leaf 0xba15426845))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2644a893) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227c4c821) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b859) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846e8a1)) (.fork (leaf 0x13e2444788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11620c05803)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb594)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619c31823) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d639471863)) (.fork (leaf 0x14224447889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722c454889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21a432829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c457891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1a433863) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea35469855)) (.fork (leaf 0x102175) (leaf 0x124898))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0x11b806))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1518f2)) (leaf 0x10e1b9)) (.fork (leaf 0x1ca1d434865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x16626c49883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc5588b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f63cc758db)) (.fork (leaf 0x16a2cc51833) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2b5)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x108177) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2dc59837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1822e45a899)) (.fork (leaf 0xca18c22825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61b435863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10615f) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17aeee2a4)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1ca1d432825) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439865) (leaf 0x123816))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2c45688d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1822844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043c861) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21a433849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43a839) (leaf 0x12789e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1101a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a21e7c7910f2e0dba1e3c6f30eed0f0610986d30e461b321cdc8c3130508b61168c2f044d0e5e4c58c9513110e4e42a885717e90e462ce81c302fe088a1c6c8e915e624121c3c40707031574296437d93aa27745fa436f93260dba1bcc9cf139a2fd21bbc3bb07420dd61a1834504050dc60e6896f06df265c105435197c20d3c1a882c7858e080a03fc07f0f9d0da62ae809303bd0d863c08c7b0ef50d7e5f4852d008e077a1aec0f501ee081a1adcb6d0a690d664558a7714790d56494892d04090d4e0f48c2103c907365f1896b039a25ba1a8cbe117b20d3c1e2820305020bba1a7cbd9078a0d3603e80c486971bcc2ae8be686930d0419f8202866b0c7c1928206866741ac83d429b85363b1218ec29b1d850c5e14d8ec0862b0a6c75f430f85363af2124c2491bb90c361248dda860f09246ec42ff8492375a175c2491ba909ae1358dce85d309ac6e642e184d6372a16fc26b1b910b6e1358dc684e309c46d842d984e236ba169c2711b590b461388daa857709c46d4428b8516355a15cc28b1aa90ade1458d52856b0a2c6a8426f84de34e213ac2751a510ace13a8d2684ef09dc68d426984ee346212ecd0b04ba09a467e42b184ba33e2150cbd5054104c65e8813081372f5404d408797a2021a148c291115a2f92157c8c514cd0ab61d983a085571e04633877e85531bb43bf42a78f0a1b643a942a58d721aec5fa406580ca080a14fc20f0c7224d4319429d81d62f6a14dceb900023aea149cdb30dc236d2014cbdb01d200a4076427980fa01da139c75505da01045ec4187830e1d52019cbe105de00cc17b42719b4a084c6d3426b9b8637140a6c6fb029a2f9a132cdb3183a36d212dcddf0e3e3782124cdd10432374a005cd5b001609fc1458d8d049235246ab8d670016363c6b68d76849335fc6be8d3f182e3502005c29305360a2c6ac827f1a9609e469e82751a5e09cc12d826504d609c4124800b20f241dc65f400b80163332124c24919b509c61388ce484d709ac679426584ca340a12dc25b1a2509ce1398d208537356c6b542939ada35ea12ec25d19ce0834674425d84ba33aa145cd4d042e353a13fc26f04f234ea137c27f051609bc134825d1a1a343c6838cfb19fa33dc675811319d10a2e13b8d1c84ff09d4695427984f209dc1398d1e84f309d469642779a2a000c68b42759a46083c692427384b609bc688425b84ca096c680426584d60994678426b84e209ac671427184e209cc83b9075197909ce0058cca84e3092466c426f84b609a467f425b84ca096c677426584d60994670426b84d609bc83a9073197509be0058cc884d7092466b426984b60974676425b84ca096c66f426584ca09a48399071197109a60058cc684cb092466a425d84b6337412e826520de41b465a42658016330a12ec24919a1096e12d825d20e241bc65b425d8016331212dccd304932f54667400b97a23302004c00918c2002a11ec00918be002a110c00918ba002a10fc00918b6002a10dc00918a2002a003c009186a002a002c005180a001a10cc0051806001a10bc0051802001a001c00517fe001a000c00117fa000a109c00117f6000a107c00117f2000a106c00117ee000a105cbd717a62fc2103cbd517a22fba102cbd317ae2fb2101cbd117aa2faa0fdcbcd001507de5e4800a83d72efc00541dd9626002a0edcb0f00150766584800a83af27d400541d591b6001a0e9c8d9000d074646b8006839f235400341cd91a6001a0e5c8d1000d07264678006838f233400341af9196001a0d4c8c9000d068e44c800283432224005419f8e22001a0cec70f000d066e386800683331c2c00341978e12001a0cac707000d064e381800683231b24001418f8d8e000a0c4c6c30005061633a8006830719cc00341618cde001a0afc66d000d0576335800682b719a400341598cce001a0abc665000d0556317800282a718b400141518c4a000a0a7c6230005050630f8006827b187400341378c36001a099c619000d04b630b80068257185400341218c26001a08fc611000d047630680068237179400141198bc2000a08bc5df0005044e2ee80028213001c2ed8004820f001c2ec80048207001c2eb80048203001c2ea800481e7001c2e9800481cf001c2e8800481cb000c2e7800081bb000c2e6800081b3000c2e5800081a7000c2e4800081a3000c2e38000819f000c2e28000817700242e1800a817300242df800a816f16d400440b58b660022059c5ad001102c62bf8008815f15ec00440ad8a0a0022055c503001102a615c8004814f0adc00240a585620012050c2af0009027e1558004813309dc000409784e60002046c26f000101ee135800880eb09a4004407382be0012038c159000901be0ab800480db0554002406b82a60012033c1510009019608f800080c7046c00040618232000202fc0b500090176059800480b702c40024059815e001202bc0ab0009014e0548004808f01cc000404580ca001201dc063000900ce0308004805f017c002402d80ba0012015c05b000900a602c8004804f015c0024025805e0002011c02b000100860028023000d007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x237232eca6717cd16be5378be6847b08f42d740c981922f62327c2170cf1192e4b88be28c9325b45f14647800209ea322c96f17c511162228be48c87084c091436d86da2f8a1b9c37317c50fbe10d83ee8c83086438a4509841e01da066c0cd17b103160628bd8818f031c5ec40cb81962f62177c2ef17c100c6106803085db0bb45f0444d889a2f92221c44317c911262248be4888f111c5f2444b88962f92234c46917cd11c62388be688df11bc5f3446d88da2f9a10fc21f0a1101a600180688c7f084c366426d800e09b217bc2f717c10bd617a8be085e30bc45f0463b947e2f9231bca4117c918d65218be48c6708f45e3463180122f3a317c7cf17b918b651c8be481d303a45ed452f8a5e2fa2315c20f0c6518a63578bda8c4f1a945ed46258d5a2f6a242c6a717b511fe3548bda85a700242db42b788fe12145f9404180822f8213bc2d3056e366c6ce8d931b2235b45ec80fd1afa360c6b88d5b04ed0ade15b8d6d1ae2356c13b462384a208ba310cf7b0a0a3df230fce110f1a384a1ffc3ff0405165e00485970b6d03b60768bda85531e14154461d86c215d43c4820a8c37269c4d68bf48c33011410345d18ba234222a2c545207d185e2a2903c856f0adc6c445c78b8e34d22e0c5c11a8518565748ad08c270b241668afb159118465ee863d0c1f2f7440787d28c1b0eec5f045fb9cc6204c73245f597ba203436c87d68be73dec4cc8f7c814b2f8417780a505e117c600282068bdf3a7c12a8e9c8bd739c47398e631cca395c6188e4e85e70bcc5f045e9829611ba2f3cbe105ee302417945e583ce077c23780570a39178e56e85ac8bc3167c11745df874a31041cf45dd932a26445fa45db925e0e061c08be88bb318fc5ec80cd181203222ebc4f102d212ba2eac7230e5208122e9c235044911ae0e281c304050a8637b877684ff2bd41e342718e6e1ce4102426f97ca0fec25c844484d711ac5f34265841a17aa124c7330e5a0812050cbe708de119c05088c70541002e13285d3049209ac13a8dc104e2002c6ad826f1ac635b46ba400b9ada09fc6bb8d8b0016368a2e9c25b1bd509966fe8dfb0ba609946f645d384ea36f4174830d05b3096c6f4427585b2174c15b8d8b04ea09fc6bc45d39b420adc6c38d7d1afe367c6c98c191b210ade13a8d6d1ae909de12e8d5e84eb09741378d6484bb0adc2e985d504ea09dc2e8825c8bab171c69b45d38b8235122e8cd050c16341a2e7ceab000e3ab22e6cee5000a3b9a2e5cbe11de60b3477a43d98b962f6c7d783d91f61172e7d789ef1f6117262e48be520222b9c80945c9a0221344809454597d240ec2a290388573416c11e905c8517418c004906484ff09bc6b4828b0b8209fc6a4426f857217242e3826e8b9317046a345c79a622f74699808317b1171676b88c71db1170e36f87ce8b8334fc04a8d408b7f082c2dec217040d16ee376877c83532f940e481a9147116e62a285368b63000416285b08b6b241448785ff0b26082c48a8bf48b27244c2c945b395d62b6456745b1850609ea2d6cad119322b2a2d2c7d517b912467fa84911fed164e48c820a8b1f2b74567458d8ace16022c5c14d012a1fe40ef432f865e2f822c2cafb078e161446085828b0b14844824583878e08122c0c8e311d20e82241cff509063fda2bfc77b0aea0504105457d97ca28fc6478a408af72f6c0ae81850d4d15e64b48be28aef1f345ee45758eee064c3bd457386620cac10345719cc639944158bdc8adf2b2c6418ad28a8b15142af8be48a6714cc5f4456b97b61a0c43686a48ad3282c50682048acf0eec5f0455f96d62f722abc3d30745151e5f082f700662f942268445014e01c4103452b8b460e8a04fc09f040d14a625984bd17e5149e462898c8a4b06dc0bf85a304a2088a291c14903bd148647088e70409147e5f283f5088e147623c847b040d12fe20a8413040512d625a84bf17e505665ed86a902b21a9228dc33505e11466112822f1866212228bca3b17c907564c681d5130514567fa8a7b1fed144e4d589af041514463c78bf489a313445f0450f84ae0594116450d88e2307c235450b902e20545fa45078efe318c3be4505934a267c105450394fa2a045fa44ff9432285c10244d99c2e38b226bc9e3139513564c68c6b130d03be0778bda89a725cc5f1444f87e6113a264c98d18da262a24bc49717e503c65ed825701e1131e811821f204912de0ab815f0d6112b66158224894f2f6c12880f083ab05740ea44a3849e0fb224fcff51fee2a14543820a892b2f6c12f80f0892703c45ed446593be0e5a231c3f317c903ae5ed8c1501d511861d18c4b073d117e38e8ace812b025432e8bda88bb3d3c7b1445b9f76086c7de4453a08a114a22cc36f130d115e626853488ab0fec29744098812413a229c40920991146436887d07d9113e2a18536888329b45f344398d56318c35644318db6082a214c8b91315109e3d286cc884b1c6442e84218f0e1dfa20cc7870f162fd220bcff508fa3fda205c90f18ce2432204d0490442412a200c8bf04090fe64ed898a87db06ec11143eb8e3a2b521f4c77718fe1de21f3c8bf120907560ea820a83e3398c0f88e6486e30dc45f143e58a622fa2041c0830c7e2f8a1efcbe5088a11340388479040d0b1e16782c687b7260c0e3898887ab052c23341e9827e) (ReplayFast.packedGroup 6 0xe82096c74d025a1d4a3d6cad915be2fd23d5cc730e9d1ea67f68ffc8f472314579890e8f431c1c2e084090d520b64229830c8f332be4318479788ea2fca287c2350a1d1e3e407820a8f07053423347718ee22f9a3c0c25117b51de61d28c4507411dd67208e568ee71dcc648860115f6242a3b9c60115f624223b8c47509c611ba3b6cbdb13d21db23b7c36f041622e44c6476d97b6196c30486268337145c0cd86348ed7088c611822888ff18a4635847e8ed3195c315476789ba12ba123c233048e08b23b2c233048a08a22a5cbe304160dbc31e864a8523082c0e981cb0c590a3e5b6854b17c5058631781610b49017e148828f17c5016e02f805b01951d665f084c1007e0bba3a4c2050e7a09923a0caf70c611cfe0dd855e821f213c38c8848821b043c0868bf28e7b1cbc39582048e4b2bbc3c5877a8aff241448481af0afd0fde392872104090fd61fb83f5040510465f4841114362f9a39dc73115f62b2239cc2f118720bd2394c6dd0415073e31b81cf0a2d1c8e5018a0504091c6e427872710910ffe50183fe8e2f29dc53c820a8e2b1c9c56e8ad48cf30b2435243ff915219e21fec3fd07fd092e125826117e51c4e14086468e2300d40b38030889f113c5f4470f838206fc101470d97c200e43554285850a191a385c1450c851c26207840d04051aae5f0828d099e0bba353c5430a71157e127823502ca08ba286c50d17cd152e2af854b17c9178e39385e28d4b00dc0be80308d3b19ec315469b917e199a148c29117c103365ec80cd1826031a34ccf571ee11a5e7ab8f6a8bdf3cc47a345d19e0e3c6a2e7cf071e41172e2e785ca8b9b39a473e45c99cd23a0a2e2c2eb1ca516fe71e8e528b5738f472c42db85b638b22b6cdf11c110c3e6f88e0285c30ad42f78f32856b0ad42e68f1c856b15b415a82e1061e3b3a2b6c5c51e110ad62a782b50d4a3a522a7c4270d3a39fa213c3e30d3639aa1f1c2eb0d323952175c2eb0d2e38fa175c2db0ba238ba16dc25b05d6386212dc25b05b6381213cc20f00260d2413c425b8576096c6f943dd93d60f7203bc20f00fa06e403b43e18662245c490832b0b7d099e3958a0504261bcc36b84268403099c100433387c60f82051c3e30145022e2b6808a856316ac2a741ff8b5607fa09ac5ab026902262d5808884bb09746c182b10b92366215dc25d05760ccc6c245458d4e1512263c4c70d551c1e35386aa8e0b3fcc80147039fe2400a380cff320011bfe7f890008dfb3f447f146fb9fa23f8237ccf9f06391bbe7bc8f8e8dcf3ddc7c746e59ef23e32371cf771f191b567a78f648d9b3c9c79e46cb9e523cf2364cf271e7d1b1e7948f3e8d8b0c54789429b9d120a6a361ce8b05351aee7308e748d73398473b400b80163892357c00b1c450976357825d1ac11abe6ae8d728517414c145430da0a20a2a174d05320ad0b66828905684eb09d470642b384ea382a005c2750016383a13bc2b31be909d635782d9061a0ba413b82751b7d1abe1598df88d5b0acc6fb428ba0aa0a2a204d0470811151681b85448d5740d42a24617a066185a354d0310c2d131e80784c68d4f403426345c7a016171a2e0d0090b8d116e80385c0863b3eb418e43179f560c5a1eccfa908b60f647da445b88b63f022f7cf190b9b171478243159daa0c52183ced3060d0bfe76882fe8b973b3417045c5861e172c2e68ecb0b8a3b6a2e6c5cd1dd1172e2e58ef685373a6c14d42df9d320b7a168ce9705a1173e74982b4861f1a9418785cf1d2217bc75045cf8b9e3aba352ce7b0d3b399c34dce510d3338ec34bce2b0ba33854175ce0105b7096c6f742bb9b2e0ac212dc5c904b60bac16d8db71b2a0aea12dc25b1bc517266c083339aba35ba134ccf704d10ae667a826885170ccc14582b920c10a2e145906886670ccc2e482b920bd17261459066898f131c81085c92031131e263902a8b8f171c80f85c9202d171e26390288b83170480e85c9202917062639026863b0c741ec8fb8863b116c7e24317862e0f647db431788b63f0a18ac315062e171477143178b9a3bc218ac5cb1dfd0c1e18383150b8a3b8218ac5cd1ddd0c1e2e58efc85ff0bfc18385c51dbd0c1e2e68eec85ff172c77d42e185c20bfc2e28edc85ff173477542e18b963be214dc29b05c217bc75442e18b9e3ada16fc31d05be17bc75342df8b9e3ad2168c31705a217bc75242d18b9e3aca15ac315056a17bc75142b58b9e3ac2159c2b3060e09dc6dd82e08567096c6f342b185620bfc16f82d11b710ac612d8de484d30ad42e085c7056609a415885d08d1f1b8c5ee468d80822f62345cfa5077a3e8a288c995132214441b746898aba15842938be68247084c0ba8145024519e600088df1182228a2ddc7850b7519de107809300ed19d60db82510b4605fc117427b80020a0c1fa827a8ce7276c4f583a6828f084c0b98147024516de56c8ae9159d0e1e1c38be8853f1a143d3829e801313b400483d10b2a16da338c225184a08a229acbdd0fae31a43ea409b808e025404d45318c7a085c41389ad0cf103be5f48535189e14c2075c0eb01dd19be29a8be88a5b14b45f445378a6e2fa2233c46717cd19b63e98bdc8cd71f445ee46698fae2f72003c00711290dae1b58be28ccf00044514665947a2f92331ca6917cd19865388be6844308845cc465f800a))) (q (ReplayFast.packedGroup 6 0x1e2441649ad833e082a1c2cf7b070a3df23e0cf730f820c5a4d5c417093e2f9a197cf2b065e3cb24d3c5691152199a4d2cf2d1e560cb45f0499f9e563124796498193c62426304890892ff1a1c34284fe92fb2f6c4f1862692f71cdc50c8ac8871b23141c6428f851e2f724bacbe708f6050c3ff49738e5a2bd450c8ad092e32f6c12880ec855f2bcc157496f82d605bc101496d95ea0924564496b8dbe2b7428b4969990e15da166c2cd17c10aee5ec8d6d0575259e3c286eb0efd25965ee880d0cd5258e49d893f0409258619f895f85020af4431495d8302003416780370a25255e01b82ee92ab03e407d82b706b9205605f80c1014a0d7221cc43917b5144e0188202892f2054289820a891312245f944919fea3fdc2488496929f398c4778e64929b2f841798c3705e1146e5f084b90a3524ae23e849917ce081c542892a92973e247fe8f9b1fda0c5c4a4c5951fb9251e44c871717ce25160a487fe88df2f9c275846e9287122c53d8be6928302544c1468f97ca1a3c316493d93b6260a3c6c78d06c1017e02f8be086db2f8c1b98c1306d924ce4998be48097012c07549398db2082a041c08317b124de44c8003040d24ce3328c750c69146e5f082c10a3524ae001820a924b2f845f2828d0a8d248e4618666923f079c60a81e29207276c29349018e321d4a029c29d00a603a247fcf171e6e3c0c2e847698cfa1da240fc0c500b2031a3b3c865103d12c6258876691a303e407d8bf2915b02a4103481b8dbe2b743a647dd90da043a22acbe90a86115215dc25d0576224c6be47a197c20bb462182f48e0b086410546f98df222b440d46f997ca22b47f7870511a21e82356c8ad0fb91a2e45687a08a8b22b42a245cb8d161be222dc8ad08b50f6634583d885270a4c35644278f7e172a17fc7bf05fd09a61498269084e3a0a183c7bf060d1b163df86c485670a4c1594277852609da13ac29304e90ad614987bf04d20ad22e2c29304d217121f1c29304d20f8a170c26905261efc1708f468a9f0a4c134854e915f09a414984271cf90b6e149826905b5096e149826904b50aee149826905750976149826904b90bae149826905d63962383c8ad0e0d131e45684c68b8f22b42e345c1915a170237ec8af0df91bee45786fa862f1a2c18b431d8d163e8418e48fd915e3f322cac8af1f9d098e2b184e707ae098c2ca82d291f7052432148f782e605dc10148f58296079a479c17f0302080a478c5eb1c6e3902477c829104a082a474cbe704161c5c45d844091bb3cac1f08f2c91b72f8401b873891b31824580890491af2f84192803d05e9020e0418bdc91ab0b14165820291a7194c4c3482797ba18f441385768ba705ac2e9422b849e08aa468cffd1ffe14547f38fea919f22ac10548cd9fea22647fb48cb84a208a2464c2690526096c30f84d8916b0bc42fbc32106462fca2f6c5f70bda099240cc8ad1fde206438284c70b82229e20486a908a6229a459ca7b091a2f9a452c84f17b91abe454851680170a4c35788b31bfe22c4452800a91670acc00548b1835637b2457cfc708223f22149c29317b922b657d901a84d309a45ec47bf8f7e2f82345c68b17c1229e82c828a914b09dc13a462b8cfa1954315488f82de223a451c171114313a4257489f89d2119a44ec23b057218ba44dc1af03a2262a44cca97152a082a27cc4f909d62b3244bc17902f62b2a44ac20504921a06340860304c9224e6c980fd1b2105461db83aa822f054408b8204912319f434082048f332ea43cc46f5840a13fc37a83c0911f013c01a488d972214da445cafb12090d8e1b183670191222610285d50da604b201ac0350061047e08f81370909221e369874c910b045c0898626910707440e5864891032bec30482490afd21fe27584ae90fb13445f2487995f6182448241998c5e066433648638532191a429c039006114e629d85388d671ad43598bf48f9b055c3e642ab8f0a1bac15548518aba14e2426c09300ed023e28e8079811e01e241cc157105e19aa3dec24f0f7920be0ad8183090920b63c2820a8f6f260c3db898d02ba082a40fc7870ef5207632d898290373fbc38287a110333ff47ff84171fca3faa40bc8a50ccd055e0af81570909205673188191cc91526265854890272f74407863d0cd5201e5ee8855101614d22a4c549047919ae5ee866b18e619b212ecd6d04b90ae636f8bdc84d30ae40208268900b3c2c78f47959c221e5470948039fea2a5c7fb41ab9c2206ac709480186de13541cb88bd0ca2082a3ffcbe704d630f423747fd8db21e543a947f98c1227a42bf87f3932e19444c447e39fb23faa3d5c7ab0ea11f8671c8e408a27398c40d8e6483733dec2898f7c836f06dc0dc82028fbf2424648890a8fbb2f9c7f384170dfe3fb47fe87a08f2f11dc3cb47db931a05744c147d79cc6209473247d5847208cc5f946cf8d9e18fa3e9c6f715ea0a8408f877e8f8f202c3e347d18c122f6a3e6c57b0c89042e04180c4820b364c6c881050216081a3e5c63f04091f263e48bda84b3096427a82d28f93095c07447c790222fd23e1cf731f1101e603c85088f833e247cd47bf9d8e017c76447bd82f2088a3ddc0510e210476095811d09091ee61dd83a105960b1423547b7917226340e8890e8f6b1ec41b789888f6709441f647b198da194c3b747af876e) (q (ReplayFast.packedGroup 6 0x2e34512444197ce1bb453c844087730ee44f9478f901a1e3a01cc0391535190e4f48878827704ec32142e197c20eec3ac42b596320cf46ad82b50bde2c8417048a7963e131c45349439286085c44c4b3395ba1c9c5654b318c1205642bf4b2f8e6e1f723bdc60915f61dea2e4c5c905a12cb65f08207066a09f417a4b2b95ba18fa594c8690f361c6a593c3350e712c960ac8a9696472f8426782ec9643267c78b4b1f963e2f9c8208b8d20852c7e820856520850cf67a0833d1e8224bc7a1433d97c60cf47a145eb9cba17aa58ec14d0aca298c3ff4b1b82521c2a58cce27037a38a2478ce4f1cb623c258bcbe90a860ce42974b1587760e8255bcbe9156e14b2307cfeb1f0a183a1d3c3bb074d2c4e4a48fec9623237c4728204961f0de42694b0d97ca29dc31a4b0b97ca0a341374b098e3a18fa583c5d116071734213451b97c2081c01e851a95df2f94146854308992ba673181f51cc91b061288171046a167411746bf9b26364436086bf17e927961e983a28f3327943cc43a787a60e9a570cd5b17b635fc449825a8f5f167c3d74985930e328c4c24667840a258c3334ac58a421f7a561c347073d0aee6ad82ba94ff390c72b8a7e958323f479144558a860fec22a8c2d0a6d2afe4218e78956f315429947378f4a1e9c102463f95a2326c567440b87c2102a0a3c709028d16be39b863e8883110464a85ae84ff2f6c2fe827f06c2081432b811e956b05d40be837487630f2c1d883a285e700bc02282f2956700b401382f287730ebc1dc4aaf9e5615cc7964aa185a239b474046fd9e561224796460f93723f62185c60b061624120ccc60f033101761b5805d06e50b4637e82d0884f1bf421342df8dfa0b7a361c6fd0d850a6e37e829a856b1bf415a42e18dfa0b8254fc73110da1dea1fec3fd097212ba2c0cbe106720ecc2c04a9d849e088a54dc04d00612a662b082ae952f278c2bf4a918a8208f23dec59d0f792a360a5847293eb28344fa47e19ce217ac2fd87e0945f28342f14943928622cc10344d189a228bc208844493e318044f84a8b91de2f72544cb8b0cb22892543c8b9132613223ebc7d717b92a16304886d0ae92a0679589211e5929fe7378e370b7d26b67e98fd8926f22cc49b495b825a26b43a9476d8eda21cc5ed495992b625643164a7d91ca181c48244c389862f8232ecbe70cba32a43314a7b8c0224844834a759fea3fdc54385488dc31b845ee476f8fe61dba539c6010f121dea49bc943126d019e12881e500ce077a538c06b08e129be31e837094db01c422642a18c060a82535c717117a198244fc89f17cd29a63c2875094cf005c008837494ab05ec25149c38122270a527c6d9101a1e143204a4d97ce13dc1ea4a4389a22b745f24a4196d2275237ece8f10b23a3213ac6fd04ea28fc703427584ea387a51fce111c2630a46ff45499fea15247fb4a3d86721eba51dc62d1952145a0c8c6b70d7a082a0aac15503220812323c8bf0c0a08121a6cbd9069a080a14ac2950c8d28e6427881a87ab2f9c2ae83d4946f2bbc48e8906946b19ec33f8204944b260c64e89849447004c0078be70e1215740a4826a94432b4c6408ac8943f11ac2018642943b3f945318fe6943708d411344ad84aa09443e8877a844f12b41134a158c8a0ef61de8be087530afc1d449fb970e18c20ccc1990415275e57a83e8916b1e1436d87528d770dbc10588bd13190ee61dc8bf287530ecc1d442a190e60a8235cc6bb0d72398c7328e5b1c9e30c2443c8ed15951efe0dd88ca806b00d41068031040a010444346fb97c214a445a45e593ae2f922cac5e517cd0c7618e859485ff0c7437d42d185a20bfa159c2b31c3d1bf613a8e208b2b165437e43d98b2a3f7a18ac3d91f023e62183c3070f7e0c5478a49a7860e3c4247ec3071e1d0f661ec88fc862f3e7418b41878d1a061a42cc85917b91996079866490c715a44fd4015802a218a4b6c0d3019e23b44b64769924e18e43b440dd81ba269a157c2af17cd27462ae8be8847708d411d82b90ea5258611a823b05721d323dccc2f0f711cfe2cf873e8d3b1e9c31c869c8d4b0b3c35245e997ce15742f4435986b22f9213cc00d04f11536147854c8deb039437a4931809a2742495c40d12c11c1649f87688913245c2b989210e09120e7fa8ff7090612222a4c49b12550f0e1e185488e431e9436987210c7d1ce639c8be087ff24c41ff408581062f4404240878106021a2b6c2930ad9284e5ed809101d9284647688eb0409283e4f589db0749149e26584c517e50d4e0f2835317ce2e342934a099f360c5a503c6090eed2816208852e8ccb19945f24a01925a195c1cb49fd80a200c24fdc20504921bc43ce89f490c71c2443149f98d1a032a4fbc6070afd1b7627f8be70aba2fa2332c7170dba19924fac6d70c7d269e06989291186269a4f9c5f705ed220643c88bf110127c63c4877c93df09441a949e1973e18ce5b386328fa722f43e9820a93af111c22686e109a21d32428c1bb10a1100e2018405040525a65ee89690c5d27565ee88590dbe25a444e496b92d62f924e9c3d307551bd606c80d10f3a1bd22b7c5690add172e2e586fa93a3059c01a49a58a2a2f9a197c9a5065e2fca1c2c3850be62f8a4e1cbdb01da303c24949bd93fe2bcc38a49bb9f0a26e647e8f9707b126c65468ff6905b) (ReplayFast.packedGroup 6 0x307662b852e98370afc4e947118e220dda34dca0b0d35197e48b865e877f08d40b283be983309741874c178322031a60acf2317f73ce449a4bcb86720ecc1d04b4b86860d145a54bc786ea0e025c8cbc71eb508ae0b2822a96832e441d04b3f807e0eec062410d9b2604346c84b3d86ea0eaa58dcbb516862a042e8894f16052a6618b831c8d5b26e43564a1f9eea3e224aecb8913d90da60e083688e832e243a04937932e262a1b4c25f06d124ae4b7822c8da33fd449b8ff6869f24ac1a78202802f005c0098a1e828f070c00981468d8b28643d286d08d870044007895c860f1b0c183429b85360c1a204c6c30d890ba620482e885b3102416c46d5967a1b5249acb3d1ebd0ace1598b4084eb09d45a042df9d0e0b7a2f2ce1d167d113622685e4912b2f2c5f447999422225234dc9290d351b060dd86c088ab11545f446f18aba2a62332c1030cc900560088014895b093c256424190b20902315c9350c55161e2028b1a847f161c11f46dd8f3a1bc20c3c87b0f310556370818682631b8409840d981b2034436e411b82360552213cbfb084d110e2218be497bf06ec5ef4a8397b62344076404b97b603dc02548238bba208c54182209177364c6c888bb0209304e19c83b70ef130464ec8bf4972f2f5401cc2cb0071059e0df81c111a9058e0b38163040522be4578426874f0afc1dd83a7189e279201cc16700711a4e5cb8ff48d231a4c43886910bba0e5a607cbb711c62b225eac34517a93036433879b10912fc60ef805703cd22de5c288b697ab0dd42018b1a968f2d1c1684ab39cda172253fcbd514fd0bce55982f301d50b461b7871717e2082a156c339055909a613482d0981706ec12885e08f533dcc3d44c098e2e1982603c4030a5d30164ed87a296ef23145bb4b5d9cc639942b88b5c8cc727fc5f28543069228120cfc19f0cc5300e2018b349803207c04344d989b216aa5ffc9db14f92df60818b7c97fb09440dd876a97f738dc45743a986720ea25fcc6030eed2fbe2908bee97ef27fc5f240dd91d603725f8c8bd1156197a5f7c8c50c852fb66b682b496873cdc5a1468b92921a2a5f5c3f317d12f7e4b7862297af1a145084bc79e162f1a5eac5cd1cd906de10181b711f5214e46a885297a7278c43c40ff9b2603fc6c84bb39b2636445d98104899b23b44758862889b2f942268c1b088d08fe266853f047d0efe12b822e847f0efc11f823c8b9b17ec72745bd93fe18fa24dc5cd084d12667fa8ff7093e126c24c85bc917700140c841c997ce22ec0e48660969725bc11241f59cc639940fa8b4a9637058c58d47298e5215f25e8c25f01d117c65f481bb0b3e2ada0fcce631cca253c0fc81f50be12f3e5db8bcd91c62ef21ecc3d91fd908c6118822e9797100c58b45cd8c2e1732221c44918aa110a5e4c4030b61267e7958f2d15022d1a47fcb43133e23fa5e3cf1f176907260e981c8911f0b5c4474bc58432081a5e1ce8505bd2f065f0803f16f52efe70d8b3e977b2b346558ac88c5718e43154bbb859a2dea5dacf3516852ece10c81908f3f39b45d9462b8f3e18aa5d9cf1f1d020b447854bb1959e32145694b97972e3fda377c6ef0f533e242e58a090f5117be79c86e3167a172c7af86ff1ee617ba5d7c4d91c852c1e4368a068c2f13642df445b94862b32229c45b0c2e114a19ecb0706792e9e2e886fd0679160e7868f1e849309242c14ba59ede2e8e79a8b431eb517be4a585ee973b3a041684b9b89b2390c72b4b9997322f821dccbe1057e0ee25ccc2f718160bd22a7c54f084d1ea637f89490f5217ba5cbc4990936081a5cac86705551a967fa89431fed013602686a4972728d4102860504c92e4649883748da31b4437485ae963706fc58d4b8f8db214d25c3c6f30e412d865b38b6117e92e0e102869d8cae1a725c0c5d10679045e3a6811712d12dfe3ce879f04092df6073836f0ca211925bdcbe107760bba5bcc8ab14892cee4f58b3a88c30e8c2308a1496ef148459c4b7197d20ce422a45c397ba2da42e14b6f9cc607e47324b6d8de60f0245bc86f0c61205e45b8816916b1c7456e88b48edf27a43b74b6b812a28925b2c2a9041617f430e4b639176245c4834b5f917a13525aec82117e92d6e3c286d90ea9234e4cb88d296b32dcc5fa4b578c9a0e5a4abc3bb12ad2d565aa8bdc8e2b27fc38a4b5596d21b7c4b449f58dc6172a396c3cd075e0e8a378c72d0de227d25a9c60706a92d4649387b4969f0914117469b91521a6a5a5c1f9040d27b64f68630961b2f944558b0c839307245a54b4d93be272a29cc5550a712d2e4858c65121d2d263038776968f245c105453797d214ec2a98536968b203c40687c7122a082a58fc65b17162892354c6a908a526b65f4853b0aaa19ba37cc53b0a7e2fca356cb1f07b21be435689ac96332c7c37c4819963e2062464cb191ab62322345cb1f0d5917be58f868a867b0cf42f742699ab62c6413446d5867a1b5222ec33d08b917166ad8b190b890f8e6ad8b1907c5153e6ad8b190a9d22be6ad8b19115d0b6e6ad8b1905b5096e6ad825a84bb356c12e44d996321362175cb191ab60baa005cb19001638d47254409963e1022229cb1f08a52d0e19e8f4a96832c647194b3f963238c259ec33d1e992cee30580ea967327a43028904966f23143304b3597d214dc616852e93e7)))) (q (q (ReplayFast.packedGroup 6 0x9f414a4ca597b200f407b80c69947276c26449419282124a650cf871371229604188a50c5d327e4ef839a9907182c482426f97ca04a4137454780ba151a42ec85d10de1772587c5dd161d2b2e6578aca98fb1cd4622caf50c7d24ae3b581c5125531062088a2119062bd4509846317cd27f647b89fc8fc339044788e5d0fc124ae11a892a97a3053437b81de9657276c47188c512091c7e38f8b2a969b27ac4ef83a4965314845c94abb967e016462d4a7f85760a4c7038bbf1c860bac53f8bdc94db3ff4453c5c1114d28ae1db89d294272b7456549f39fca294c7f3466d8c7a19b22e4c3e30b9125f64f48651131d250e5ed809317a1229e26388a70d52284c16c48a397ba18e45aa462993be25f2035c07300d607822cbc8c513e5164646289e91209111626088a2873f231c233400985aa00245f4430d8a3a0a5c23842fd8f5a14845798ad485a316442ad8c408367249c5a6417585f6179a089ca6d0889015e1e8855b0b2d002600484f107f6166c0bc84af09722f82004cbe90e4e2f9402b8add080e2f9c20a8c59082200245ed8be517ba2da436f8517115205d439b820d02260d945f2417597ca2f745b484110dbe101c5f38be1082631640048bdb109e058400a8bd9009a3112089c375073d015e5f28add0b362f74004811305a21e6c5f08bdb04be06f402a8be50dbe213c2eb875313fe13c45f385e907aa23d42ae814b18ce01cc14b829906be015c0ba820703660692168cbe517ba2da436f884f09e205845f082d10b3a175a168c12d185a082c455862d195231f2089cbe515ba2f945ee8b690dbe2f840e7857d00122f6c4278abb0b36175c645812d12b6058431e825f037a1e943d3857715162f6447a83a717ce2bd463740518d062ca200ac12d086100265f48bd914562f8402882e117ba1a740048be507762da436f884f0e4e2b74186874d025a22a434687a1064e00545ee8b7d02c2194431e83a70e6e15dc33f8113030621b431440158db60b42004c05117c20eec46b82e119322fa42cd8be517ba2da436f884f09e22f9c203872715ba1d3409687530d1a2dec3d084bd064215740a583d5001217a417e89430c5a22a40dd80150cde2ad405785f7049606c40d24a2b97d2166c1a38927162a2f82513cff7144e28aa36dcbe515ba27fc36d4c9d88ba1b8a64cc4b319270c8c2f34c9187760dd44e94c8f970a27b22e1c6390b85323642786df0ea51b6e5f286db14f215f2614c63d185130ae5018c2a99172f945ee8b550dbe2da431e857d039e256a515cff70d4a28ac0964abb97d22edc5ec8abb17b60e9c5f04abb95762f625afc36f16be082a55dcabb082a284c5f082d50cf20dda55dcbd905aa284c5f084f1157612e40bc84ae95772f744278be1074e0b5450985d70e4e2f9456e86df15761d345ee8be516d215f428b81cf1152256c32881610c7a20d441f87370aee044c0c1862899130a5c1034c2f8faa08ba616cbdd0db21d4c0ce8534806b1b64618401585aa00546178c2d040605d401a443197ca1c5c31b8b0d0861321e2fb852905ed32164ad863698df284438a44858c4a31bc242446f97ce052c2374c8182f2168c2574c7f918e262a5d2c9b9174a3e12028c05117d109865788bf48013158c13080088273049c09c801680a30b540284b8395b22b520f6c1ed0bed0c365f28add16d21b7c51d405197ba017c028841107f62f945b4896a80a3166c028408d8a6a1d4c096830c80a302342788be1187205e4257403580a200d2540c355170502365ee884f00be13c45f28add16d21b7c316851719521c9c5f085d7150204b41b7808d124e31f40de83570c9231fc2f4408d80be2f942788add17ba1b7c5b4862d0a2e1c9c4278be10bae2a04096836f17b232040468b14990332045ec867908d532066548be716d2017c1ab85e90bb605f444c4c7f8c7a226263ec12d17ba2da40b088990bd105f631e864882eb05f40ba448f891e087a63dc25f18cd31d607d83ee86cb2edc1b249b193623fd2639c3d1074531c608e811f0ea131b62cd841506ed31ae2f68204937b195c4c1436591c626f21abc36506ae14ba633c55d0296077a47ac55d11e9175e26085d6938715b430f8bbe8dd32f6c07a89c28d9f1ba4367439f87a60e7a540cbe50206042436d895b0c5905d60ba82028cf3014433c40d981b21bc2509c5a117d11b265ed80f51425125e78b86cd0d923cac7968a811e46245c47e849718cb39b416f4c6188062f9262fc4111591305647e8c1498bb21144238ac898b700fc1dd80c695c32f646b68ae098ab3ce436a46ad9ede1ab2268c06109a12d164898b4498a70b845ec4c5187760e82626c0e70371312e208852c980322fc321497d8cb6262243ac9dd171221d431847d198020312174c7d112f90a2e174828a98931774623c9891922261a622c46b077d310e0ff81fc8f531b8c3d44c41837a14b246cc28f1669173646289e911b117262e485cd04d130f6304815889af1a0c26b43179f0a0c5a592cbdb10da278c5924bf990da2fe261dc9a71e4530de7c38316986b070433b47cb84ce081239ec73d0f9530ce2358235045d30c63cd878f0a6930be0df8386985b07041c34c2b9152248a170cbe105920b82614c79b0f1e1f62186c19d06dd0b6616c830c8d5b3e247c28a090d59308e6c981911b21307e31e86530c9d) (q (ReplayFast.packedGroup 6 0x163a683c2c90b3612ba63cca7318f227c2682c27b097d340e42c884f045134062b2834099ff0f4c19c83aa8b4f0b642d3828a951704245454cfd960a13ac5de4c8f880e336a5d6c289040d2bf657e8871175a323a536c94914d9148e2ae8522980309c42908c0093cb0eec15f89e48e671ccc476868099f72f8401f84c107760b240524cf982e2089a5e9c8e317a506be47181ae99e737fc30f8cf299ef1ad43274a9d91ee2a72675c05f16f5316621b843d16f50f962998c5907c91f1e04a83f88e831f1c675874099eb136c2738bf291871cdc08746679186199a643c8c5160229f249ec8c5127911e65f3829708f23082365cbe9171a14bc5f3841107f6321a363c6c70d962c84791430f85760c3a0e3c69d0a420f9a074c8b9038e241426483470b19015602a83d301d117be47e86cd1e4611742f741af97a62bec0d7898099af2edc66b4cf39c0e2efa678c8d507760e8231ac63517c912a620883a109522bec5d84cef976e284427f8cd699db21942104ceb90d61f1a062c4d3077a031230cc0c7014a1862115c1bb045528ee122825317e5281e51d8be488df11bc610826b029a2c1450343e793d20f9c540456f97c6249c26944cd899a15ba60ec9db117e260a5b6c2c116d9034e0698bdb10e61e644ef8c1c979b2bec5e64a4f90ca21ec5fa46eb8dd6293a674cbe90376336a42dcafb140d212642d88488eb30a043ac4ce795ba04b2672ca43098218fa090c121121d0f6e32d89df07b520764ef881c9013082c3c786531011338e57a89fc99c31bb45fc49bd927e26f266dcbe90aba0d025e3cbc717d1331666d8be698ef0afc5f04287863e0a1a576caed15ae18fa31dc8e3198918d631a8c770c75337e71b85c888ff11fc5ed4cdd970a21c457889ec99b72bd42204c0f95e6303a66ccae91175335e3988af515912c963048b2496db12e445046ab97c20f1401f86aa94331e9450c8b6c84d338dc30f826899ab15742cac14b0b29334e436813b88321dfa093c127027525564768264890f2f7442785c289032554240848711a10cae1958be099a32c444ed8904832f065c0ce87d8999f08e41174ccd92d62c0a4becf1f176a25f4796496b96de25aa536cfed0e0229b2143c28705e9076648281d9121915ee5ed86090af5332e2b28ab6894b2f9c1f884a518411a9e19c86a692d7253c0018ae9040d13b65f289ff12d50d862fe878906c1015e12984ed00ad307e3c7836f183e082a664c63d0c9d328e5f485650cde06ea4c7c653132e263a008c0370021327e3938bb7048531ce32d8b8b193d2b4e56985d518e623b41214ad3942e23ac5694c738baa13fc31f445f89722bd422f4a8f857e31ca4d4caf30a422b3a30cc81f0c321ce211ec2390479117e521845e908f06f41c0484582de286a3d5cb69102226a454782208c272bec53944bb8e3a20b43d5407580ea02c40598bf286a32f9436f8add039e175464242cf86de22e44938ca284df2fa42ce826f108a211c5ec86c117b61a0c51e861317c109be5ec82cf046a09ba167c2cf0d0a1a1c2b442cf97962f82137cbe50a8612ec5f083c5007e0a3413782cf06a124c65758af70f8d0b7616e893099030b2464044ef85922c5226fc4df09de2fca0d3c41506e904be0d3812f0315331e41a883f0c4d33165db873a99870ce42cd8cae839f2f9436f8add039d03163248083018903265ec80c9019601044b04cc1812a196c0f14cb397ce15741f9897499332b7411d4c9195ea0aa25fbc8f709452b56521824315aa12e45fb4c8795e62b22346cbe1120a244413283270d192c6e020873892fb2ed458d89171e5518965ed897d0ca206143124c1d8cb6221234dc8e10d352e365f48c1d0a651c361fb874c878f182458083c6859f2f84167870c8acb15945c68be6942b2854637c05f05dd309e08381031126308c5ed415d830a05742424b29840a180c3a447818c1618243c080e885670acc708827504ee37b46138e12961f2c3c5f146918582321a0d0c1a10d2117262e48bdc94ff0afc64849fd976e31ba134c2db04d109c61388b2885b70b6c53f4011802227f263ecbe70286247c03987fe986330c45ee4b4b989e2d2a5bbc0cf16ed316e0678cb296132bec5844b3f82e231f257fc2c11931257662d8bd88273003c09c45d78582175a45bcb3f17b11eee57f88b6802f003c00b44fb960a13ea22bc40f037e23ea1a0cbe908ae14b213dc34104f5074615e81d0890b12145ed42d785ae1eea496c87712b91a76496869c828f003c0a34bcb8b360b245e54cbf8e3a163a345c25510d2077a04ccbe51faa1a2a032c0410189009604c802500c916e60de828f0a5d15862b085b88c5f2f7439b8caf0c5d32f60de85610a5920765c5881c9977292c4c1443195ba10c2610cbe708e230842364cb980be0daa65bc8b9120e245c17b4a6b820e04045f38af514d51a3634682f080a72f6c1e9805500a532d65f183b700fa0daa659caf316ed2b9e5738be699632bcc4ff8a20986b00f41764acb95e625fc607424395962b32120c2410116090a13dc07d1869074614c827a838f071c0e8890695cf0a5c52645c38b862f7243ecae710f932be1478b3494e329c42334cad89b6139c4684ca98b4214ba653c99d13462fd24a2cbe70aba2512622c9ff188919762b0852c861b2f9c1868206852b2f9c580865c84fb) (ReplayFast.packedGroup 6 0x2b3246ccaf312f5229e37f8bfb114d1cd64348bf086e72f8c146854306e50dae5f1828d0a860daa24ac2cd15e62b22134cb6918c2236207fcd7f04ba38dc7208e5717ba2f6c1348ab301fe07e2249cbe708f60fcc0a1855d04d5019e0dd806680772f6c04880f50925007600e801b17b60d7424a402f88221cd42558ac8805700ac01d80ea804f009c01780ea87670ce41d98c1a95333d9c2f98f6f1f123e1454c4b6f97022ba45b78bfe867b25ac19e47c786de1f1a4a5c59b16e1229e7b9894b114d33e672b867694db3dcc3728f890b9628245364b5f8ab2154c5f94327864e1ce2460c8c102412cae1b08b5e95872bcc595446195861182578c543166918c65788b850c61333e2c48cce8f97167c3e54b958e322e5243fc17910fd151e5f08be517c6150c1d98546801f003c387812299bf336433987b698af187c21345cf9e1a173a236c2c90776337a234cbe708d2315c2364cdf8b360e82143c28717c11f063e08bd899bb0a3c5c64c4f85923142625c4c11a0d2ffe5578be096432f84103833511630eec45849359832185a491c61f0c2d0f4e5fd893516423c7a025cbdb07a6012a120ca1317c90216008820280f72f8418f892280b3016403d824101092efe436871916c9089642c884f04492c2e12a886d044528fe2ce83fb095d179637086df17ca150c58540a9857e2f82053c0a9014d0aee15d8bbf0bca28fc187467393d619cc62783a2973b196c49f47cb84ae088a33bce370cee2f7239dcbdd0f36213c308467795422e742fd8e4f0c2d163e55b852d17ca10442c7463b8b3e024c5f3855d05960dd41648167059a2bec31d8c4b197d18ee0b3859f05960dd40498be70aba2f9455b409391aa0b2c1ba82bf02ce0eec04982c90cee2f944ff88d5041e0b2c1ba82bf059a0eec39d863b0b520e944f585cd071a2f6c303827b17c62f7434d87ca8127167c0494b37851e14ca489c8ef104220ac4898bf48de31c7468446778de2167c46a82cb06ea0afc0b383bb01270b3450785cd071a2f6c30588cb0cee024c05e84a68de30b2c15f83bb0de22cdc37882bf13d6181c1c64b3795e60dd44628bff0b3e0e92378c2c90e4e23541658375196a0afc579820f02ce0b3427f8a21181e16a459b85df156e27ac2b285970de223143d181950242074c3db820b17ba24a41aa815b0e6e213c369853499b3276c3db4cb597c60a342a18cb4966f2bcc2d48ab70aca157459b4c758aaa156c2fb4c39985a05845bcc20b0e2e2de2610c335116300f439c45bf8c2e22c42df4bf997ce13a46104b4590b20ae42bb49378ca224da397cbe316d21922291c1bf0a45186e3978bf888b32fa41a0852d17c60d1c22c42b78c3620b2126cc1d11e1029e15b80a718e907be12681ef01220792577cbe90b3a33a249fc9e9144919065a2878e8a1724fc49e444b9322177428587910c81111e2258c39088d22b657781131159323e166856711c60e82445c8e311152c965ed86831649097612e8bbf0bca28fc60c49a7928233ca14dc8c9183a1ae4478829a8b2b16545f349359e7624d236acf3b0da91b1e4d386c698b7269c79248fd91fa1b1a16fce6f05bd2e767378b9c85670acc723400b8566002a13ac2751c89307613a8e46919309d400545ab919216aa2dfc8c90b7d15b64648e4285770aec2b6425d84ba15b2348c69117c10b6e16d8cde9653167c67f4849946a2ca22e4c2db0b91195650b88488ca70afc32a45bd95e616f2167c93b1839015602a8bda85870424167401185860042327c6530c9d0f961f28be8937b277c4de4c5397563372615c0d118b52bfe57f8be096ef24a4615413982e604e2545c0f315152cee04a893c964b2c945ed4adb9e060a4a175cbdb1afe224c1754aab960a17a2553c23519f10a6e5e1829a95370b2429549c38e622f32149c9c304ea0aec14949c3801638dc72286b90812270c3f04a73806e05dc1658a9a93870aec14989c319e637b439f8be8928309741494051976e0142491c2890bcd22de40d8be4915f316c2908af309fe2b223bbc2bf17c11cae58284eb0eed0d36165834c878f1cac43683c68f8308d445b434d876e0b1401f834c81333f5437285cb0f820262425cb0113e1212647089228faf0eec16483a28f6f04843db474d960229cc154820a8a8f2f945f08be3051a0ce42a3468d853a27ac4a046158b3e304a2bcc2c906ed158e29385e68a232b6430a449580921252021cbdb040e0d7402180ea800f215400342d38ac60b4a1decbdb04a21ba2170c05f05c10d66020803f0e990d5e6478be88613196c4ef898282db2c0c45787d719b104a65ed860310da11fa092c79b10962122030c06105922f82030cbdd16d204a43708b3b042605b4370812917ba2da45f084c11a0e049403088c50b362aa45518c530d362b6c56b8aa715560d5c1ac805f0cca0c2458288c50d3a27a451a8a81172633745bb860509e2244454f868d026614441de84510af2082a184c30917b12cee503805f18a515e625b857886132f6c5828be1098233ec01f83bb06ba0bc418483e112162cec487412182422412327c63d101e265c32748ff97ba18f45aa404591fe2ed2016c02d008a03aa5a1cbdb06ba129a526ca0b17ba274e2b4867d8e6e121a2e8cbb516862c842e846558776274a14ccbe705322932174cbdb0cfa19541744d0993fe))) (q (ReplayFast.packedGroup 6 0x1f413c8095090a2b7460a8a7714f2064406580410e961c3409b893b0e2e0574232420380e20fec5f441a595262fa40978be306722f84561846c82d323145ed89e91492189438b412f80e22f9c2038be880e3003c5ed8be107760b240388b69001227a40d2816905c200fc26088c305e22f9c5498c2b15e623146308591120e1b5c3628aa907c2281c11a812e834b2fa40388009001e2f6c0d282030f4a30ac630420380e2069456e86df109e2da44ff87270eb106c61ac8c5883072f6c31e86510fb2060c24241a597c20b2456e86df109e003c5ed8071001227a434e8b6907762f9c275872707aa17a41ac88c7034a06c40de87a50bb624dc2908c8515622a4c48241b180e22da436f8be105922b745f384eb0bd20eec427872706b206940d18134834b2f8425c843305dd068e4558a950c5901c65f082c917c601c446185d717ce2a4c5f48ac3147901c65f48a9317c21b7c5f18cc305ba0ce41648add109e0eec1018a0700be01c4278873115fe235c1ac8c8d16f61e8414384bd06422cd429e824b03461e943d382d10d2206c425089ff190a085c103813f15ea06944fe83030751068e5f18be11986080c36f82dd117501c65f18be119862b7410186df05ba281c427854b034619843d380708cc32f8c6618be104061b7c16e88ba8a97003c5ed8af30b210b765f1833907761984452836a84072f8c66183390dbe213c5f083bb001e2f6c5f384eb0aba211c39383d50bd22b7445285a5025a32340b088c706d622640ce8c150c5a082c0e58abd00c2257c33c870f1a4101864f4890c801f2fa4445800f05c20b745b48be107760b2401f84c1118600241788be71526231410189ff15e60d944838b63120a248403083fb18da199449389b30a95018603088e316810d964ed8672801f003c5f44135825a0584616820a8263256c4ac400f97c2013416483bb1116002400783bf118a04c41ba8af3042604d43d38cd10ce61484482413585922b74445800915e623141df83bb0dbe213c5b483650ce6241456389ff0eb104c65f0800f06ca313a038c73702321c32007cbe1009a222c0048be709d6052c203855d0bd21d841a18ab506ea028400782a300e204d4098476197ce101c27583d517c2222c0048761189d222e5f4888b0e7d230e6258be891172fa45f1833914562f845e5836511151d760838c288abf16742af436982960da231fc731176e2b7464687630eba18fc5de8a0b141a23b45eb88c291172f9c20384eb07aa1d864ed88c70dbe213c56e87611115305660a863684072f840268d05040601860df806095e30d24657414182821d2a4facafb0fbd248e5f4833915e1242e4838c97121522ee4ff8d1e8eb304b461c44099faa102447e8ac108ba27d43ac48a798ca17ec5c047599faa2f945ff8693114d154625c8c80891b248c581420183fa08042a842c79fea3fdc401848d1175080e13d83c5058e1d6410143298652087a586c01917691ca65f28b69161a1c5c39444ed95d2237221bc05f09d907b60f68334883710dc20d80ee8b7f096c2df4a6d93fe178a363c6c7153211745364cfd97ce0fcc67e842f0bd134c600c801f03ea2a82696c73115f62ef2694cd29084d2c663938adf1742090a40cc8190b422c62084c2c51a5900d642780f3021200d2695c6c7153234aa697c05f173134b601f84cf05062dea428c59f10a101167868f1f008934ae22e80988127161c0494d298036007c5d940219cca2a2c731401f8042007c5ff4d2781ce03cc4cf401b820e04244cf40198032006c5ff4a999e0633fa549cbe9077f0efc0dd49b19fea3fdc4d888cd15261aca356ca45160a11f623e85e887a73d9c1e98f5b1ee62a6435649fb975627ea692c3bb06ea348c5e34c3f87760dd468c4b418776024c5a04b23903e0cd20b6cd6d061e2f6430b816c8d572f8401f83c5051a1aac61f8b22877f34945ec8609077e2f6a692c84f15ba1b7c3b04d23881e3462625c4eb080e312a690c4110681347e42786df02c23212515c2d51455312e0b48c4a956b0fcc55a8d1a9a3b214c3844d1b89d612e46834d198c760e82642cbe50e4e2b7436f8935839e32123cacded0f2a24d268bc527043d345641286d90aed21461f9885099f317447ad4661837a2c5a0cfc193033d157e0dd855e8bdf393c67c4195872e1a242c5412397ce23145798661032a0aba030c06102450c965f082bf064a22c2126c2d717a906ae4a0824d05be06ac6f6856d17010a6e126829b178617ba4a1c5871286080a41ec83d10862b22218cbe513fe10c2682c04d1a09344e16f85fb18c9240659b86368ec31d844804d11942e1cda16fcbaf05bd2d665f484070b362f1a0fdc1fb16b12e0e22e8b82997322e43c748518672150c4284c158c6a0a3c65c4c0397d2150c6014b83982a026224ac2c909292dc63938b828e270b14389433d91ba0cf216fce4f1cae2dc416f405d851a150c02e4d0f810a34365f183c500fa0daa685cc191c9e38dc07f861f0c2d19de30f8676888f0a3c370844695d7393c5754cff9e160f4a67dc605150124a631d83768a8f2f941fd8be10972151a32ac9290ca9151e164854699f32ebc67c44d9975e1362604cbe70fb63022630c69b1501306e362820a87a7316c1e94aeb9c6e1dd45754b819c9e395c16f861f16e338dc30b4aeb8c3e19da4bdcaeb15b2) (q (ReplayFast.packedGroup 6 0x59c7a8845d02ba40147b383a71e2e2b042ae83f302b217cc7c8803503760d6c39d899f17f602648174183837629cc5f8892902722ffc5fd8099205d059e2ae83f3147a059c353416997ca349c00d88dd1862066423d844682bb2ad46274159801e2f940ac8be10e4e2f8c2a183390b3e16343dc86ca82b316a40078be517c60ce451e8be1196a23541658895037d04be16688c50ace14841b28a8881670eec69183a102ce0e02054c2550e69003e0078be90e7d028622e86e480ff2f9c206829880b7122c54a88b30679003e0078add00b601fc4718c9e80ff01fc007805b15ba213c36f872713fe2da43ac87a502b901fe5f4859f17d22f8c609807e80b72fa42cf805a811317744c5405b801e18fc0078be9014201fc3938a3915ba323402d8089141628345f083a717b62a0408c87631779022602d80a116d201fc5f384f7001e1c9c51c8add0dbe2fa4509811901122fa436f872700fe02840b48be1077602a45498b69147201040c183a281131cdc4548517148a0fcc23e405b9f222f9c0078be90aba2a4c0448f51014217cc5b4807f09ee3f9c3938a3900822b7442786df025a37b413b900517422eac81780b3025e0d0c7b3805b0822282c50685e915ce2f847818adb074e0afc5ed8d7d150228d412e820d183a23c46b6870f0cde31647e981a30c3e2ecc2b6825b170223f422e8135157e20d42f7847f19fe26c43d4405b81422f9c0a58be915262da403f84f70e4e28e40208169032e20d441f81bd17c20afc1dd8bdb17ce157442783a313d6331c0ac8cc1190a016c1f9897508f22c820cbc07f17d21b7c39380a117c20afc1dd816915262da451c80410746060e5f384f7109e27ac0c18c8507e61ce417d83d482d30e9c5f0412f80fe1de41dd8be0816702845b4807f17ce13dc56e884f0dbe1c9c0968be90f361d740598169125e321409783f317b60f5429a808d0cb6231c3f4898682d31c9c51c8be9141628345f083bb074e0afc5ed83a30cb621a454089eb110904be5f483a717c102ce3bc83bb17c102865f48be30b3e02260078be900fe18fc609407f801e02243938a3915e6342408c88e100fe10442f185a9176e028456e86df16d21cdc427875881430b345f08be917c60ce458a4089801e01fc20885e3176e16a442786df17d22f9c20783f301122da434d8c8517c218f461f820d0e6e1f3a044c00f17d22f8c19c807f0822178c2d48bb715ba0edc2c084a880ff003c56e884f0dbe1c9c0968a3900fe29b44ff8af30b52342408c88e10e6e02242c08be881132f8c5b4815d0d8a2de431e87ce80ff003c3938a3900822b745f48be70aba04bc03f8a2f032e06f43d380ef0a4205a467e84f90bd22f9c0a5855d037a03bc057859f17ce15740de80ef108e0d041a2834301420a8c04482b10a9a02cc3e84197801e28bc24385211a5905765b4872715e634244708a3902321cdc1668be1077627fc56e8c8d109e1b7c0968be913520d5431c819706de2de41b28b5680ff003c5f4884f0dbe1c9c56e8f17205e04bc2d48a93176e3e445f3815d1ea201fc0ce8abf0aba06f407787a50f4e14847b3869b0e6e3c0c6f682bb03422ab42f98adb04ee30744788bc311fa11743718e4f1fce04b48028e371c82395c0d28b39118e22e4286894f085e2a847e98f0b07a61b1c78f8b0d144d069671b8ded04ee35b415d8c1d11e22f0c7278bdb1afe2b8444985bf15d63c2c4be83d283432b7457d8ace833b2b743938c8d0dbe0674506875b0b5d06760078be7025e2fa42d48a9300fe2eac5d0855d029606745568ab90fbe2b743938c8d03ba2da451c8041109e1b7c0968be90a6a293409a891317c205a445588b9122e074c59c862d17b61ce40b3891e833b2da45f3872715ba1b7c4278be9090e04d468f852111561ab4567407f97562e843938add109e1b7c096879b00fe1b7c5568ab90fbe190429a407f80fe16bc3f2853480ff213c56e86df0e4e04b43cd84870a6a201c290881100fe16cc608416987762f82097cbe917ce2f8c2cf812e82bb2fa419c8add0e4e323442786df025a16a45498923195e211c68f81610b4a2ab455c819d05221f7a097c1bb19b501fe3cd8c310a6a22e4320890c80e32f8c19c8d0d19e1003e007859b17d1003e038812f00fe0024007407f87f62fa2007cbe9001e2f6c0978b6900e2104420a840717ce2a4c03f82e10cca0574038840717ce2a4c561415d82ba0b245f0415d918a27a45f083bb007e130468c82f115e624bc483893702b901fe038840717ce231420a800f17b627a40978b690822213c5f083bb034a1b7c4278071080e2f9c4628a93001e2f6c4f4812f0d3a2da4208892707fe1a0c1fb8203001e2f6c097869d00e2101c5f383ff07ee1a0c4938be105920eec36f884f152627a45b4841109862b8c572807f07ee2f6c34188c50f4a1cdc6688b110bda05a41328137126501fe0c1824b068a070403f8bdb0a12025424281a10c4d092e5f0840717ce231420884bf041a00dc579820505e2241c367815c840715f4096801502d2060c3d28cd0834b34644978937190905764908b46826f0104675412f97d206945f183b700e2003c5ed83bf08260ce46098b4d025e0b5c25f870f04f202542b5412f801e2f6c038841317c60edc19c8b4d025e0efc10181a518261b7c427841117c219e425f870f041e) (ReplayFast.packedGroup 6 0x1e0038be88167290c1ac408d86622f82042c6c9007627ac641403186762132003c59f000d007650b808c802727a42cb4007800e2f8401883450686004c10980848027003c5f2815900260074003800917c20eec15f87270d3a2bcc462808d142e19544d4805f1486179c18283a2811b1a7429089e917c209c467d8041064e2442018c00717c20afc58a40078026056400e869d000e084c5f740078026056400e800f17ca001c49789e9118a24dc0468343068a2f841dd869d06ea00dc46d811d11ee00c2049c69d185613fc57989e90e4e213c6298a810a42195446088170f46017c1058b7b0bce1b64091804112362dcc3aa879105f90236009801d059a1732003c00f17ca056400e81bb00262f8434e8c2b09fe231457989e9000e2adc66585970246194404682cd1629023609081c90415001e2cf8be1001e2f940468093049a003c5f28be1011a024c1a18345057e13dc1f983bb0aba2a3c1d883a3037626b4059800f02b22f945f0808d0aba0afc00983bb074e024c0dd89eb125e052c463829705f6001c46d8375049e04e45f88b2081672a340078be508ea012204cc4230856179a049c2bf07760e82046cbe1077600740ac80130d3a003c5f289e9118a02cc4978ab5126e02640468587007e024c39c811d0e2102360ac801d001e2f9400980b3125e1a7404680e517dd02366158737011a2a0208ecaf30c160c2c4838b630a42248460d40998d3a30ac27f88c50e4e15740dd88af0e42298c127858b127d023634e8c2b09fe231457989e90e4e213c36986c50e42298c04c87b7154a0232059c3f303760e0204cca6314ca135200ec59f17c2007415f83bb001e2f945f383f3029615743ff847700fe1dc4547877907620d14024c1bb049e23dc61740078e4e213c434865b099228944ca899117121fa401a836f023a047c3a78ad915be1eb41528006803b167c5f08f03001e2f945f381671ea22b6c00e855d07e60564009869d1f220264497834506862ad480280b3037a1e940778521009237b42c384cf17aa058c31d820d10a62f04305842b15560f9a059cbe7109e00740a5855d02b202cc36c8535104a06ec09740b397ce003c5f2809906860d140ac892f109e007400989e902960fcc2ae87710376093c47b835b135a079c11781df17e2025407580030bfe165428e8b0509ea14343ea88c7120a241c166813d0e5a1212024cbe70aba2f940de8e370d3a1e94290902f07e60d6c3938e4f1e2e3d9c0a585f304ee09d415d88f11c8202cc72b8abf049e210447a81df17e202540a381450206008437e8c650091051e00185ff0bda165458283e6828b213c4f48be70d3a0dbc214898b041623bc46388bf0c7a15dc1ea8b930e8e13e2097c24f03cd03ae1b78429041623bc33640b384ea393c4788e411cae065a04ccbe7016500762cf8be10e7e3c0c0078be517ce059c7a88adb0f3617ec00989e91e2e3d9c2ae83f302b21a742f98f911bda213c13b902f016638dc01a892f156a09d4543900518460074366845d01322fec56081bb06b6204c10585ff1ada0aec3f08e4118ca16ac6be8a7312522bec1098ac50266300200ec79b003901263668b8280271cfc009403397b603dc024868c8027167c009401d82d218f44cf40139afe37b412e8e371c82250460e87e102b2060c46486b915b6003c0978fe5028e393c72b801315c2229a009cbe517b62f845398929080a06ec4d6825f02e6333c605823300261f5c0ce85508027401400988951ea23c0c47e845d1e062f6c5f083a71e2e2b04539892902e6302c11981bb17ca004c44a8f51080a1c2c12f8ccf135a04e40a28f67205e0eec2f98f911faa068449780330ab603ac197809517f600747b984090dde057436440eb9ece17cc2b2855b0b2e311c19789eb132e2fec3648f7314ea1bba019d02f17b6097c5f083bb1e063e445f2866f17e210ec21a840901ee0124019838b01d506867b3902f118a2bcc5ed825f1e2e17cc7c88be5191e283c2f889050b2e182c04a803b003a10220cec3cd09bd05761e68490828f2f6c5f08183118a1c9c42783bb02b2003c5f2879b171606ec5398929080a05cc38586e10a6a1f9c51289e713b2283c497819c825f35fc6f6825d1c6e39040978e4f1cae2f840ac818317b602cc1a18345125e003c5f281671ea20574802814b0aba0fcc7b3902f074e2314579825f1e2e2b6c1dd8f03112617cc7c88fd51ada2b842df81ab11fa2b0422e86e30b9606ec53988f70cde349463388f517e21c2c0938095155e10ec21a8bfb1ee63e24504894910323f644dc8f851ede3d6c5da8f1f1e162acc73280210ae220840a382cd06ca00cc2f38a7b03f1051e0a38727163223140d08a5b0b6e17745fa89d9072d068662384590bba24743b9414793ce2eac4378630825f05645f0818317b602cc49783a7118a2bcc393884f07761e6c01a8b8b0dea04bc3db8cdf13ce276431d819d0dc2051a0cec8070a6a20443f387ad011a311a0cbcbc317ca2f9c20b8fe71e2e3f5414d8d311a55060e2cf8f0317b62f841d38f171afe25046f6825d183a38dc3f08e4115c2224c6b685ab114e2b0456d88fd17ce052c2ae800f17ca097c0ac85f31f2205747b3900502ce3d4422e818317c22b6c7818d7f128237b412e8c1d1c6e1f847208ae117b6224c6b685ab114e23f40078be517ce))))) (q (q (q (ReplayFast.packedGroup 6 0x216411c8233041204b40298add02f6216411d800f11ee05dc0b988ff00920044416404986ea01245f0405398f623d40a5855d19d20e04048866f012e02c4135842f00e605742a688ef040101465f3851d0a1a15642a98b5f0a4e138c1944049858a3142007c00f000e16740bc8bdb04ae0fb2019c1330281003e00381bb17b61f2c0198be50092003c0bd8add0b7901363848ce88093001c5ed804903761f2a024cbe717b62f8c13d81bb02e605dc1a487090b3e0e0201ac28d0a8614141c18003006900ce5f080070066167c251403397b600cc5f183c502e6099415e8b2880672f8c19c8033001e2f8c1e2800706e6343402e804915e6238c2a1817b02ee342420181bb1952044a024c59f094500d629388ac8067167c5f18be707e633a2007c00f17b62f8c5f28be1003b001c56e86df0b3e28f41db8339074a095c3dc82c50f96340c0bd88f706b209e403e80d50195003e5ed800717c200265f1859f067201c43dc81730f95001e5f4801d0b362f84019800700922bf40078be5003a12e41fd88e30496002434e89df0d06249c1648bb7158630ac57984ff036617fc5b889cd139e2df401a855f000e2edc00e824b001200cc34189270e3621fc3d28092806b217c0fd8035100101260078be5003a2f9c1fd804880731fd43fb8982806700741258053001e001c5f4804d00a62e2c5ed800711c6097c4628af3010a2fa400e824b124e003c5f280090e4e3014561860b17c200e425c83bb00a200ca026cbdb11c6097c4628af3010a276c4938be5001230140908be10972013416483bb00aa15cc09e8bad0bcd015612f8be5043204fc66f87c70aca077c0f0806b0e1e01bc141844280a700745f3800f17ca2fac0248be880a300740078be517d62fa4024c1791a362f8201acb6110462fd200ec24b000e00d45f08049001e2f941dd8727057e01445db88e3118a2bcc46c801d181d01460248be709ee003c5f2800717d600d41928051049e2fa40dd8cd480931c9c12580350d3a001c5db88e3009223644574049806a001c0288be702960124054809e809301245f38035000e0144029809117d206ec63d405384be2f9c125800f17ca001c4938beb006a2edc47184d700a21c9c4278be107761a744ef8053037a1e945f4855d04ea23d463d80ef012a035c147814502b2020c4a980cb07f2010445f827080a72fa41258035000e2edc341871b0d421a54438892711c6135c393897b10be0de429886a304be003c5f28be717d6273c028884f13be06ec13a89f511ea244c44d805280932f9c125800f17ca001c5f5803511c6277c07581bd0f4a2fa413a8007006a2f9c0a58be90aba015404a8051001e2f94125892717d603bc29d828f0ee22edc4718727049e167c2f888f506be0e3c1a1809b028a0964024809d04322a2c05d8c4281d72f9c0a5892717d62edc47184d7139a1c9c4bd8051109e277c341824f0e36217c438837916c227445f481bb04ea23d4345882b012a14d436c80ea815306f45f4855d049e2fc204fc683176e1c6c5f489d1037602a202ac051049e077a029c9390a6900d602a8bdb006a095c0294055800e00d45ed80551586182c12b803a80ab2fa40078be5000e2f9c5ed803501ea024412f855d01da0e3c2f84035806a2fa201ccbe1007e133c46289db0b0e2f6c31d8039172e04241dd89430e1e0bc41ca848919961f6a01ac00f17ca00d45f08bdb04ae042401c81650b3e30ca01ac03517b6097c0038be10496015404a829f013e2844109859f14e629fa04fc09f006a001c5ed800f17ca0c943bb8be1193e21f403d82070b3e29cc09c8a7e813f00d40078be517ce2fac6598ae70096081a01ac72717b6001c5db824b124e003c5f289db11c625ec04f8b19158623145798c0f159630145f0860b0242317c56a8257077600d40dd812514e6167c0198ccb071e0d141a1839906ea0a7447b8127102a1782019c00713b6213c1258927001e2f9401987db19b2122410c86d9033e081c1448272824b296c59d8c7a806b092c003892713b62edc47189cb139a1c9c5ed825715e623145c58741028e0494346837916c2177407e8221006a140c60f409f800e003c5f28be717d615740dd82870b3e2f845ed8a7317ce17c45e3838f073205cc47d8127086a10ec21685e705e6027c2864287837615740078be517d603ba13acbe70aba000c28e85e90a1a2c14463812084cb00345f183491a1d09760cb828a84b72f8c1e2836a82272f945f0828d078a150c4628af311c6276c4878c5f15aa044c4568573186909367b78d271745092e1258be9001e151c0038bb70e4e2f8c19c83b7001e2f942a18be1051a0174686824d17c22bcc4718ad518be2492126c2cd073a125446a824309a22812125cbe317d2003c5f28be710a1080e0d08ffd05b217040cb41dd8e06070420b8fe4837f3f640df41d39e0623f20e4cf85062907064a48700837f25247f741ab9eea3e2a0d2cf730dcd068e7b98f8a8017002c35c41a1a05e1c1a0ced02f098d065e81786a8810b1ba404241838afa30520b4cd7f1a15059e333820482c70d345ec415d83462f9202ec05d17c5056668a8bdc828f21ac4fd413d91622f8202cc0bd00b1034e1a28cb4819f033c06880d2825f0fc45b64035806a2f7208fc3370e2504764a58be880230404161400d801a0042072c2bb0ad9) (q (ReplayFast.packedGroup 6 0xd403640718b3e088a036cbe703762f1a026cb69000e059436f817702e605ec2ae81bb049e0dd45e386711a062adc208812d0afa23bc4ad863d1689004e127859f0026128c054817706ed002600480070b3e128a004c009003a01b404881bb009a2f942cf807080a3249c5fa85dd016901366128165001e013400889e915ba1a6c04f859f00a102d65ba86288123001c2cf84a30b3e05cc0bb892880db002403689c90ed901c65f3817702e60fcc5e3406d8b42001c25185a102e605dc4944051801e18ac2ea892715ba1b7c32d80070ce2340c4b0823b11fe014c4ad812d16fe082c44281930f261fb42258628803b001c0dd87bd049e0074028805517ca167c030405197ce2f8c028885117c901860dd824f17c6088c054817706923434601405595e6238c4ff8cb10e3e16841114051800e06ec127801d17c6014456e800703762f9c2ae87bd003a2f8c2d08d21161101460288add17ce15740dd88e3112e167c69040518b3e088a026cba915ee24b200ecbe3000e167c51e80138b3e093c054863a8013003c4f4800704ae00744628af3001201344718ac3124e048434f8b7d0126004c10586db0b3e0142026c2570b3e29cc0548928801300740038be3001206ec13d87bd11c62bcc2cf804c80a3001c0dd80a909462adc0bb8374809b128c5fb86f102ee0cfc6018be4803b167c00e403588220fcc120401d97ce001c12b800f015201440038257015200745398374803b003c003850f04ae007401a822d10b2088c02a80a9048e29cc5f381bd002201c45f283f311c601643b481c508d6000414185d5016a158429b8813041616c446a804d0bfe231c1e683d700c2149c49085e680a30da40dd84a311ee31ec0718a67009900d60038257015205dc1ba805117ca001c0bb800f0a1e095c054801d006a2f9c1f9806d02f6340c05e879d045208e4008862b11c6249c32d89e9197a16e455b8b9d0fe60b3c3148559118e191c0588b7f1122266410583bb12aa1b644b480830b6227e447b84810776001c12b82290466340c5f283f3001e020c28480d701c6032c1d5804105ca0b9c171844d08920fbc37c815509c6024205ec0b506ea197205ac0590c56238c493865b059e18a43b78995132202c406886d31112201c29a8adf0f5a24c45d4887713d902c64488c6a812306d410f406d841211ac1ba81bd11c6249c32d89e900da07142ec80df009901b62d888c7126e24fc264806d16ea2e242b0899110aa215c3358965126216d2036c0590022238c493865b13d224dc49f84c904162dd45c48561132217fc090866b03b2202c49883790f5a2782026c3bb0099014600e80350022249c003817b001e196c12b8be70a1e27a436f8add0d360144003850f003a095c01a801102ee02a400781bd038a08241ba8b6910262b741dd88d50756037c0638041097501461148d03047208cc52088ff012201c4096808312b60eec5bf820b0192181410c87fd01ea03f407b80fb0d620d743f68b9d0c52231c4ac83f300a1013646a83aa806b001c0bb8257015224a200ec01d000e095c1f6401d97c62f9c0bb804d17c605dc0bd83c517ce003c01a8be515ba0074206870908d601f413c80d7019100760038009006a2f9456e86df04ae02a45f18177069205ec1e28be7001e01b400e846a80db08a46818cdd06b2275404180cb01ae142400e88f6809b0da4026405d826612ea00ec01d17c500d600780070012095c0548be302ee0d241e28be70a1e34341b9825b11ee020c01a8be70a8600041f9888d0cb605ec0bc85810dbe2b745c681bd0e0a02c442a8857016a2b344bd889715ee329c50685691462261444885ed197219aa01ac3f317c6150c44683c506e6017432d8b8d089e14dc104855907860a342a183f3078a32941ef851f098a234406682e7050a09f44638207130a0864037806d06f609b401a40b5823e27044638308816304b433485f50a0a1e3c45c8984803b047c4638bd280132f8c0038009003a2f92054c1730386088a04fc9cf10ae18ca04ec6df13fe04b4568851110aa215c13040978bba21541e78752801f2f842cf8007001e00345ed8257012e2f6c007800d038629fa04bc22302e629fa007c59f001d024e4c9842881231a6c029879d02361b7c5b48add0d36045a038c69b00a71b7c5b485c300a5012646289db131d003e0038bdb04ae003c0bc83ec801f001c5ed825707da0124579817b02e605dc038817702e60dd4007407197ca27fc6848be10e3e0b341bb4059901a2e3a02ac1c30f7229cc1ba400f83762f840038bdb04ae08a40248ab70a1e003c02c800717b6095c11482330092332c287858d02e62bcc462800f0a8614ec02a8ac3180a249c66c860b127a0864346809506ba03ec05e80bf01821f24144832b0a1202d447b8527058a0be202ccccb0b1a05dc0b98af3118a2e342978a050806048c02c806b924e336202cc8c50bbe01544f58b6b04f1015611c88c50bbe31444f5838d11aa289430580950a12016407840538baa2b7409a4049800e2f6c12b83ed000e2f6c3df817702e601245f2820906ea2f9c1f983808093001c5ed825707da001c5ed850f001e2da45f382570092083c0e283691a0623fc34d8345171a014c20e841106a1014e5f383808093001c5ed87bf000e05dc5f3870911ee05ec5ed850f15ba003c5b486df04ae) (ReplayFast.packedGroup 6 0xbac5ed8d7f112603920a2cba9028900d656f8034828b2be443a411b880e046a0a0c8a90e5d04fe4bb8979120904f657d860913d222e465b82cd10f102d678b842716de02d206bc2bf075e035a09ccf0319fd04d6479812e82632854324401d92ee3d9c00e412598f21bac105411f8f0e1e2c15b405b9fea3fdc401805a82370b04222411395d22a8204ec3851375013604e804c82132c0446284410dda1044680829481eb166c5f984b501e903ee29e855507c903de51d823117e503d61da8237152103c61028521102d037e1e680de81db2f8425c82c105120c7c17b40eb9cf22c0a06fc3ad0755035e1e583a280c7018c23940d599ea341a068c61f0a9d033678b8bc315822a645fd8aa100422372022c0451eb5030e57d871d18f1030658086f707d102fe56e83ea817b2b7438e8ad0816b3c0c15a40b396622f6a054c1c10e0614547f3409f879a14aa04ec4171349025e16482ac812326ec6508385174e1a5a040c2b311e100060008be880ff0f442cc82d280fb25ac246407787323e42007c927001d01865898049a00a080a023c53f047900d65cf809e804b00645d240138dbe2b745bc400f97160122006c5890a8214ca004c2a50415001e80285c08003167c00381bb049e088c0b2817b015200945f08013124e003c01a8b7d13be002400683bb057e0dd43b286711a060eac11c83d1008e025c030800111d60e6c54e8b77012a01e42848be501861ce463a85f7066a07cc0f2406180c200245f083bb057e001c006824f01520dd41d583cb07a206ec1118d030eca05ec0128013124e003c01a8b7d0db61b6403e807911ee01dc201828305f614e42b14061801e002401a802517c2001c0dd8013049e088c0b282bf001a02a41ba8d030ce208e41dd83ab07a2011c0bd892713be018440080950cae0204068888915ba21f45f2807b00fe01e42848b21018607a4048873880ff001c0dd824f04462b745f2887d17c20eec00482bf001a02a41ba83ab1a0600940098927001e00d45be88f700ee0a0c0ba406180122f841dd82bf000e003412780a906ea0eac1e583d1037619c411c822302ca340c3b2817b004a004c493800f006a2df44ef8a25118e01dc107807900c21b4c03e8801000604b456e887d17ca01ec1038ab70aaa31d403f8bf280c30094007800717c2004c4ef8a25118e249c01a846500120afc0b2817b03761ef40068a110162200410c86db064a018443e807b040e01e45e488f6812f159466585330a5a2f9414784110dbe2b7400a409183e607b2040ca11016101fe27281ad091d01f65f082bf0776086436d833516421ce4059807a80ef05940bd826911ee2f245f284310dbe339a030c6d904861d4c5cf8ba90f26025a023c927118a2072012c73f0b3e00945f28be1000e0182012c59f00fe2b7436f803513fe001c0dd87bd049e0094007800917c618544ef80a9044605ec0bb871f008e0d241668be1078a024403b8009006a001c5f18615004a06ec127822315ba26fc0234077813a0254328807711ee0a0446b808117c62f841e28add0dbe01f453b8d0312b5020605a8be1078a0a0446b88bd14c2292c1e0863703061f14040812d06b2082c10c8b2c816b26342b28a49120102765f18be1078a2b744ff89df08ca027431a805f11ae01f204eca49197502465f1817b17c20f1456e8047059a27fc443871f1422258c107865711ee119414088d700fa292452589bc80fb2b7436f89ff17c618dc0c1828f01020db41bf8bc500f901fe2cf800717c2018203ecadd1346267404e850480e324ec63940558a86301a023c17902f6090a012c5a1004a001c11a822a804b00240038be30c2a326c2d0800f13be00d412781bb0f7a1c742518765015219c46818177069208e43318be100c22f9437886df15ba04b41ac80251492292c53c89c103a900965f083c50c6e18d40c18caf166e017c03e802518ea0bd201ac59f17ce002400381bb00aa00d4127807f044624ac63388f511ee083c02386711a0601c40dd8007001200d403f824f17ce319c11188f7008e157455b407197ca2da415c8add00da0e0420883510c7a20a45a2406d80da2f9201ac007037600d4111824e80db282c357403580aa00d40dd817b02ca05cc612817700e22f9c0dd817302ee0fcc03683750cb901c65f28add17ca1b7c493800f000e0dd43388d031916290447f84110cba18a41ed813080db05cc0bb837500aa003c32d803513be289446381bb00122f9c27b80070ce208e41198be107760afc03683ab031a0f441e5879708d101b65f383f307760afc1d583d107961e5c238855316be17dc68b405597c606ec01a8be7000e19c43de84a30aba29544288be51a4232643b1871e809b3f4c3f14035800e167c251859f001205cc0bb83750ef20eec5f0400980122f8200ecf7d0f850026003824f0376013400e8007001e002400988e303761ef45798c2b02f605cc0bb806d0026093c0dd87bd00aa2f940bb81730b420dd44718af3118a30ac6658ab700d626f42ae803480db2b2462f84ff0cae1da4285859f06ea32f2026c59f044500d627f81228013001c12781bb00e2001c009817b02e605dc01a806d0012001c00985a1003a003c4f481bb17ce093c6338095124e024c47a8add009901b62d0817702e606ec5f38be507e62f1a01ac59f17ce001c0dd87bd11c6))) (q (ReplayFast.packedGroup 6 0x15dc41b873711de181c0f3814d0e550a8e41781570fb103ee07d8be882a712fc680815282671e2430084ad1216340c09942a19c9e37fc6be8c191c6e185a05ac0010c3e37fc5ed8c231afa39e471b80b4853f0ce41b541678bce0bc402f80410d02059a14dcbdb0c12278c3e68a96853335f45ed8e4f174634a467c429782ae20bc2bb42958b3a04d2148c82d16ca141c12a858a84cb2f9c2ae83f312ea308413240098d6600220a1cbe70ffe2fe40a18c8880cb020c032428b95c61e2c3a8413382661d52143c8730ff60fa213ec1bb04a2162c04941ed95ea2edc34187dd03da1e9c399860304fa2b4a13ac8670f362edc56e82750e35013e02786c2848f1a1c342897f048d07b63418af5176e1f740f688eb04850a162088b87109e2bd43988bb70b3a0fec2558be516d21c546718bd70f4e0a7c0a7889d0a310a06301827d8e862a7a13dcd6d05b509e633e8204808f0f242658589008d09d65db86870d0a1332138c03f046a05ac0b7834e84db27fc56e8b3e83072b7458482e90ad105164ed8b5080e31c744398af50dee2e2c37a807104060d841508b7f12c60f6c404405190e6051401a871d15f618243bd8c79002209743b38725105a307c35a805082db05b4111417d9c9e37fc6f68259183219da01cc25103762f8c5b48927028a00d438e87bf1a06326447f878b0f0e20b44558b0f16ea1eaa007c92713b62314007801100721d3202dcbe317ca3f4c65f8b6916261c0c0bd82d9032e064c7fb8803119a28a41b7817c800f3c5c4028fe717ce07cc50f8a0916261c0c0bd82d9032e064c003805b030508ee20883f3197e2f9200ccfd517ca2a6400c40cb8106032a0a9cbe7160223144ed823b0376167408482950de6258c66c89831622053c32b815317b6094446587b3072222740c08af084d30954681415d8c122bec5f38be515ba1c7412a84ad0c26216c2ba876f029a2c7444f815d118e24dc416425b9fca27cc52b87db10961aea126c6f91945076e0008ded04ee33cc30f8dff061e17ba09dc0410261030e0618afb17c600d40a2871d0022276c493813b04aa340c0ed87b5041615943f6835b0c21076e430871d00b20a9c3f587ed15b2312209dcbe30022276c49389670f6a082c2b28b750c7a0d6c1b88813139a1fc409d412595f6238c01a81450e3a00444ed89271716003c37b87a31206049412d81da83732fb434b41ab8db229a2068c0d119f105d67a88cff034605d40d541a39ea233fc4028f5117c61f0c0d1824d037109964ba830c84c32fa42038aee84bf2fa40dd835682732f6c4f18c3c804b201409c87c30049097643982aa820b2f9c082810d09c211e2101c71d15ea080a0c6cfd517ca267c4d5818c84b72184210418597b6277c5b2865108ca0e6c4cd81851342106421c877f0de622420f9cba303e6088a12cc9a71bfe37b430f8c19173505b66be8bdb0c3e05b2118cf170cee201400d41738c3e05663ba8f170c2e344c5608a9917f613b4559407d91fa187c16f404597c61a241ad8648803f3c5c61d8172803701145d1801f003601f2089cf03046102d67278c57016a0562066cbc3019902467a880451ede0242066ca990226033212bc4ab0f65002e159800a83b328241ec81d881233d44048424f93ba1eea125c2db1721091e5c38cee828305045f142439a2220f2120c3c7150108f61e385208477276c64341739e2e05cc78188048247150c46289db11c62bcc19c8ccb140a048c4e08a20846f0b645dc828a8463187c05a422d87e6336a091c1230f6d02f657a89ff017908ae16583a08447173c67c41a59fca0692104cbe516d210c20dfcbe513fe1ca2054cc37162606fc38180a9039107767a880451ede068c50480910441006640287c31412088458989bb03ba3dbc0bd8ba305b200640cb8499032502461048103012102a67bd8f7d070a05ec4d782d914ea02a2022cf17008908865f28fd5037d087e30484ad17a21df2104cf5117c626ec62680919e2e02420dfc1bf03ba05ec16c81970326001c20b8fe50fc5080e2dd8c63055108065b4846306b507ce00f801b1999076e0ed85dc83db21b439b871a83d326ec2e78cf91edd00965048b130e0605ec16c81970326001c35280250fc507967c88a091ece05e20f0c25510da1daa0accf0302b1076618e804883071a64307417996263dbc0c989bb02f21f8c16c8ff9030507560bc818305b1067e7fc819e836b38dc3f041b3993a172c0d241ad95822fec3e182ff0dfe05ec16c819703262c4c50483171f223dbc5db8ba31cf21e7a0c6cbfb034901867b786ff062e0182024c703009101360c68bfb0f86282418e858317463dbc4dd83d90e0605ec02682d883430b643e18a09034106ae2e58a09035501360cb8193009a001a0d5cb13038206740c9825c834b1bfc3e1817b14120b640d0cb130153064c0cb409d9ede06ac5048b13015205ec16c81970326001c368809d0fc501fe279825300fd001e7ff8006833f3ffc2e3419d9ffa06720c9cffd000d06367868c5a83074014229417ba00a06820bcd0050a8905de62a81a482eb11740d241738daa1b8a0b2cbaf0bd505662e88f5c80cb01945ec4155881e3472084c10917cd03c627f80f080a7014c5ee414b8776346202ac05517d103b6076851a8237167408d41478b3e0eca006c00d17d1016602c8bdc81cb) (q (ReplayFast.packedGroup 6 0x3341a3860d17ce04cc06480111f223d443108f670bf63f9c78b8dff1bda09dc679800b0566187c0dd80fd17b635fc44982511832340c0b2881b1ada039471b8b5511fe31941f185c900ca267c18381d3003e013410880ea81d32f947ea81b5027a0d1c0748bdb1afe224c0a2cc1917ce105c7a886210bf63f9c005861f1c6e1364632830703a632742e586ff02f60b640cb8193162628243e18a991ada1722074c0010e3a2bec63c88730c1227a43b7885b0afe03a43928b8916ea1fc4327800910ae2d9c308413d97ce08ec01140fd8c120a1c3b740cd95f604cc5f38be90476008e0dd83808023000457d823b0e3a31e4028801117b6307c07e80cd06860e3c061821508d6008c14e411d924e2da40488bbc8193000438e8afb18f20ce42c0823b019a03245f28b170f722f82064c0010e3a2bec63c8339019a0edc56e80c916d20edc19c8a0f0b02000438e8afb18f221cc30480e90afe307c31e8813032229040de83630a5d03265ed80c90f722f82064c0cd074a283c297865d06ce1ed4064895101b6340c5aa40cd828a004465e85610416047460f403397ce04cc5f48be3013100960008ded04ee33cc6ff80811c9e2fa40998fe717ce002c30f8f67006635fc60c82df060e074c04c8be31ea217cc64e80cd11c63e445f08f03027a2fa40668f0317c2238c7c882cd000237b413b8cf31bfe0204005861f006635fc60c82df060e074c7b38be7026602645f185f31ea232740dd8bdb04a2340c449855d1e2e1c7456e86df025a0d646b682db0346282418e80251fa60fcc62c866e804b3f9c78b8024827b2f947ea84170b961bfc71b817b02b20682066c0011bda09dc6798dff0102002c30f80331afe306416f830703a63d9c5f3813317d202645f185f31ea232742ae81bb04022f6c1288d0311263f9c57d823b0cde176c0668be51faa105c71b813d17ce3f9c0998e4f17d206ec2ae8f67006635fc5ed889304a2340c0008ded04ee33cc6ff80810c3e306416f809917c60804005830703a617cc7a88c9d15f608ec33785db019a2f9471b84171faa3c5c5f08f0302b21f0c17f86ff02f608dc0cb819316260c5c7b78d6d05b6038a09ecf910169038e40280d1974613b406840cd97c617cc7a8800115f61c7430f8ded1bfe2b7436f881b197e2ef4096804106de18340488f911ada0b6c54c87c314120c7402d841b087a28b4519872f0c7a082c17688b90cbd02465f1836f136a0dc42b7863d119d006e6f6827719e637fc040800b0c3e306416f830703a632742e586ff1c9e096478b8e79019a05f471b87c3100a006c504817880672fa45f38133000237b413b8cf31bfe00cc7c8809902be2fa45f3855d03760004099809917c608042f98f5100663e447b38ded04ee33cc6ff80811c9e3f9c38e861f15ba1b7c0d782cd11ce159c2c683a317c23c0c1a38293012227a438e825101c6340c4f781df025a05341b7885b0d421a54049820b11de3322048cd7d000e30646b683f3082e106c03e866f1c6e327462c843d02e6010409e87c3147212ec61181d91cf2053c16d8090835f2b745f48be70aba06ec000813301322f8c10080331f2218247f38afb1bda09dc679871d1bfe08ec32187df197e2ef42ed88b9184601743b7836f041607dc31e8f030e5e0dc414981eb03ae06bc5198859109e232c7e98be30be63d447b3808115f63c5c30f8ded1afa30646b682df00fa0b6c64e81a30b96282402d41af8dbe2b7438e8753104e10620afcbe51faa044e5f38e37082e2f8c2f98f5101023f9c005861f061e02d67278f6705be0c1c0e98c9d0b961bfc0bd82d9032e064c5898a090f862f847818158800f3f4c5f1869b0dbe27a43048afb000e39e4427886d038e1a7439b8a0d05460d42003cf511ece2f8c2f980011bda09dc6798f171bfe02041498d7d183201f464e85cb1ada393c12c8fe70c3e076c0668805000e0a642e28c2701390176073805c81332bec6748581047500ce5f48be70aba06ec0998fe715f61c7447181af17a6260411d858f118e33a4337834707320e245f0809900020a3c5f08f0305262f8c2f98f5111c63d9c0dd8ded04ee33cc6ff808115f63c5c38e861f15ba1b7c5de8bcf136a35b473c830f178601f42f78c9d100a068c05a86df15ba2f8c0dd871d04a21efc6818c99006629bc41640b5853602d40008dff1afa39e47278bdb184638dc08940b5816a095434c8d03062e00cc1ac831d18b2016a04ccbe509260f8446d83750132288a09cc0011bda09dc6798dff0102187c6be8c1905be2f8c2f98f511ece3c5c73c817d100a068c5048b13032607547fc81390fc50546309808d84d204b201ecbe1007a0234176414f9afa393c30f8ded1bfe309c6b68426826705fc0c08be7026504e64dd8f6f054207ca099cbe903762d6208ec80f02be19aa084cbdb0c1204e44db87cc81eb2f6c4498d7f1c6e1722070c2d5037608d42d18171045e094c122833902a20f2c07d80f481bf2f8408e8be50dbe000413381bb067203ec2d1825f1602213c38c82c9012e05444f581e70062231406f83d714fa04cc0848963029e104420984bf181223cc31186c3006e1594119860b01c2019c294890707c225320a7cd01127a30245018723029e18ba0f3c71917b62c9434188e511be271459741418e3221b4595410797c6041c31e81610282) (ReplayFast.packedGroup 6 0x2f8419c83b7012e08ac6848be501a6015200fcbe10b0217345ed803106720edc57d801f0b0217345ed8031118a2bec1db8339141e2414305838709de115436180df02a62f9200fc0990de22f9402a812304550046300805d120d001e5f4802d000e070c0e288d517c1001e5f0801100022f9c5f48007004e00ac57d802d059a08ec5f280c31f223f545f18f670e3a31e46ff8ded04ee33cc15985db036a03f45ed8d7f11260512008c0011bfe37b413b8cf30566187c01380070e3a00441128d6d061e059457d8c7917c63c0c149802b005a0b345de8be917ce08ec7a886211ece17ec7f38f170aba18ec2ed80ef08ae03f421f80e501ea23fc7e98c65092e007c4cf88cd035900b65f481bb004e2f8c000800717d22f9c0168be507e6030c5f0803387e6000438e8afb18f20dbc1dd8b1507460d1c4f58a870f6213244c4878f041622fc2b2863d06b600f4335402d80220894000871d15f6001c63c802717c62fa45f38be1077600b456e871d08220fcc645402d805a2c541d1834713d62a1c019402b97ce2fa40138007002200aa01ec7f10fda2d245bf403391fe082a016c001018500ae2038be300021c7457d8c790376157410085db01fa2f6c3d9879b1026082c543802517c1009e5f48be701322f9c12f400797c22f9c0008be9006602645f181bb15f600f4166823b0bb637fc2ae82010022001c3d9809b04a23d447f383bb0c76115c0a48523123e2fc404a806f009a001445c8093040e0d7432189eb004e00ac01680690c161f7c0658882809b0b3471b85f3044a37b413b8cf31bfe020457d800b0e3a187c0268bbd0d36210c029404d97ca3f5420b852d00ee02d201ec0011bfe2f9c5f4803301322f8c2ae81bb0022001c3d9809b1c6e302c11982390be63d447b382251bda09dc67980811c9e3f9c01e88e311ce23842b3858d1f220e8c5f08f03068e27ac1eb83cd15b6120c0328fd502e601f40d9403d97c20eec01e89eb13b60e8a01ecf0317ce00445f48033000e000457d823b0376089404c8be30aba08043d983bb00e62f9420b8fd50bb638dc4498f671bda09dc6798dff1fce013456d8e3717c617cc7a880011bda09dc6798dff0102393c57d8f170e3a187c42187a50f4e210441b8acd0c26290c1b7803d1afe306430b817300fa02843e182ff0dfe05ec16c819703262c4c18b8f6f1ada03fc071404d81462b6c5f185f31ea200046f6827719e637fc0408e4f1e2e187c5db804d1ada2b846bf82db05be01f440281a3003e0bfc37f817b05b2065c0c98b13062e03447b740a39f22044a04dcded061d01964e9806480e72bec38e86df197e2ef45e7869b141a20ec42183a304f205844f589f6800f2fa45f3855d037600cc04c8be3040200445ed807311c6239c7c88be11e06026c1f9800717c9026e000871d00222fa45ed84510c262f9c019809917c601cc6f6827719e637fc040861f1afa306416f8f171e062b044718f9111c2239c16685f31ece3d44005830703a632744f486090aba06ec10082251fce19bc04d8f0317c22f6c38e8add0dbe06c4003409b97ca3f5420b85cb0dfe063409c8737107101ce0008be701322f8c38e8bdb08a2184c1b7885b029a27a4304855d037608041128afb0476190c2bf85db118e085c0ab8109105e119c1358be100e618ec22b86e1052d01ce05581bb0002118458a80b709f6140427e80a3066607fc04d83dd03c602e405d807303f900ce0088be9037608945f3855d080e097c5f185db00660b3447188e711c2159c55e83a317c227ac0648c0b0f66027c11c823300ca2f944d684b901a903260198be11e060a4c166856711c60e8c4f58f9115522af447088e717ce2fa4203855d037619bc0008011044a097c5f185f306b63d447b38ded04ee33cc6ff80811c9e3f9c78b861f17b635f422886091832096403e8c9d01922f8438e86df06b2316414b893481932f947ea8417008e26b425c85cb1c6e341c37f817309b6139c3e1810d14122c4c0ce85a7032e067c3f189bb1ede08c473c8737107235b44cf824a80cb1cdc36f8053090e09f439e4033806601941648be080cb09440088be90f662f9c0dd838706860d14203855d0cde01945f0800117ce2fa400881bb044a097c5f1871d15ba1b7c096836f1036010434d84070bb615741ad8afb004a31640648be7080e15740dd8737106e083430383750afe24140a48107073d032602984871172073c48286070ad101965f289ad17c200445f48c0b046608e45f3826304a21ecc20381bb04be2f8c2ed855d06b60eec01284b91a0e136c6568cf50e5a0f345db8065079a0eec1288be300021c743d287a7108220dc309836f007a2a0c14e87c70c1622fc4fa8749065a2c6a032c04d053a182c4fa832d11b6179c21d81b6809b1a0c3ee403d8c12220425b813b180100ce5f38be9080e06ec0008011044a097c5f185db0aba0d6c57d871d17b6114430489e90c86242442d87f90afe04fc4638be1029a085c0ab846f07760b242338045093a017c098803d0082147445b402593d6276c3eb401180021c7457d802518f22fa45f3803300220b3447188e711c2159c2c683a316fe0d1c4f587b5150e159410581bb0402204a008cbe702662fa401280330192000438e8afb18f23d9c6ff8ded04ee33cc15980111f2203a401980010e3a2bec0128c7917d2)))) (q (q (ReplayFast.packedGroup 6 0x3f4c7a88f6717c617cc7818293000237b413b8cf31bfe020430f82df11fa32742e58be70aba3f9c38e8e790bde2bec18c831319fe08ec23387c3029a28244f8805a805b2c1422d807a8057173c67c87c305fe0182014cbe70aba0fcc07789ad17c20afc1dd85f711b62f1c4a28475084610ac1dc402797c20afc38e841b087a316400c83b9008228e43b2401d95f60c641898783160d006e5f38be90016026200ccbe1098a324a00acbe7080e15740dd82d5076213a403f871d17c21f5c27780ef068a0d0c14a88f317ca0894683801115ba1b7c2948359015e2fe44a283110a2500461198b4e8017001c5f4801117d2002c5f3825e80172f8c5f3855d0376101c1ad89db000e13a416a807f00021c745f083bb002a2f841dd81bb05aa2f9c097832502fe06040058b3c802b2f9456e86df070e0d141a1838f11e60894257812d097a0dbc00a8be7080e06ec2ed855d15f61824228815d07d205342c58c7f113d00565ed804b077a09442f08c7d028608cc053820680232f845f384070aba13a43eb831b06261b0c23381490af1002e5f3812f071e0c4c0e884a5011e04d2003cbe903762fa400388c500022bec38e802717c6002c63c86f5171604941b78015002227ac00c83470bbe2f8200cc0010e3a001c57d88c5004e2f8c00586f5171631e41b788d3130e082c32c80f10c0e03043fa401591ce14841aa8659130d00464828b530f69002e0038be9004e2f8c4628f671e2e00046f6827719e61c746ff808100160b3447185670b1a3e445f08f0307460d1c14989eb002a00740238011002a002c47182cd0ace0e8c4f58be90b1a0d1c7818be11f22009c5f185f31ea2001c4628f6700022bec38e8b7300320404309884b0c0228dc12a8a51143a241c0ca8ff700ba246456e8adf1faa293c42e8d7f003500660038b850aca009c0058015003a238c1668567074627ac5f08f0305262fa42c683471f22239c0008ded04ee33cc6ff808117c617cc7a888c51ece2bec78b871d0c3e0dbc1cb809500322f8c1b78397012a2e145b98565118a2bec38e86090ece24dc32b821f120e1614105859317de1e2c0fd81cb0f5a25cc5b081eb09a500665ed8d7f04a2019c60c819511ba0b7c03e8ac1193a2fec3e18a09063a00a40008ded04ee33cc6ff80810c3e306416f82511a063c0c4718f910be618f4326815b0a4228643698e7902fa15dc1008b69003100a610580051686182c483877d13ae2d8c2c9891503961e1c0fd88db16c2134c0f583750a4635b405e816900310046512898d0fb60dbc4c98991132a00444cf874d1096180451b8add15be2a9436682551faa293c42e858b17b635fc73c87650ab615743968bc302fa12447f2817480333f9400c401d91c60b342b383a313d62fa42c683471e062f847c88be30be63d4400388c51ece000457d871d17ca3f4c4ff8add0a2a1b7c5b480110c6e26341cb8a5114a6096c4f888e9126e19346bf85211432006a00ac00b11c60b342b383a313d62fa42c68343068a0d1c5f088e111ce001c0138be3118a2aa455e88f3044a0044344801507f612e44d688e3059a159c1d1858d068a0d0c47984af016e27ac1a38be300020e5c00e88e111ce2bec22886090cae092200ecbdb013e1ecc31187d5143202b429085e70c72017c022401591e6231438e8be50dbe2da400a893717b601943d9401195f60dbc4c9801080172f84781802717c617cc7b38f51000237b413b8cf31bfe0204005861f000e17346bf8c1905be0c1c0e98c9d0056276c7c8871d15f600946848fd50b962f944628bdb04a2021478b8ac1005200740738d27109615245fd8a5f034900760008ded04ee33cc6ff80810c3e001c2e68d7f18320b7c78b8be9004e00ac01289db13d6177c1a3871d15f634241dd83a30c7600745f185f31ece3d44005830703a632747c88fd50b962f6c1288893118a0dbc4c380950a463f9400c8d6d05b500a60008ded04ee33cc6ff80810c3e001c2e68d7f18320b7c78b8ac117d2009c015802513b627ac2ef83470e3a2bec6848be507760e8c31d801d17c617cc7b38f5100160c1c0e98c9d1f223f542e5804713ce27647278259159e2b242db8adf16ba00a4693861317f620ec73c817d1c6e126c0ee4029880a26b45ed82510be623147b3836f130e02544b880290a4603e424c8fe5055e06b42c5855b065d00765f185f31ea238dc781861f1bfe37b42e68d7f1832393c30b8b731ece09dc679808100160b7c18381d3193a276c7c8871d15f634247ea85cb13ce276412c8f1702e60074504822113763dbc1188e79005a296c5238fe51fee02d2016cb190e3a2bec6848acf159216dc3d6883b16ba10943098ab3143a0062015cbe1004e2f8c57d8007118a04841b789050c0e2fa438e802b0776009c5f18afb000e2314090836f120a182c2e68bdb04a22fa416486c3005a2bec4628121120a17345ed806b124e1f1c2b28781071e14b41428256805b2a6c277809f06ee0f5c1a381a70cea1edc4c58689194602540338353094e01d42598814805734245f2802b0e3a2bec6848be5118a2414303860b024217345ed856519960d1c4c5809500ce1e045a1840b07160014144820b0c9a13fc22f85e680571edc1a38355156e1bcc06c402797d2001c4628afb0e3a0edc19c8581141e2414303801f0dea2e2c3db896306aa) (q (ReplayFast.packedGroup 6 0xdbc4c9899710ba187408785f9048500ae5f18927120500665f480010e3a002c57a80171a122f9400383251faa00345f189270be63d4478182931bda09dc6798dff0102393c7b3861f1cf22f0c47e8c9d00322f6c6bf83bd112630640be8e370c2e33fc3e182ff0056000438e800b15ea005c6848fd5000e00345f185f31ece3d4478182931bda09dc6798dff010239e45e188fd193a00646bf817d19fe1f0c17f861f1c9e38dc60c861717ca0c941de8693005a296c52c8fe50dfe05ec16c819703262c4c18b8f6f04462c0c42581f8805b000438e800b15ea005c6848fd5000e00345f185f31ece3d447818be1052637b413b8cf31bfe020473c8bc311fa327400c8d7f02fa33fc3e182ff0c3e393c5ed8e371832185c4498be5064a0afc22f807b03ea2c0c1118f6f062e08840e486971ada0ad2015c02b003607d40168b030aba088c7f28f6f037202a2016cbe517c20afc5f48b2100ce025449e402b924e0dbc48140279f22304c58a89e5151e035c1d18be31ea20d1c1a2834317b635f44f585f318320b7c47e8c9d003a34245f28fd5008e172c01580010e3a2bd468485f313d63d9c2b28c95126e009c34e8bbf005a296430d84fe805b1a7450c8af51762205c5408281109100ae3f981411cf21d94013817d0922157467f8fe51c6e1f0c37f816d03c9009e7818be1052600046f6827719e637fc040861f18320b7c47e8c9d1faa172c5f48be5008e0afc1dd81bb1cf21d940be849119fe1f0c50481c102f60b640cb819316260c1418c83131fca236c3cb823b08e605245e3401d8376000438e88f308a200441b08801192a24dc10483fb0962093200dc10101ce2f8415f83bb00f60c7c521801b0e7100665f481bb0eca2f84000871d00162bd400b8d0917ca011c003800d17c600d449382bf0776277c013856516e62e1400c825100560e5c1b7899313220d84527811f005a16da00cc0010e3a002c57a80171a123f54003800d17c617cc7b38f511e062f841498ded04ee33cc6ff80811cf22f0c47e8c9d1afa05f467f87c305fe2fa40dd876517ca011c1928035124e0afc727861f0aca2dcc5c2801d082229644d6835b0a0e33b43c4878b08322c3c0fc86bf0436017c00c8c191cf23c0c03f8fe51c6e185c58182231ede02a434b8d6d05690076000871d15ea34245f281bb19960d145c28b730aca2f8c4938b7d13be00d45f083bb159216dc22f89b5139200741b7803106b631a4201864b006e31ba018cbe306de2f84018856f0426017c4ab837480632f8c4938b7d13be082c1b78817140215bc09b8798804f277c4938af50e3a061c40087890a0e1bcc0138a1714ba26f4058402793be249c40087890a0e1bcc1b088651a122f945f085b708be17745008026805b2964283402b8d421a7c2c589d6803b040415282910871005e003800b001a2f8c5f083bb17d206ec57a8057002e0a145db871517ca011c4d6801d00022edc1278be10e3a2bd456a8a19006a249c15f83bb13be2df434e8683177e05044e589930aca2dcc4e6846519a6162c52c82450bee059a00ecbdb077a013c00e8a7e802f001c5f48057001600345f18035124e2f8415f83bb0376000457a871d0eca00ac5ed89df16fa004c5f2804709720fec4d685f711b61ce42f380410506005c400810106c21e2425d8b0b0a0e2a8c47986f3041e059a00ec0ed02fe049a00bc28307f60afc5b98b851996328c1a2837508760074479801709ba053437c850704361062009c71d13fe2b7436f8b69002602341b0400d97d22bd419c802d08aa00345f289c113fe02fa006cbe107760afc5f4833907560f441e58b290376000457a871d08aa17941ab80fb17ca27fc56e80bf17522edc5cf8765001a1594535818504aa08a4681823906b21bea016cbe107760afc5f4833907560f441e58b2917b606ec0008af50e3a34242c781ed17ca15543b2828d008e006600c8bf2801b003459b84370d2100ae027852514fd009e5f089df16fa059c4008c75020202c4148839a803b23cc1fe400b80160b340038be700fe000438e8be107762fa40dd855d004e2adc023834500521d944718557074600745ed402797d22f841dd800b059a001c38e8be515ba1b7c01388e30015009e7c88c13002a2c542ab83a317c60d1c5ed8d7d13d62da40368d6d004e213c6468a390d3a21b408c8569040a1cdc64283c10eae0a8a013cfd317c617cc7b38f511e060a4c0008ded04ee33cc6ff80810c3e306416f88fd193a172c7278be51fce2f9c73c81db11f233fc49b809d0f86088c504842716260b1c024401d97ce007418288db07e9006e02084ba80172f9c5f4855d0376002c003807f000237b413b8cf31bfe0204727871d0c3e2f841dd82bf00362f8c7a880311966011c1f989ad020a03bc71b8775004e3f5401481f10eca319401e8f670be63c0c5f0829311fa32740f88be71c6e32cc20b82bf077615747f38bb7005607bc132802d164100ae2f98e4f1ece35f46b682db0a9e33fc015403d93ca0e8c00e8bda80632fa45f3855d0376006c5f1820117c2001c15f83bb001600046f68dff0e3a2f9456e86df0062006c5f28be90376002c00086df15ba2f8c38e8afb02a20472018cf9113ca1de41d18bdb1afa0d1c4f58c190062213c646886d007a104411d8c41190a1d7c42182a2807b2f6c38e801c8063) (ReplayFast.packedGroup 6 0x71c120803f0696063c0c48be7021608040068be117b627a41668be3098204c42bd89931059003600688330f9d003639887450b59001e000800b0e622fa457d8005046a001c10c8a8517b6302c360816b02de00344948be0801b05ac2c6873115f608d45db89c3159a290c5f28be1077600fc31d8618800f00042c6800b000a08d45f4800f000e2f8c00680138e622bec0dd8c0b045e2f6c12a8609160e27a432185cd0d3a22040598157117e2f9c4178841106228d42ae818904021f62006c00502de05ac0078be912522f82003cbe10002002c2c683b7141e004c002823517d2001c3dc800d0bc1001e3988afb17b6001c583864304de19fc62e867b031e1002009cbe90f5e001411a816b02c62f82007c58d0002002c3988be915f6001411a8b251816003c2c6800b0e622bec5db800502e22ef45f2802f043a05bc0b58be313b6004c4628121120a01ac49387c719960e3c3c0401397ce2f1a007c00b00021cc42c68afb164a2fa4002823518162edc3988afb02e208740178bbd17ca2c5a006c5df01b62572005cbe9000200145fe81bb143621145ed871d0ba60dd40f0858d06ea2f6c57d89e90b9a02cc5f38bc7005e2f844e4814a800f2f6c43680b2800b00140038be107762fa4000871d0556002c5f2825503761fbc68185f500b2020c14f8be2801700140038001172a1c7412e8be917b61e1464c87be800f2fa40dd80050432000438e8be1000e2bd41018c910b7609543058d03007622d41538be51486002c15f800e80170004002871d17d206ec0038c9104aa340c5ad8041054e290c45a8fd517ca3c0c1498ded04ee33cc6ff80810c3e080c6bf8c1905be23f410c8af50b76182c01d8bff1ece393c5ed8893020603cc24f8f17003e2b045f18f5117f617cc0bb87c305fe003478b8be50432080c38e8c9104aa2bd42dd860b00762ffc7b38d7f04b22f841dd8f0317d206ec0108dff0aba0fcc2f88e37135a19bc1a283430f2a002c559880517463dbc18b822113763e444718399180a15cc39c400d9fca1bfc0098be107760b240128aa9001a1ce2009c17b05b2065c0c98b13062e3dbc5d1827b1009003e03d8b20801b15cc3d1400797c20eec5f481bb000a086438e8be7001a0afc03f800f002a001c023884f148600a45ad823300821862007cbe90376001400087850e3a2f9456e88b5191a326468188cb04aa1dec5ed400d97d22f9c2ae8fe717c20eec0dd80011bda09dc6798dff0102393c00286d90f0a008410c810301e61c7478b8afb095a340c45a82a716b62f947ea8a4315b22b7c020822d135617c41f98be31ea23d9c1a38345068638dc4d6866f0be61dd4632800b001a27a4283800f029a10ac5f88273177615cc484400f95f61dec4f4850710ca21ec0a6858b0bba31fc135400d9e062f8414988fd193a00840818d7f0f2a2acc4028cff0f860bfc37f817b05b2065c0c98b1314120c5c7c88f6f071e2e8c36486fc80170fcc5f08047077606ec10c82c911e602945bd83ed147e004421d8a8519ea06dc5ed83cd0d92010a003cbe1057e0eec10c871d03560a9c020885916461ce2002c00b000a2e2c00380010e3a2f841dd82bf001a2f8c5f480130016001c0028be1001a2f8c000871d001d004e4f2877907462f6c1a389eb10e62c7c3f987d2801b0004006807117d2051c5ed400d98262fa2002c00b00262f8c002800717c227945f482bf162a0d1c1dd83a313d62f9c00681bb006500365ed865b10e60eec5f1871d17ca2b7436f8b6918e20dbc264898903522e245ba820b0f1e307c31e8cf70d6e2904063804106b20a2c1c9400580262f8c0058be9000e005c0068be1008e2f9c1f98bdb057e01fc0dd855d19660ef40148251002a0d6c590823301f2340c3cd8005003617640cc400d802e2f6c009800b17d200345f282750071005e0098be300160004028401597c2011c5f3807f0eca00a2009c00700262f9c5f4885117c2002c1db8007057e2fa45948bdb10e6033c006818317c9004e6098be8801b2f9c5f08007001609845f18be9080e0b5438e801503761574011892706b60d141a188f3052a08944508be509861b7436f806d025a045c04888a3181a218c01c80ce80172fa40dd800b000237b413b8cf31bfe02047278f67000e187c5f08f0307760afc14980171f22304c58a89e5151e035c1d18be31ea20d1c1a2834317b635f44f585f31832007416f88fd193a00640038be9002e304c5f185f31ece2f8400089e500160afc58a8343068a0d1c5ed83bb151e035c1d189eb003a00340dd8c95126e004c013869d0479009e7c88be918263d447818be1052600046f6827719e637fc040861f13ca35f460c82df11fa32747ea85cb17ca011c2b28bdb07760afc1d180d7151e06ec73c876502fa124467f87c3141207040bd82d9032e064c5898609060a0c641898fe5143a275c46d83f30f2e2c2c031837680331fcc40081410026000c73c8be51faa05f400d85cb19fe07d471b87c30c2e282458181e90441005e471800d97c23c0c1498007057e0eec5f481bb0002002c57a8ded04ee33cc6ff80811c9e3d9c38e861f004e2f8400382bf17d200040058af50e3a00345f18035002e34245f2801903da091c64f8cd7176e2f6c1de8a4315b2093c03d8b210056249c2b28b73192a29640338425012a0df4044402b8056))) (q (ReplayFast.packedGroup 5 0xd0c1a2823517be2f6c34e800317ca099c00583a313d600fc085800d0e620d845f18be516d220041b78c95026224dc52181be8027062c305878c8017338c5f24003800a08d45f48007000632cc0054003800a08d45f083bb17d2003c19c8be3007e001c5f3811b00120afc0dd855d04020d0c1a28bdf17b61a744b78011068e0034000873117ca004c1d180d70006005408180f307462f945f08be70aba08d45ef8bdb12de10446558569041a180c1bb81b70aea05244a38b0508ce1a3c17d8d2e802b2f940028235000e2fa4004800f068e0ce41a2834312de2f7c0dd801117ce2f8c2ae820117c20eec01f811b00260afc1d180d70006207c00a400397ce2f842ae8bdb002e000c3e0895d103e1af408881150116021a00bcbe1057e2f9c5f1836f018a017c45582f504160c0c18082fb042e0554538833480272f943988bb71799003e003800f0ef20eec5f0400f800a2fa4007823f00260024003800117c20eec01f82bf0ca60eac39c8bdb07960f4419181bb0be2155407b817103d9003e0098af50012003c5f18731000e001411a8be517c227fc63b826716d20eec01f865319ca042c5ed8bc1124e0374341869d00be04c410287990cca0dbc095812880272fa40038005046a004c659800a80272f945f3800f17c62fa40dd855d040200240068731000e001411a8be1077600fc15f86530236042c00980230822207c00a401397ce2f8c00984110045002e5f08abb0015003e0078af50012001c5f48c13176e1cc40028be10d5600fc15f8be513fe33944a6832301c202f2007cbe7000e2fa4609885117ca15740dd800517c2046c4718be9000e00246098bb71a422cca006cbe9000e0014004886d17b6223c11a8c0b02d629fc5f04009800a2fa40048007046a06ec5a58765156e08fc5f083bb007e0afc63a87388013003c5f48005046a06ec5fe8845154e174c1148b4b04aa00245f48005001a001a004cbdb00022fa438e8be516d2001c002823517c20eec01f82bf12522d340858927002e2f9c57a80dd188a27fc6728ad7198a04c4004836f12da09fa00bcbe10776001c15f8005046a00fc0858be903761c745f28b69004610443848079002600565f08219066a2e64178805f1486066a009caed124e2f6c5b480091426271c4d98371039a17f460b847e8013249c5ed8b69175226d44e48b9f0122073432285fd132a002423f400f97d2001c0028be3001b304c11a822717c21aac1388be504da2f9a005cbe1077600fc15f8b26800f00145f4800706860d144b7833917c60d1c000800b0e622bec11a81bb17be004c1178bdb0ace23844738255095a18245838be10e6e) (q (ReplayFast.packedGroup 2 0x8d41a1834512de06ec1178253002200340008731000e2f841dd803f057e002c11f8739099e17dc5e089ad080a107c0098512801700040018af5000a2fa40078343046a0d145ef8bdb06722f8c004873117ca27fc1338b690016338433288a91501002e1dd8007057e0004002800917d2003c1a3833917c6) (ReplayFast.packedGroup 0 0x5ee8bd90002167c5f4400197d2003c0048003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40800008090000000a0001000000000000000084000000890000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40800008090000000a0001000000000000000084000000890000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40800008090000000a0001000000000000000084000000890000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 55, 59, 86, 91, 156, 173, 175, 204, 207, 215, 235, 242] 0x40800008090000000a0001000000000000000084000000890000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)

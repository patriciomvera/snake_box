import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4b88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c436869) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1161a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2644a893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x103175) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x72064)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc3d802fe)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da374688cd)) (.fork (leaf 0xde1b43584b) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2d452825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239471865)) (.fork (leaf 0x14224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xcb58f240)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11b806)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822e45a839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc758730c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3346284d)) (.fork (leaf 0xde1ac2582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2444688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1d239c64869)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc05792f0)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239452865)) (.fork (leaf 0x1a22c448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ea3cc728e3)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xcf597242)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 4 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219c32829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xba15426845)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e234467851)) (.fork (leaf 0xf61d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22a453889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb5563234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc54839) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc33857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11d80a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2544681d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xcd593242)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762bc568ab) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de37c678c7)) (.fork (leaf 0x10616d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x19e27c4780f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1da394668c5)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xea15422815) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x120890)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12689c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x110619268))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11e88c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2bc53827) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x104a07) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x140850))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd159b244)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234467851)) (.fork (leaf 0xf61dc3a873) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1101f7)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb4561234)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6394718c3)) (.fork (leaf 0x11218d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61b435863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b45588b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xbd5732e4)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10f1a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744681d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x121812)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c63867)) (.fork (leaf 0x16a2744a815) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb8569236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x14620c11803)) (.fork (leaf 0x15e29c4782f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc8589310)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344678cd)) (.fork (leaf 0xde19c2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12e25449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3585b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x15a29416825)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x122894)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xe21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2744c895) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb6565234)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc4782f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61bc35863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846e8a1)) (.fork (leaf 0x15623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e29c4b837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea35462855)) (.fork (leaf 0xf21d439855) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbf57723a)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ca38c52865)) (.fork (leaf 0x16228448889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1d239c728e3)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xce595242)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x125643274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1161e3)) (.fork (leaf 0x11318f) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17626c4581b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xca58d240)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x1622b45282d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239464869)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc357f23c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c437869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a626c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43d86d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4d88f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd1d9c336)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433865) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646a859)) (.fork (leaf 0x1021f43683d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2e45a895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234467891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a804)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14e29451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d639471863)) (.fork (leaf 0x10f18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235c63857)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x79072)) (.fork (leaf 0x17a2b45282d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc4581300)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126645274))) (.fork (.fork (leaf 0xda19431845) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da39471865)) (.fork (leaf 0x16224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2844e895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcbd9031e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb7d68236)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c6584f)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x10c145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744688b) (leaf 0x134838))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc32855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d239c54869)) (.fork (leaf 0x114197) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc0d7a2f2)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da39452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de3ac738e3)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xda19416825)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x122814)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be27c4d897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845)) (.fork (leaf 0x17a2d452895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c48851)) (.fork (leaf 0xf61d439833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622a452889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c63867)) (.fork (leaf 0x16a25449815) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb5d64234)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e2744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d9)) (.fork (leaf 0x13623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc53897) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11d88a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc568a9) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xcdd94242)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1d62bc568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x111195) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f22e45a839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc9d8c240)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45582d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22644b889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc2d7e23c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a625c49883) (leaf 0x138840))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f43d875) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x1408d0))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd1d9c244)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132834))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1722d452895) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x112a23)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb4d62234)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e6394718a3)) (.fork (leaf 0x11318d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b44682d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11f80e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4b837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023f460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xea19431825) (leaf 0xbdd742e6)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea39471865)) (.fork (leaf 0x14224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e434859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x121892)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1141dd)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc31833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x110a1f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb8d6a236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e32c4784f)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1dc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120810)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec35863) (leaf 0x12681c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c48821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13625449883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x102a03) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd0d9a244)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xde19c27847)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2744c895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b42682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c71863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xee1cc33857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d638c658ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758723e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846c8d1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b817) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xbfd782ee)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da3ac728e3)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xced96242)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd219c32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235469895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d2394718a5)) (.fork (leaf 0x12223c46889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c63857)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744d895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x6d05a)) (.fork (leaf 0x17a2b45288d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239454869)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc357f2fc)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43a86d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b448831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd259d338)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b021bbca6d0f462a921bac5cb0afd0dce25984a2867b0cf455f437185ca2c2c173436d9db6102c76e436b9e4e12f47944365907a2d8441d43539e6e06f479c433f91360cfa198c33115610cfe44c819c8303060455a43378e762ae20a3c14702be068a19ac87510ee2b3a198c5ef168217b20acc15903390cbe5318a6f159d0cae40383278fca2192191c3d116160f4a0f0cd3303c234d20c1c11308d2060a17dc86716c22192156c2ad15790be61fd8b1107f90bd60de84ea84cf128c561426184ce09840cd42f183460af43f0886c80fb01f42cb8abc85df2b041e683d5011a101c0cf42df956a044c234817680f301dc03c8a4b15790b7655c8a770e650b6e08983f485b32b0c5258a3485a70c3c185819e82f705ec55a42d18e9a0af2166c86916be21b2164ca4b149e0b8215fc95112a6067215ec87910e6068a15dc53b10f2210215cc37f09510ade2f98ab0856b134424f42a991ca0aa2159cabf06a20cf2156c171116a0aa647481a2854717dc558407980f21c42149c88f112606720b8cabd116205c445a429195620d74147c07701910a2615982b5033d0a1e7ac8f68840f081c6ca4285840e364a141c2071b210a061038d8e84fb081c6c641db83b632aa13dc1db195109ae0ed8ca684cb076c652425d83b6328a08bc1171939096e08b8c9a84b3045c64c4257822e325a12ac117192907b60f68c7e84a707b463e425183da31ea127c1ed18f109360f68c76848f002c63742398416307211ac20b183508ce1058c188463082c60b422d83fa2fea101c20317d5088e1018be8840b08145ee420f840a2f6a0f7cbcd041e07bc5df4219841e2eea10bcaab0cc5084e557855a841b0d4c55f42079b1200046c5417782ee2ad2100c95512ae06720ffcbf317ea07ee2ca8ab6810f16bc0438ab883db31cc0d68c74822f32446498115822a19e408b8ab8822b045455a41dd99022bd464141db993e06c465041cf8bae2aea08fcc6118be30dc5788c388017002c6268c5c8017084c08f820b183e082460882071802080c5f881dd03b607b40fd81ff039e002c7b38f651701002e0058b8e839f073c5ce41ff83fe2e9a0fdc1fb176907b60f68bc483b7076c5ea41dd84022f8a08fc20b041207f41018205186630d46118c1d181a303c6028bfd17d62f7410681ef03ba2ef45df8bb9175a047c5d5420d979a08345e44213841608240fe8c49189630dc61c8211185e30746078bfb17e62ba45fa4211987230dc6108aef1845083e1078ba903522eaa107c1dd175908363048ab28417304c0d78c14841307f41038bfe83fb082410581fd03de07745e78bd117922ef45df8bb9175a04745d5420b840a2f7a104c20317d9081e103820504022f82103c20317dd08165eb800317b1080e5f281ab17cd08060ed81fd17a5076e0f681db178507b60fd81ed176507ee0ff81fb174907fe0ff82011eca3d8c5bf420180162e320ffc1cf173507f60ed81ef1781076e0f681db176107b60fd81ed174507ee0fd81fd1ec63d845be41fd80162e2a0fdc1cf173107be0ed81dd175d076e0f681db174107b60f681ef1ec23d7c5bd41ef80162e220f6c1cf172d07760ed8b9f03ba07b47ae8f5b16ed07b60058b8483bb073c5c941db83b607747af8f5d16f107760058b8683b72e540e7caad1721002e5548b8280130024596800a838f0024595800a837b0024594800a83770024593800a836b002458e800a800f0024583800a800b001456f80068363001456e8006835f001456d80068007001456c80068003000456b8002835b000456a800283570004569800283530004568800283472abc5558aca833f2ab45548ac8833b2aac5578ac683372aa45568ac4832f2a3400541759516002a0b9ca1f001505c63fd800682db1fe4003416b8fea001a0b4c7bf0005059e3dd800282cb1ee4001415f8d1a001a0aec687000d056e341800682b3191c001414b8c8a000a0a4c5c7000d051e2e18006828b16fc00341438b7a001a0a0c5b7000d04f62bc8002824f15d400141258ace001a091c561000d04862af8006823f14a4001411d8a4e000a08dc0070a4a001208cc0070a460012082c0070a420012080c0070a3e001207fc0070a3a001207cc0070a36001207ac0030a320002078c0030a2e0002077c0030a260002076c0030a220002075c0030a1e0002074c5090011039e283800881cb140c00440d38a020022063c4e7001102f62728008817711fc00440b588f60022056c25d0009027e12c8004813b0954002409b84a6001204cc24f0009025e1098000812b080c004409383fa0022048c1270009023e0918004811b0484002408b823e0012044c11d000901c608d800480df03c4000406d81ce0002035c0e5000101a604f800480cb0274002406381360012030c0990009017e04b800480bb0254002405b8126001202cc0910009015e047800480ab0234002405380e20002028c06f0001013e0368000808f01ac000403f80d2000201cc065000900c60318004805f0184002402d80b60012015c059000900a602b8004804f0154002402580a60012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ce0d5808500e51086560840908410856000821f070208522cac1ab00ee01ca2c5c921156500260048aa48afb06ac1ba437780120dda285c6f30332318462f86310c56142c06c8ab08af70c0458883028af3015c03282fe8aef2adc38c8b3b0e2d04a60d884090212061407d81288947128c56140a1835e028224fc49f1585129e2538ac28aeb1ce455c45738e2a2ada2b8c713156d15be39b8ab885c30b8455e456d80021f02282c0051009071e0e38504819b03345584345868a2afa2b5c343157d15a61a08abe8acf17bc55845658bda2ac22b1c5f1156115863b48aba8abf22cc55e455b800208522acc087155e16c22aac8b5157915460da8932879b0f34560454f835a03ca171c2e315790b961728abc85d30ba455e437b836a0dea173c2e71579152e0d5807281a3034455840c981922ac2065c0cb1561033e0678ab0806706a4019417d82fa2ad212fc00504bd120e1ea8ac087970f2c56043d187a22b021e7c3cf158106ee0dd848282f305e455a40678006019a0eac1d51571075e0eb8ab883a7074c55c41d983b22ae22a4c1c71539151e51c8ac28a8b0024552454394662b0a2a0c711156d14ee51b8ac28a6f28d456144a189422b0a299c61b156514c60d5857e8a5f1854559452d8c3a2aca295c6171565143630c8ab284a30024286423395721d0419b420584a208cc6348c6b023e14ac1198c69023e317c6308c6b0c56313c6298c3d040a30840e78c228a572ac46268c53187a0814294cc211846029e0538abe84673134119440d9c921034725452795762d4c3b4452589b2044c0ed452395621de42c982b68a432ad408381850301147e67086ef19c5147616982ea8a370e240cd4183807200ac0c144e389c62f2a119c23318ad0dae1b58f2c8a330dac79541ff83fe2fda25fc4bf180d145e55b85910a2b2adc3a187148a2734cc3a38d348a232adc3a0865b0e31143e72488eb1c95142e37d81a103461426002819e8a0f35bc1058d6c8a0735046a18d331a6a349c5828d1e8a0337e443d8dfa89ff1ccc55c433b957e0cec576834489fb09241ff44fb82260ff227cc22b157913de55c84d901060742275c559156513a655e82d309cf2af41a582e8894b0af425281a282ff05fc55a44e5948a28fc56744438b12162c2c28abd15620d3c06443299582292c5278abd04560f32191c34116260cea15ac2b515850b765608227080e0f42123cac1045612cc1e6423589b20742116cab90b5a0b72108c46f025e10fa105cabb0f4a2aca104c5ad0c2907f601b814e83db0ca44758abc83bb1ad435b819c83b711d4221409795821014191406f80de025c0cd4117861a0c24566400b83ba13940ed81170406323c0f68235045a002c0fe8209041631bc6388211048e308c6108c6118be2fcc5fa80a90bbe2ac2123cbfb181e091c6118c61180a17ec5594247983a302c60d8c31188a313462c422d845a30ac123811f188108d6123811f046a311462d800b18e113962658cb883bb332c66484e503ba32ea272c2031916096c13d8253899632da101c25309ca08cc62d8203046a311a272cc6d0466313462b42338406310c6208211040b07bc613420383de08b461641ef846613942738203040a138c0f744e783fe2fe2272c4bf1811138e5598bc70ab22f22270cd7b000e35f226fcdb5000a36da26ecdc3101a371226bcab31d0a249c74344559dfa27cc77f436b95820dac79484551e4d0dae1b58ac289a73d240e38f4a84733d440048f52846b08b46188239097e0824606422d846a134c0ff822c89a712fc60541ff97e62adc5fa81ff00fa2ac2265ccad15761ae2261cda90496369a0e8c1d115711306084818502fd12fe6018087180912de62f8c610c7a18ec0d144b59be6381c7048df91bf637b458c8de4894b1f3c422449d9216241c567449788aa289c25344958e861d0415e447f800209a423f448f910e2b3a244c86510de153423d81a310fe2b3a242c5850b12162c5588abd09660d3c11082e0890315340d1447b90fa11ea23fc21f042911f638b8ab688f7220c0d14471912e161c2bf446b8c060ada233c58f0356225c2ce837488cb2adc525871288233b6c2088edc88bf0b2c3a7833488b722bc55e42cb8ea61d5c15e42c585960b140cf44598106067a22bcd331a6a1d6c55b4455896a2b02227c4a5158511265618a73129228ca221c24907e9110631281a2887b04440e84431902620540ce442b880e10240cf407180e202441fd442991622af2213c4b3070a12a2212c8ff120a068a210c0fb0645107e560840901f60f4220dc23f080e10661ff8af907f1105655c810b03ca074a0f5cd3303d634d2209c63f0c822b3a1b5cf271e520dac5268abc8563119c158440f95761e6c3b4440d91ea23c40d1440b95ee05f21f4c5cf0ed10f8e19f8a3287bf25344a5819c87bb339c67d43db8c4e18a41c942b184920ac21ecc5a10e6d0f4e55b859315790f2645c8abc878f1fac50a82fa87870dfc1bc43c1956a060457c817a876722341d943bd9e2206ec78943bb9c920c4472543b79db63b744d889b303450ece31489328763068c1d5c7cf1171021e0438ab28753386c71843a59d2606d474a43959e660e521cfc38f093d0e7639d8ab886a70d4c79e439586a63cea1b8c37115790e4e5368a61159d0de625984a682b305a40ac422f845e) (ReplayFast.packedGroup 6 0x32206ccc6118be036406f819e8d7b091420c46bb832a06ea35cc745159d01d603a854a8d63395c73646ab809a192a354c2bd03461f8443746a7869e0cf2352c5ff1d5a1a6c350cebf1da63b9a34fc7eb141221ba0f6c1ed033d1a7678384771e111a6e2dc84d706a616ec129839504f51a5e2018acc8d2b1d0c0d14693957e15a458a833c8d2327c4347c83f16ae2102346c5890a610f1e2ab83c68d171d0c2b7415b82b615da344c40308c20ff22d2c7430b4a15ba343c5850a610ec655e82ad055216441d84211888e0842342c5a90a611a06558890d0a7a1a02341c625028d1a0655885930f12159a25eca5f097a2af2331c2cd0cc5196632c8ab88cff028c052819a83af2ae404181d300c6017c06741d583aa2bdc0eb467d834e0694316467b8ca205fa337c66f0ae90cde1fa82fd022a021c19b46798496237c17e467393fe19c64f389e08ca712cc329466d82a22bcc0ab40e3957a08a418582e881c3038c0708acc88d72ac42c3846b0af904ce099819a8cd7021c297466987060e040cd439b92b20e6c56146678256153a331c11309b214944368869049611dc1fa4661810607522c7cab10b1e188c15b465f83460af43f1886e8cbb2af42c885730292155232cc5a10e86064e1ce8b4f0add063e0c7819305a5195e0fd8ab08cab082c2b0440b956a102c0bd4653897a14da28dc3870a3519460fb81f91599193e55e863f0c7201ec1b8464d810e16a417f421d843a156a325c037014a04b40194649848a156a1e1c3c31585191e07d81548c8b2b0c26a849f0c87069c0d2819a8c831e5c3b885608c7f06140c482d28c7b07d42b0410d821a153a31dc399072e066a0a6c14d15fa053a31cc1850312067a31ac4b3095112f625e8ac08c6701040c481528c5f1764298436186c2243c55e462d84ee09e40cd461f9cae39641dd8e3d1c3e38a230ecabb0d31034655880d115ce032a30dc07b0199186675b8ed08c2f3adc76542819d4e39ec14046159c9e39922e0ce251c7d16de7128e388b6b37fc70945b1844637a22d7cdd51bd113866ea8dee89bb138426e459b9a7235322cccd391aa5165e1d98d228b073434691457f9a1a34a212ec25d19f509361268cd88abb32fc66c4507849a334a26fccbf19a5130e26185b71ca1130e26185b51c75130e26185b11c4d130e13e85af1c2909f612b85071c01095e11184df1bd5088e261822304ae09f46cf44c38986375a111c4e30446166c6b244e389a616646a744d38996165c69d44cb8766160c69243b3876615fc68743b384ba138c67e425d84aa132c6744255849a097466a424d84aa093466041b5921206d41d94375913616140d585a906e9115650d855c877b2a5c54241ef83de1702107c1ef18a6083c2698c6684ab07bc12a845518a90dae1de836a8b7b0ef42de45b98b7216f2306ced91dd9182e76c8eea8bff3b5c77545fb9d5e3b122fbceaf1d8517d673882848be7391c72e45f19c8a39722f7ce471cb517b67228e5a8bcf386c71945e59bea382a2f1cdf71c1517866fa8e0c8bbf37dc70645dd84d63782103cd59040d175e6ad82068b9b34c46a245cb9a5e35122e4cd311a8d171e6818d188b8b341468d400b801633d22e1c00b19e51706629825483df17040f78c288b83309461f42399e8208e213dcf3f0471096e7a08f4484a73cfc7a242038406337210cc20319b5002e101800b19bd081610c8cc284071704129827b04b608141018c8c8b83086466345bf8432331211ccf4304710d4e79a835286d73c941b545bd9e460daa28ccf210a3116ee78f8518877b3bec1de45b99df20ef225fcef7097d135e77a84be891f3bc424742859d060a12141ce8105050e9673f83a509ae3a321d2c3a51d3516de71b85b59c4616c670885af9bfa141e6f384df8986374a135cda504d509966d1826484b3368412c44dd9b3a095a261c27d09ba137c6cd84c31b55137e26f8db889bb13746e342079ad6081a127cd69049d08c66b3823089c3358c111427d8b3609f42708d610a0e35c2270c4e11afd166e6a585999a6e165e69085839a1615fe67c84e399ca132e668825d849a32f212acc65041d093626984cb04ba09546428c630499132e2658cb089a7314422acc25187507fe5dc81fe850f2edc0ff4239850e08e42698f4e847308e47ab4287850e11542698f4c88ab08e47aa43bd877a3c3c22a8f04877b0ef478c44bf897e3c3422a8f02897f0ef478b448f891e3c2c22a8f00891f0ef478a4285850a135c7484285874a3a7a141c28309ae3a3a141c3a51d390a0614084d71d150a061d28e9884d709ac14084c31b650a0626f8dc084d713746e7426584ca09ac2618db084d7137c6df426589ba373212cc25904ca130c6d7426589be36f212cc4dd1b95095e12b8259098636b212cc4df1b75095e26e8dc8840f081c12b85071af1095e2708d86849f0a1412785071aed093e2708d8484630a0c11885071ae908c62708d8284470a0411185071ae5088e2708d808433086413582051912096210cc4cb1969083e107826504ae093c643420f899632ca0ffc231097e07fc111820f0432138a244c927156511ee39f87430e8a1d0424487e303461534434847b091d0fa610583e889f306ac2c1857e87ab2b045278a4b09f20f5227ec4cf09f903ce0d6838301ee03ca238c1ab0b9611c21b9c3731585))) (q (ReplayFast.packedGroup 6 0x20d629c88429017202c75f48339cda0a0a16ccac312ae0b62418cac1089a100c241472d95862244525872c905b2244416454994b21522416c2011057292c3ec41cf87160e340cd40a7814e073c55845f58bea17da411c25504ba0f740c68ccc903b394c40cc7a11cd20e920eac1d51571205e00f801d01b22ac42e88ab2902b1e6c559480b8f32201672086b18d620a0a401cdf9163237ea30ac6150501200640489f313c1055e0ab8ae302a912f625e8ab68fff102408586e88ffb16ac34340cd819a2ac206bc69701ae037421547fb813e067a3fccab91a3a144c3fbcd271a791a8626b87990d411fd601583c08983130455a41eb83d6078456643fd87ea026c1fe4511956e1e2428845039a86140c68e8d26882f105c56647f39a66033c69a47d194961f423f8ce571dce39b476982830fdf1e6475f47ed96120b923f4c46907e91f7e23483fc8fb72af411487d48fb329dc51d47d786022c3417f47d5957a0ba457382e28fa708a40cf47d1957a1f441158ac08fa32af41ae82e88f9b1e6c27f47638ef2164c2b346578ec6195a3e5ca4b14751f1e001831b033d1f1608783f48f87292c2a047c18fd215b2049c093022d1efe2078ab88f7b149c2b0820b03011df6558877d007a032a3ddc0fd02a50f5e3bb877d02a1068607d840907ad03f607e8ac081931404701405d81920174065419999c2338c0cc81a1033d110631184408117053c04581508f73091410e47b7815a067a3dac0850b291ece76385ff0b720d4c7698ee709ae16ec1ca873a8f63313408f47af956a04240c2817c8f5b06c40d1470b957e1d3c58b83408d4b24244888ace8d3b08bc3a2856c850f2b04143870a86c30a1c1b0869d1c12386470186a4840b15e46678ab5197606341028cd719d51b2e14386ca8d370a1c34d45f586c217d2140c69d06c20a02247c287091d0e961b083a48b7f15e42df44dd8d8a1372111c5790d8a07fc1118dee84b31b1412c44d38af207fc2698d5284cb1b1413245dd8d8a177210cc57904311eae2bc8204849b07fc2bc824c840715e410142578af21b140ff82568b6307fc2bc86c50b61165e2bc81ff0b2d132e2bc81ff099509f60ff85790d8a09f4709450783fe15e428344e38af207fc27147a583fe15e42698d4c84bb15e40ff825c84ab15e40ff8254823f15e40ff811e876715e40ff83b31a51171e00585c68b8b002c2e245b9850e16e21b5c28706d516f614385bc897f0a1c25f44d7850e135a2fdc69d0bf517de34e85f685070d84141428586c239cc14247a18d3a3aaa3ccc69d1d591e562e985d503391e4e4888548845f1f5c1178abc8f1b174c2ea82008f17066c3c3c24505f91e1655d86ac8f072af4115834b05c11e0608981d88ee72af40ce876d0f9210a23b7c5031a0e3442067c7590eaa068a066c0cf15c203322afc7e70da915562af8b570aa91db644a889703391dae3b28769813a067a3b3cabd05a60dc23b2c315063a2b323b1c07d156d1d76134826f03351d6e5618a770a850d0655f834f06811d5e55e834f06e10c8e1918abe8ba331843158c5e8a53308461185290ba22ac21eccabd1c420eec1ec47539572136408981d28ea3044c0bf474f957e0d3c1a1474d850e3b5437e860d0b7a135c3a5c3530b760e5439d4749814618b23a2c80710160672364cabf068a1a4c138867e8b870d9c17e400b8af2170c005818d1999002e10c800a8d3b3a841cd8ea28af32b0464080fd19050a1e784869d0e4107fe0ff8579156214fc14346c58d8a1b2455e43619cee39d41b0873d92262ac239dcf4704711ce628f8cba8e6f2b0c26783c28c8f061432347358dde038c0cf473394ea252451d447788ee11a44f0472f84920d9c18245a58b4a2ae2353c6a7157d1cb65618a770a751cae53b84db06091a2e55c85a10d1507ee3138629159d00d60fd859306e100ce01a804900651c9e1b38489057a1b0432f472388d210fa2bec5a70af91c865088ab48e3f274c2a1471d8e322ad4089886d10de13ac23b81768e371e1c3c783348e2f088438b47199422155c432416d907e05b441e415f8a82057c2b947178486156a040c03b006501d60408074895312ac2544715957e09cc389c36706751a9670b8e2f1c821a92388cab914ea19ba387c4d1095101fe03f80748e1b292c2b9400994de0022385ced50c1a1a6c37ec36d1dcd1bee7678ee28df3042420482f8841f2adc3a18591041d1bde25d81c687b338a471e8e52841f2adc2b88b470ae507be55c82bd092a0f6208fc1ef023e083a37ac07b0c7115e6143804503fd00b606680c90af200b40cf46f393a614da378c0cd005a0322377cabd00f60c3c1b8418d99c2063467146ed9c920c8472546eb833e18e401e866c8dd30fe458783fc8dcf021c27f46e584a609ea371c4db099e14ea370cd091a211b7e4aa86d4884b39242128e4a828b05240a285548db315bc0ae84fe8013283400446d58f9215b2369c47715691326264840507f11b4613a827103351b3e4348b5d10d51b362a688688d973b1c1b685ff1da63b9c34d46c99b2e08bc6cc46c788560fea1b0ce7506c239da362cd970fae366234bc4050d2d1b0e69987551a6908b653b85ad045a05742b746c189120b342a68ab28d4b17cc30f85f51cda17dc14186a48d731cfc35c43ab91fe0eaa337cab90e8219ba35fc07d0b26) (q (ReplayFast.packedGroup 6 0x14e4252416b921a2adc2c983310a72057c48589150f9e208c0b588ba929b2474434471b8e36209c198414582e205140d1493b921a1dca263c93b034512a626384a8928f16c42da49198246159246ec0fd02a9208e4358b3310dd1ec644081a28f330eec70f473b8b7a3b8c1a984bf0dca16ee2dd83948d8b12ac2578acc8af323743d844c392321cea140ccf711ba208a0ffce0f11ba33dc3cc82810d8a07fc2bc84c31cc9081e7078919040d1ece48c87b2850f2464143474d92321d321b0ce0f12320d82365c9190d951a6e48c869a8b6b383c2da422399ee23743cc822289a7237467b84d28bcf383c2f343a99c1e0ea2126c8dd049916c646e8cf70b61165e46e8cf70b2d132e46e8cf70995141e46e850689c7237467b84e28f4b237467b87a484bb237467b825c823f237408f43dd99ee0f721d9ccf711ba0eca2e3ccf70b8d002e67b800b1a06346a1a9c91906a50e5648c8394928b383c70b494399ee34024a0ccf719fd24fe7078e18927b243429f856692771f8c32f8b3310d524e6302860710c91316490855310c9117e56184ab098a129a168c45f05a20cd249bcac3094e2c0c25049358b9e11042fc42ad82be0ab2499c4bd0a81051e0b881468d2b1d0434a454f81ee153a443c5730aee12f4443471981fa150213ec9210e31095e67b8e0f11ba095c2da880304f91d2e48c85bd0e9524c64f98150925f0c4c0cf492d89b2220a495c599046124a6021892688030424200492781ee053e229814e805f009c01783c0923f019401887fa86df0dbc12848039006379248ccf2f09b63cc22e2ccf71a02171248bcd2d0a05245655b887310f20af42c6890b92160a8a488c20b0ac1064656189490a8d063e0c78191022d0a8e15b8b2f0545243e3a381e91571051e38385230ace04940a346b38d6604c455a490b8a82051c2b9410d81ee0432483cab91a3e34ac3b7490395861354466cac3119a127a480c02f033d23f672988b891f31fbc7694135958613541b94133826a04ca47bc59b09b923d6560822b0966120a479c5b70c290c0e1818aeb0609198626a866091e308ac1e548ef9a66079469a48eb957e15ac58b856891d3205c06c863911cf03ec0a948e588621b3a12ac8dd156631342e8825491c71ec446ecc21014e308a446cd131a4e223246dc557124221c246ac7911be1234e55e890d0b26116a408c80f10220672468c19b119f021417e48cd9642113a3e2c63b04921f123d6c31b11fe1eb2464c0450086210a3e9c7d305a623240cf48cb95761de429348c98856097a460c48910d122f61188d3d1aa1105e6fc84171bf5023e047819e9173206475d424795820dfc12348b7958203ec20483ca915f03dc1e6484d85c20184174424f957a164c4574111822203ca118c7990461081e3cc85c91a5a081c6a085dd1aaa179412783a90f2217b46f885f51c0e17fc70c884d0d3513763cc84dc916b1e6412745d78f32175a459c799040d095e3cc82568b631e642d8427d8f3209f2458cac109660dfc24148af957a292c21448ab85fa0bfc1b4811691532af40cf82d3044a0b9a453c4d901060bfa3d6c7ad033d14c632b8530846f08dc2ad46f5929228244f044b186020bfc244824b10dd12b617482e5044a1bd21fac4ad09622162044c24909fa02241fa40d1956200f4068404f809e014c0e848a582261002450c30500b60bf244fc4cf09b6151a39dce291c8617cc2fa85ff0b720d4c39d83950b76135c7738ed30fde20cc72b861f0a1e38d2370cd410a06144c37040cf819e2ada37fcce10dfe338a44ec6c3156d222e6fc888b1bf5223669f8d070b0522261f28ec6910f03f41e6408d811a120a442c1f50a81220e08987e88b3f1b4c50482da89f3167c27c487f88ea0b6a43ec4bd0966151a3cccd5f03ea3572101c7990406219c66b4203840633ba433cce119c6333c5808ccc90c72adc525859301fa1de42a0486189ea1a9a318c6310c6e068a42fc5cf1565121e25e84870a8d21763f2855303390a3e558819b0cfe0a3a16dc4d105b5216e2ec85db033921660c581871599215e2c3853090ab27845a8485183b611d41248b1f07ed213e013802f02f121367168ee71c823b4c72b88330fdd065655f83670329212665d855d19d633b40c68ccd09bd065655f8263032914ce3cd85cf0a6517367298e550a1e38d42db419586960d120c8c191032a0b4a2e4c5cd0b9234cc69a8d2b1a3e2c1468e41438ac6050c2b345fb84820d9c17e45f78bb2176c100452995663134294811e861b2ad418683090c7e19ea142c2850bf5096614285f6846308c412c4219843233ba3ccc20319e117ee3cc85fa874b1e64760426b874a393c735426584ca1b141358de28f4309946ef479184ca37721d2c3a50f410a0e73782828da7286436941f5956e1e440fa8ab0908f03d44aa869c8cbb197455b471784e21c5a415c89110551df63bc877c8fa312f43e8455f900e157a41fcabf06ce098c2b5422d845a2ae236fc80f0dbd1b061b386c0907b1ab455d450d8b9e1e5c313850c8cf3136c33c46418c822aea41dc5890c5d0de64a48ac3129e0de456044fb89a213ea20bc881058a222c3d644119db63b7420884168aab155455e4009923e00222cec381048a11fa2c0c59d0b0218ba2aec5bf0ab9186e30d8ab082db27c40b64839949614ea41bc55b0335) (ReplayFast.packedGroup 6 0x1a342bc88491282344448b8d55116a099461c8513012205ac4048ac10e36133c3698eef0d5a1acc35b81dd156a333c4ce8475031a15fc6f28d3d0a0225a46a885e51cc23b1c20d82310f4237c4703893f0bce0b5455b848d04021b7c4ca8a3b0fba03f4538846513ae1a5424a894c85ab3c744bb89451c0637b46ec8ddb1ba2137422980430b3623a462684ca83bf38144a24091957e13b45608abb02d61c6c2678ab70356279c41d85d90f0a2ae40438ab50c8a2be43c5812d1156077c78e8a4b093612342aa81d503a20f3c048820b0c7a1c920efcabf0f0a2ad423a8461156e2aec2ec86411076021c4f38ab902d6202427680e715821c6c26786d305aa12f45298a59079e0f941f084070812101406382fd066a0d8c3d186970ca218f43a981df0dd50b5655f816b15761c6c2768ab710761e1455a88ab1c3e11d47308d4913ce2ae4102894119761eac10189431a0e345468f8d2b0ede355445a85011bca17642c088091c6a1b4c777855505aa26fc0af8561057a183c308886885ab2ae4560857105aa079409442d588ea021c56084cf156e15042b881f50e4a0f3c24582d50eaa07523c5c78b033526fe07e8cbb0f56080c2e289431a2a172445982650bca0ea410289411a22349c7598ac103ea1c040a785791a6a37444ce8d3d0f22160c6a88df10b3608c470384dd1bb224fc27085af13ca38b42da8945137d22ae23080871582133c25983cf07c2101c204864d11560c3c0f886ea8e4b0f8420389f50c99120641d8581010e0b5615e88230962092c16a82fd0aaa122447f848110d1031e55a88230962092c20c82fd018e02b42448363136621a432884eb07811c6e1bf8ac082d72aec560872515662adc50e8ab1121a1de42c986d30b9e0a8c2b087a30f3e11ac3028607156a11d435a81dd05f620440b3816b0cc62784529871a8e4b2aec55c8ab315622adc2e7879b134d1a362e7879b134d0b765618ab712b60e6c5608453083e292c29d89550b261de43c68863110e0b7435686b303ba2ad4319868d033e021c392890f0caa1d4a50fcac30402256a365c7ef0d95280634b8a00943b0e6c1bf895a9437276469e465d86a20a2a0b8c17102be197250cc2310b061e842cd8df109ba381c6ed893f1bda179c4d189768f171e2c12283330ab5285e55a8ccf031a095a50acabf141f0d2c2b5479393de1e3c3c94a0b85120a2a502c19b01031d7404049ad8bda39044d64a038836114c45084c91366067c319804101fa22140a8498986a62622500c6c5079d26866308c5f134203624fdc36b091e0d4c28c825b072a08e24bbcac11d660db44bb448386c62b321e7c3cf15810f460a887bb07a10f3e2418af3079d27e63cb856093ef12f4259842893eb0c8437549ed93ce07724a6c54d129912be12581b1057a21aa0e3c451095e0d540f981c6821b04ac08649eb8086114c1a8875d051527a603d819e93cf169c41d49e58a02380a4f1c6b503ba204436a49df8cb219bc0d149dd810e0c024edc1fb054527662898d1e8c63001431849d793c219cc4f786b892bb1f8c4ae49d19a6634d4216c1e50859191609582d080df2b0c4818645034e01ba0f4cd331a6a1fcc0f481e50a11052e0a58540937f1e6472088190be6187c75d85f5137b20cc3f7874c92d7061c4b5421389d6084a1e8c1f50a810f2e1e88b2107951ec66fc8dfb11161ec2092c1250acd26ee12582fc93732ad4667818d0995267665d8ab5199e06344ce40c9819225124dbc037156126d66f689a2925f0c0c450892e936718e442c836311410c7e31c866c862f0c5c18f8acc829f010c0a749b1822e0c12103cdd1040d26be06d80d68afb15f410049ad9cae17d441987ef0f6526ae1bf8ac09353355445a49a78ef215823c3c4cf0f0e066a3fdc0390ff5269667589408c931d7432445878b0e20724d1ce03128926860d88630933b137c1ee47138e262afa198c90d066126661ee8d12932b27844f983cc93272acc62685d10765263e1ee8582931b0b4c22c498b9032394c3d6ce491c961bb43d649898dca261e24789858a320e524c1cddb1bd91eb648287ac8177380c4a28e28816b02d405d815493030e4c51d497f8ef2149a103ccbb0f56080c4a188e31092250468b89171aaa22d43c88df10b8a172445985dd0bca0ea471a820706c21bb44858ded033237641d988bc92eb1fbc78e897492ef38d4717897688b30c14180823b08b125f66a8823092f70c1445087b692f3090417e49779c8217cc30f85f5106617fc3f789759da63b9c4b9c4d70e9525c6120855a92df27cc4f04331857a0cc23ccce2b1c7a17343cc8e5292db08dc0cd496b83e205424b4c94b0abd23762b9857103ea2372168c1a502190b2e16582d080db01b41e6473394961cca4b3ca5914a62b3a4b2c19d12c716a441d4961929229cc3e5495f8b5e16d23e0c7c90f812576440882292b72b0c5258536898b10c426249599a66243c69a465d8cba068a4a9cabb0d451c6624183d1097a1c623e3cccd0f8e2ad24a7cd490b35049609282b68847108c55d45ab8b56215a211c6ad08462ad23e3c5070f8d248e2e78ab2886b12fc3a544338bea17fa216c90f033d108e211842d086610d42178722922b1bb40cf890b9c920c6c72547c787ba1ce41404545924615122c3ce491c961bb43e384248afb161c2be43318d1e)))) (q (q (ReplayFast.packedGroup 6 0x1c6c2678ab71c6a1b4c77781c914960b5455b81c914962afc55d86ad156a05ac0168ab908ea11cc57c84610d662b0404881c710121c6c26786d3107616042ec8087115619042aa82d107e2252437a864d0ce628ec4f7820685a3106c06382bd0362057c0fa87250dd60f3c19084ab092215ec16884f685ab077410089690dbe200420d824b0fba107c06c8529133a22342c18d5104621e846f88e07127e179c16a8c3906c23b1c0f2436183d61fcc1b18003125d0b5635b82010d6a2434431877309662652168c3630ca1081e47d839283932aec3568ab508ea14046f28cbb0f56080c2e289431a0e34542e482051282344448b85d7157e05ac0168ab91a92355445a82650bca347c6938e6108e62be423086b3158202440e3880906da3acc38d84cf156e38d43698eef1e3a117c25383c3097a387c1f283a91076120404380ff02361b0c0af8d3d137e35442bc85710462267406787a10b06074c6f881c10ca23b1c1b183f105f900b665d87ab040617144a18d071a2a172455d86ad040a250468889170bae2ad423a8e610a023794239818d15f2118466786b70d662afc0b58ac10122071c1b68eb30e36133c55b8e350da63bbc28989e703ba00044b48ec70836072432b8593187215e44ce857f1a7a355c45a82650bca081c68e86450cfe35246a882310f420b546f884b51bda24fc70185e7128a0d847178f1d1c82080436f85f30c3e200412585f51066107c20c85ff0fde03646268ed309963b9c2cd84d709ba0dac1a986e5072a14642478ee31d9e3aec40c87990b6a16bc6e88351005a03340f880d6840f2aec3568ab508ea14046f28cbb0f56080c2e289431a0e34542e482051282344448b85d7156e144c2bc899d0afe34f46ab88b504ca179461c816b0e362b0426781dd12d2106c763818d199e1adc1b68eb31c6a1b4c77785830b3208c43d08df11c0e24fc2f381c10402200420f80d91a9207920e4cab5158225a420d8ec70f922adc2898e610a02341c10289411a223794667880906da3acc71a8eef039225a420d8ab713ce292c10086df13c219cc4008a3b04961f744f78a71099226cc46e84950d72253434a41c99e3a129c1e1849f097a387c214890d187215e4626899d0afe34f41688d1d037207246a48129018e0364412820685a332ec3d582030b8a250c68a85c9040a250468889170bae355c45a82650bca398455a818d199e2b041b68eb31e3a129c1e184bd1c3e10a41d4890d187215e4626899d0b06166411887a11be20d846f68dd91bb6374426e8453008623a427141e59cc2166c26e8ddb1bda380c4a28e2f1c8217cc30f85f5106617fc3f78ed31dce135c1b583530dca0e5428c848f1dc63b3c75d88190f3216d462685b08383398478e83611bda376c4a784dc81232adc04885930af22cec2c486571a0e2aec55f816b101213b40738ac10e36133c35686b30d6e077455a8ccf133a00042308475031a37944b48e611d8e106c0f28abb02d62afc38d8ac1099e11d44b4841b1d8e32ec3d582030b8a250c6838d150b92352445985791092250468889171aaa22d413285011bca17942bf818d000213b40738ab70da63bbc2898d3d1aa208c43d08df11c0e24fc2f381c11a3a0b4433f82d51bda380c4a289771e3a126c24682010dbe01cc1e7880114762654125819b080a1ca407e803713660f5c23e41e59572347c16881c10cfe34cc69a81eb121e07941a4819f01ba033216ac18d18722b0465d8dd91bb6374426e84530086166c4748c4d0995070665d87ab040617144a18d150b92352445985791092250468889171aaa22d413285010bca15fc69e8d5104621e846f88e07127e179c61c8ac106da3acc71a8eef0b06166c26e8ddb1bda380c4a28e2f12ee390478e85f30c3e12342fa8833079e17fc3f784091da6036477384d706d60d4c12d8239072a14642478ee31d9e3aec40c87990b6a31342d84091956e341c55d8abf02d62b0438d84cf01220b5425e8a4b10620f3c2518f1d11120f842038409080a036427680e71582133c77786ad0d66077455a800108ea26cc6f285011cc2119455c81a5034e066c01b866d03e22b341b1892f05fa01240e083c088cb32ec3d582030b8a250c68a85c91a9222cc10289411a22245c6aa88b504ca179455a818d199e144c3468c390af226742bf8d3d1aa208c43d08df11c0e24fc2f38977128a380c6f68ddb09ba166c62684ca85ab0b5468f8ab901222adc6838abb157e05ac4048d4909da039c560871b099e32ec3d582031286345436986ad0d661adc0ee8ab5040a118423a8af91282241c4b48d55083622d41f2849b091a08041e78995081203f4232854103ea1bac487866087cb37942808cbb0f56080c2e289431a0e34542e488b304ca17940ee89691d8e398435682051282344469387c9156a2b0435982d1099e2adc7778f1d07ca059c411887910e621ec3f98d3d1aa208c43d08df11c0e24fc2f38977128a380c6f68dd91ba2114c1a88043104a0a2c214875d034e0dca1f2c50119761eac10185c51286341c68a85c9116609942f281dd12d23b1c356820512822ad43598ac11dde278c400824b083e14a44ce888d0b06354411887a11be2381c49f85e712ee25147018ded1bb2376c6e884dd1406166c1b181ea85ab32ec3d582030b8a250c6838d150b9235244598ab71576) (q (ReplayFast.packedGroup 6 0x12822d7c11f09bd10ce6f8842f9c0e1932070cc6101c2317a0efc9a303be222c2d787f311ed039e21780e6883f3af47678ee909ae0dac12d8239130a123c7718ee506da3ac430b43ad9ba20ce20aeca011581039e0168abb156e039c55989630ba60772073c4331a3e107c28088091bca2adc6a48ac106da3acc0738dd1157600b428786d31dde32ec3d5820300163c746838d150b920d4c2f286b70d5a2ad4667818d19ae26944838d111352349c3c88df11c0e179c559896303ba057473087e51d8e208c43c88730fe634f44be8dd91bda268c33085ef0bea17fc2dc8c4d04b6047c11c899d0b76160c26b88f71dce16bc76985b50fde38ac1d645d38fca1432281ce431cad10ce55b8abb005a10cc52587d912aa27b45594433956e144c20f85011bca3524560837f01ce374455d802d0a1e3bbc65d87ab0406002c471855d0ba6122c2598d071c3e34542e483530bca0ea435a86b70d5a2ad44ce818d134a344469685030afe26a469e879112fa37c46ec8e071bda268c559896305aa398476384328d1f1b3c090868e8d1b092c20c45d39976174c61c88e30aba2ac478e8ab70a26107c2808de51a922b041b6837f1d66039c6e88abb005a143c77787ab0406002c1e784071112102406c86ad156a333c4ce818d134a345c68985c91a5a140c1a989a90bca1e446f88e070bce398462683b31a7a25f46ec8ded134619842f785f50bfe16e412d82390b76135c7738ed30fde20cc72b8e431c5616d42d788f71a0e132a2e9cab70af22aca20fcabb08ea2ad435643cb94fa151219cc4e10a02268a073cabb005a143c3698eef01ce32ec3d5820300162afc6a48ac106fe114c55b8d071a2a172435a86b70d661ab455a8ccf08ea063466b8de5134a20242808d111a5a140c4d482650bca0ce43568ab508ea202455b8ac108a60dfc36987790b2608144438ab30b9e258c2b081dd0f461f942e943399562010c1a888e3133a15fc1ca897d0f4237c470385e70d1a2ac41a8804310122b041bf8453083e2adc2768ab313da1f943e4882310f6209424a828b06721a745588ab71582195c35f8b3b019a07d40f8847d01ae0f2a34ec9f7110e0f3c0fa840700ba1baa346cab91a3e160c55989631cc2077416a87e51d8e1434411887b10f221cc14587f3085223dc2198ddb13690f2e07e83ca8ba70b2c41145ab8ba616aa219cac106da3acc330868d0bde10ca346c36d1e3a16e412d82390b76135c7738ed30fde20cc72b8e431c52133c1b98e1e8baf0e945608ed306da3b9c3068972828f2af43808146895b2af41ae84ac841b083455f400f8026003c3e242658bae099233bc8b304c917762eb85dc86a722cc2ee425b86a6096a129c35304a5179e49f85e68cc324fc717464d927e38b210cc2191285080e10189428c8b355c45a463199da250203ecab70a96165403e870d157912c63eb84b0893f127c55f4611934e2aea2e2c93d156116c64308abe8a6714cc5594307861e13641b3808304920c1a2cdc0f1108d166607880f50d3916461be812f088e1c8a2bcc68d157515c61c68644838f13b40e3454985462ac2294c0a7122114661c087168a1b225436f44e38a1a2aca10bc0fd042d13763cc83d8840f081c26e406f957e1c4c13a806e82bb0f7c0ae42d587be0b521e5c3cb1581134e33a8464898b010c1a88a0a896b318462f863101b101be138806e893f0d3c3494481902a15820aec6b50d6e0b520adc15d02b5119655c85ad0f9910a60d281a70eb90f96096812b03350f763d284dc8687074402c81d8841b08341a143b59a7a24aa1d6ce430d610e5650d888c8463134c11843618ec62ac216ec7eb09890b5640887c10339081648689ef04090b461ee857e840f341c3d242058f1e15220f2c7ef1d763b4c7678ee71dc6135c4fd416b957229fc2d687a70cee13fa016cab7157600b44ad8ac302d6092c0f289491d8e255478d8ab308ea20242808de519761eac10185c51286341c68a85c9156e1b4c77788231cc221e443987f303ba279c68f8d2b1a8215e42eb8849128234446938d3d1aae22d413285e51a921e146a8899d143105ae55d802d03ca11d46f2816b15662b0c55b895b12920e6c5608a4b0dc6106c20c840901b214040c68ec712aa3c6c65d87ab040617144a18d071a2a17247778e611a921e144f688b3199e081468f8941120e31342948d55133a22d444682651aa2179411887a11be2381c49f85e712ee25147018ded1bb2376c6e884dd05ba30e43d241e5956a1e12016c02d156507264cb899109fd07061d683b5036f05545708152818f08144a04045808a1a3a048c849128100b655f816b158202440e3880906da3acc55d871b099e32ec3d582030b8a250c6838d150b922adc71a86d31dde1ab435986b7156a333c102846108ea063423989411bca344428089170bae00b455c8d1f1a92355445a82650bca07242c885890b26077461c857912d22674763841b111a160c6a882310f4237c4703893f0bce031c10086df1002092c3ee841f01b20d840f240c79d8e14046f28ac1038e0db475984cf1c6a127c0e08d330d8606dc15e80c683932aec3568ab508ea14046f28cbb0f56080c2e289431a0e34542e482051282344448b85d7157e05ac0168ab91a92355445a82650bca347c239818d08c2333c35b8ac10122071c404836d1d66) (ReplayFast.packedGroup 6 0x6140db4031957e0d3c3518447138e275435986ad156a06243e681b7070e03dc01886a30d66111c3568ab5031206dc07b8abf069e1f340f881f3007a274c4e689d5097a070432987990cae04f41b881dd0002059433f870b09120d9c1b4886f022e21ec22e86ba80631e0c01884f308da0da421f874911d500c607b81f103e62afc223811708ba00c403b82cf016218b4385803305da20da3c1c34f0eae0ba403b80b1044218b4019819a806303dc1a7878305c208bc11083b90cfe1aec43d8031108a210459780cc82ab111c0aa8151074e03dc01b862d12d92606561876d12b5258e561833f0891230e09787228eff14f43bf85f88557122415582fa8433086467082030f5632ec57f8ce28e13136c541406580ca2ac20a3c709028d0e564618ab4846308c455b42a385462ac212ec25d0729258612e89d68a7303fc29c483f907e2afa358c6b1156d12060538480856f0adc55842dd81d60b7248dc0eb03b9239e4738ab4915711d445547f98ff22ac2104c20915650d261a48abe8e2709b4389424f849e2af2424c6ad15751f0644787c08d7f22444b046ab9586151c5b5853686bf07cc1af457595721afc2ba452b8a562aca13ac2750d551ea644a88488f2729143c943cb8f520f2a2d5c8930b5523c6449896283db07b47244483890626c21f1c0ef01ea2b0c53983e28333006c00b819891db20a46e84329897a292c1948abd163e23c214dcab505360a6411d863902f90ade31382b68ce327f433846cb95823acc365476989b2106a2d1c2d30605125e2728980886b136c24b434d95761a8a1a3c1b10819023e0bf8029011d06d6476891b036908467718f1b086901a61c2821080bf0d341a3885880ab017c02a81d280b701a402d81d28a5b0d341a38696879f08a41e74143904e0af4410814283db392c37681ec8a2b2acc22081a30b4614b206bc515156d035606b89af01aa10aa30dc0d10c3610aa032cabd069e01dc50580cd05ca01943b44a199576226c44c81dc94172af41a7807705c1280e59788408a2b163428a42dd94120b72308c6111575230e205817f0096230a014c17f005205da0bccafd02f1280618782e48ff721343fd82e893f7390c2f985f50bfe16e411c85bb09ae27de7738ed30fde20cc4fac3bb1cad27b655d85cf11951abe3578aba86b72af41ad84bb04560ba24f2c4f5157d08f611e819e93b338d430f88331d8e3acc3f78ed3158218341b681e493af0e544be4889930a1864444848e937f17d44d9c5ff03c9269e32b85408f871f0c55b49978c7205fa3f6c05f0fd9265603d80cc865f0cbc4bb44ad8c7e12b2457c8af1581264603b80cc927f06140c48639047e24fa4bbc4e5147525460be81150816175e55c879b09fd099e1338ac286bf0d7c2eb406180c2015418047ed957a01a43f6895092e716fc55a8ccf19ae21824b2cd11120e34b4370495180d2017c171494f8b26243445d494d84560baa4a2c9f313e205524a1c36712830924450493f92f610621cac8e30b7e335c4d28d1307660e5455b4391848a0e44496493d9dce24d626b874a925f2ad40bf83fd0c7108b655c879b045924ae32b80770aa901d603a86389223209c2b1483590f220d229cc1010a7224d2118c4cb0461240668f83dc8f170da41b188588e7b08a431c44379ba21e2a1abc3570e790e261c787e8811719b40458900870f10e41c48387086e2afc33f834f0679233e4048a09119d22ce4598abe91cf0624025840a91bb0b4c31f88e6919f1fac49088648def19a420c45d788a21bda2b2c80913e6111c37a43ff9d8e175a133c4d104cd08f6215823d07fd0f36558890d0a7a159211acab9022608d216ac29305a9023604683cc907f0d4433f883e9187041c0cf48b5847a0fda459c67f06790dbe0fc836e8763292c1d8453b9586292c29d48ab89b222aa295c52d168a14aa455c24911490d96486853d06c9223608987de907320e4561488b8cfe15aa444c36d1dc51bee763836d0df504e61498964826f04e409b4861831a2692044c4cf0111133606e806686df13341b741d19572134408981d08f032ae426887808fef34443fb897c84131e6c104400f899e003a0f2ce3509ba187c40c828303c904de09b819a8d8321e4360427b9a0e344413d8ab6909325442af453b8a762dd429b48479a7a1912412c23b0dd51926324819a89a72ae453f84d2902b25540ee44338f2210ca2eacab10a7218942b145359562175429a46118b9e18423fcc04306a2032a0c9c19315711fc62d6856e86930d241b188ea83232b0c53a81908f9b006400b801b0dd51f1670385e68f4f23dc2898ab68f4b2b0c1bf84cf04cd165e55b85970a2623da3ccc66d0f7622123c7c27112e11e2e6f2850112bd1dce1a486968edf137445c45a186a220fa1cec8090661093e486824e84b716841ce423984b608e23b1c5ff1c521a6c72187f08d871b0c55b4755834a0442392c4bd149624da38dc24b05fd1c5e2d3852e878f24841e340a981520dea389c44b0cb908c649589d904611976021865c8e1b0af426347018496230c182465f857a197c2a682cc8dcb394c14142b78eea0ada36fc7a11be11b0e2c9877902bd1afe59f839c882731842098c5e8d631a542bb427b8afe0e52129c25304f51a763dd85408c2f135446745b58ff225f229acab1121a14d41b044a1964a))) (q (ReplayFast.packedGroup 6 0x2adc55e8745084e135450481ee884f27942138ac0945f2ad4356473d958203dc09588af0e7a06da444cac11d663aec37e84d706d6222411c47db8fb62af2409c7cb156d1f6e18587da8a3717042e641338266146a086c10d1562173c559410d821a2aca2afc8fb096104362ec81dd021a28242ec85db145e2dd407a88130f52286c4f08031158104365398abf14ea2ae426d80a706ce29342af8a4709321ab455a810c949b17640ee410d957e09d4526810d158129360008abf06ce29244688abd04961432524cabf06ce1d3c3da86d0948f029c1a08abd0bb21ea40ee455f945e2dd424d83410abe2af244ec9e50a751c8655d86b68b3f167c390427b999e086400580c71a2e1724471899d1a26245c4d482650bca179c7038df10f4209ec4be44b591ee0f7444e84b48943388455e85c109412646558867f1321196655c879b0cb11a3e43c868e8487090c43f499f84ee18b433f807700e520d648688349337266c4cf886e887f09b427a843e925b092c3f3892c8217042c20483f8822304440cd40cf8236033a521cac3112220e20bcc17902ed1e263f78788887b2ae4268843c8fe329dc3f8409d861602740168abc8a3f2ad4666851f146926de4b289a890a71de44db47c789b6124c2a1473b866a09421abcabf06ae1a4a157c4eb055e0bea30ccac11d660db437e86190e75178e3e3858289d313a455a434790a61bd20f6c34703d9026e55a84fb05b6026c02c45df8bbe178c4018df0936b313408f8091136a267455d86ac9483341c4b24a3d8b560b524bcc9790335137e47184de8c4316b449086209447044c5114a3989da13c456643b990121aa21d7c3af077206da51bca37156d1fde68f8d071a921fda0a8c84d05c218e40628150946f15e455c48cb91962ada19dcabf0c5a0cea51accd713491c5e559885b0e2e0672519cabf0eba289e1a888b2942735244d449b584f635244be49a7957a045c3ea470b803e008400d8ac109661c2a3b9cabb0d590dbe278836e8cd70c1417f84890cd5079671a8e211c52390c4fa825907b20a0c3f7860b03c90d561aa877281a31ab455d40cb822e0b4c0f880db01a1022e065805d01151df63be89a701991d563aa8abb156a1ab23aac95301460e4455b837d0cfe1da409b8755088e03dc0db8639035a2aec57689d30dde1adc4c0416d8a7a05b2492cabb0f361582007c475001d1a966958d408bf3379428089b48883164c2fc43ef8882284a1f6c3ed07dd14ce04380830a662ae22eac6a50ba90e7e1cf8ac29153136c26a854689d3041c0c289ae844b0014010801b15622af41a58225115213a455b8657097a1de40af84410a91197e404865e90830d8c1bd47818a9a210202ccab9022600a43c081d100b22492512c04103120542509c7791425288e5118ab48db32ae43cd85ad0db1288e23a81768dbb13ac36986dd02ed281e68382308a8b29ec3d18a070a89055e42c8156931b0d9c4c643db956224343c983db0a45121e26d8486896b23bc25a4a2188a62882284c8ef0a121fca510c6470c7e0b4c020866c94370afc0ce87e70ada206c4114a138b1a1522501cab5031219b401283c0940312cc15c468592ae080419f868493fb27dc55b8375040127de25e84b30d551e3e11584e6846f08843c7421b843608da1ffc83310320a141ff49d795761a8a4e3cabd09661cd24d8cabd00f62802256c4ad02a1077e6f689a303be37ea2bfcd070afe25c6471899c927b25644d847899da6182c49e417390ca05cc436435f89de0d7a104cab312420822340c1cf0336087c4b842b9899e0ae21cfc4cf073d0f3655886810f12164c5a083cc9363144c3f98ab9000623bc0cf47c192961f020f7c6590cde07bc26349af956a05fc5728180909f2aec35141d3958613c4253405780ae018c0e9440d956a11cc089884e81a7103400181ec817b2adc52585930ae5025604a80bd01a62b324b6c23f06160bfa492c08f0212067a475cac10452101c38c4885867e1f622d2c5a50d51211613c8277108a18b2440c421079d1ae64ff8a0d0d712116087851a908321e4166451b8336146c2a747ff8f6a066a366c8790d991e0e56184b306fe099a3a8c4d106fe1ffa36ac7450da91a6e7148e430be617d42ff89f70d35075602b81d481d703bc07581dc87df0fbc0bb41df9346077c4408df88e932064250c3bb1ca5113e56184a1089d1c2e560837f079f2b040cf842b079d02ce08a811309fd02be05780b305c11aee3bc865489772554100891a86ef284c1bb446b912e11aa236c4eb0aae1eba22ecac1088e1082054c4f3015110e62c2854886ef24941bb42cf956a11a43a84251940621120aac24b0fd60c0a054c36904a100c616786a30d5a2ad4359844702ca2af455f845d157e0d3c37780310d46111c4e986b30d5a2ad425e84b309722c2c25d8ac310fa1aac26d80a909b62afc35184470d661ab455a84f308da0da419d88eb04a209dc21c80a7041607e433f863d1572043c32386eb14ea0ff2054c6bb16162afc1a786ef088e028c052851b0e162afc1a781850c7e061c3b380b1157a2afc3ab807709762c2c25c834f0dde1bac0aa818b10b2120c1a48363013202a2385c1b701ee03ec316867f046e067a35dc34910b206dc07e80fb0ece067c32b8077110a055222ec34f0e690e1e26a8458859f00c455e416581f6) (q (ReplayFast.packedGroup 6 0x12ae4018dec89533b4c20f43d1822e0c0a180c4d5060107464cc87390d8105a62ae89a50c62219c26f416795761ab203cc26304d210a4406875d0cfe01fc48d84d1157602740e88113156601e41e88921073606ac35186b703ba2724100816902ce208c43280430d66128c56084eb12021a24255845312d6059451c82c509520ff411380e6895318e4266819e87a301e41cd84290eba09a433f891b1576027419981d1156e134403f81ab00e6195c35186b70402010c359893f09462b0425e845312e101e6214875d04d219fc38380730cae246c2548ac109a2074455d809d08a62adc199807f0d46010c359893f07ae1eec03c84bd07a101e603c82668e0f2aec560875d120206ac35b86b503ba0a4c3f2836e89530dfc560426d9c3e2af476384c283a32aec55a86ac82f305e455a40dd9a0e2adc45e86d50a26347c4c7409d8eba10a4134867f0f6a2aec13686b70eba06ac49d8201156e246c3568ab50226247c359804309a209a433f8429157a0d0406e897300e600fc04e8a4b06821f640e88ac106fe1e640b083fc813b08fc04e82fe81bb2adc49d8abd14962aec48d86ad156a044c48f86b3008613443ae842904d219fc03f83510c722b041bf84a908a6071c0b287990d121eec0cf85930e0e00bc06e8650813b02b404e83f692e7195c039497187ae1a723ccc4530f3124ee2688429119a2b0248fcabb0d45246e4378ac09233072c0e6818090df2aec3ae890104c609b450481ab101a1adc1ef89e110522464504880d091221bc3f381dc9233246416e81dc9233203430b824b10462aca480cabd045612cc50548e38d462aea445cab3189a17442834845831a2692409c367003608ec2d1481186ce098c50a480f93b62ac21c9c4e50726151a402c18d131d1ff64458abe863306240c2898c862718e4189831910b110f60d2843c8f871b2c48347c189be263a3dbc8f5011a1eda3d3c37f05dd1e8669388468f2324ec55e477d823e269431888670b5d171e2ca8cd70c62147c65d85ae8b63171c2d846758b061b2c2e486748b67160c36585c90a0a16ca3a2c5830d96172448385b2844b007c11241e583ca2af2383c77d156d052e0a58aba8197032c558424d8b2a0932326ce090c99198670486608bcf38242f346ff9c0e19822efc7a10bbd1b9e3d08df28dc31e442ef46459a7e191236acd3f12f9086610c8d1680170864005420384063452365c2031a2d160e101800a85030a042c146c18502344a2aec8e30ab916fe47185be823f047c2ae406b962e01aa04dc09b1571016602c8ab484bb09745034681825e21120a3c707028d005600a899086df03d436a426184c21a02194c329158108c612e8230825711e41b740f3825603ca27cc89309f11a963518aba855f1b4c15746778b4e18ba16ec80f0f8103b607682dc891b03bc48d42ab8da60aaa067c0ff019d10766a48ccf04322ae468e841d11c619dc4b9848c8a9f031c66782190a9e238c4ce44ff999e086406384ff1a9219dc4d489710a9d1a4e44d87fc81232aec3518cbb0f56080c6a488e3012213fc68b86771352341c4b245b18b9216c233ac6771a0e26da2d9c9a90ced16c64db8676891b12344d44595823e16fa2a7cd171a26245a284c11310a1141655c8d1d0a261a920ccc95903321bfc28444ff8016345c2e444cb867e1d6a246cd171a561b8222acabb084f1e6c308441d9a3a2ae400585cb0b92144c6848d14881b146433f4341912e225455d81dc857f01ac46141ad84de06b20a5cab70b261de40a5428f8bea2762079c10f01e5084e55b85930f8501962658064837737946f680c8835b0d3c1348043051d063e75985ef0bea2014365412181aa2ad455c81f90226103402b842a821b16cc22a82128207048448c406b8cfa1c3a032c7a71201004e08680a71566173c2ed85d9168a2ac415f8abf145e0d0421385b115721a4c24d848d09e213b4035884f0d6a204455b8675157a0d3c2ca807705ca021c2b7874715822af40c783111562282c1178013002a0d3c4c8806515621b4c23189e101961acc36040658252019448f80cb000611340dd841d13be1f8c282406b95662afc34984ed09e2124c24c849b0b62029c2e78ab106820d9c51785d90bb60afc5a2810d0d4609d40d6885b0002066c035876d102501ae0958abd0a9e045427f818f02562ac40358103036e032c2268ac089ff11944ee84fe8a9f153c560450590e61412360c9f302c919d63b687ca835b2ae40d684d30cea1b9c4bc46939566173c55883410bb2176c053849f157a0afc08686931566173c55883410bb2029c24f8abd112a0772349c7cb156d16c655985cf15622afc2d885d90bb604341a78abd057e2adc3e5889503b916c60538ab30b9e2ac41a085d90bb60afc086869309362adc2d88a49157a1f2c44a81dc8b6328bc2b88ac08b43168455f442793ca1c521a0cab30bb20d0407a81dc86830d045598a2f0bb2176c2e7875f157e2ac435186b308621bd44f98a0903ba1f9c41183770f5227bc50d8ac1157a28ac2598165069e2adc4d887db033e193c165803d0f7611f21a0cab3157e173c5588b450bb2043405389e50d6a216c3a287a9157a0d042d886c1148e19f42134a479566173c55880a713ca2afc35a885b0f522af41a08ab70bb21d143608b45021a28240f7499f957e16c433e899e884f) (ReplayFast.packedGroup 6 0x22841808315063a21640bd82a7049d0cee29d86b4856723dc6ed81ba850f190c133424f9412202455c84d50b261de410281af0a66197c0af8a53066a12c4089805a812f2d142c9890d0efe0634340853f0ef214e4291879b1a3e2ae47598ac1041605641b684d9022637940bc85010da611a423984611dde025c5618f1d09da04ec6a484ff0572341c09889a90bca1b7c4c783c10f8a061c0c486390eca07a429984f70ace23dc3a9848b1bb606ec0f386ff0aba21641368e2b06b2253421b42239346341c1114237800207720cec76112d211020c7c3f10782133c189830482b3136428440b7822611d40bc400b80162af456087371566154c404879b0db613ac105800b157a18143098ab90f2e1e8c3c981310d6a02dc4a481590262052455f415992c60b7c3388393121221d42a883110a422b041f883ed14460f044cd88a7031221f41e740b7801638845598c4d0b2a1e6c36d8ccf19ae21143e18ac11a9226a4275820b157a2d1430286130d4613fc55c8cbb0b5e0ae42ef83a90262148435a85530a02202455f83bb1cc2044c51183c105be05dc36e8de50c7e3bbc23986df085e02dc78d818f1c6a27f41ba833f10ba12ec0ee85990ada2784417824e82932ae42908113078205dc23980b783122af431f8ab902262b04385819f0a66159c3a9837103ce017a03ac38b046d01be55e80f7092a18cc169400b8db6333c00587790b2601d45598b450c0a1e6c309860f189a347c2ca8cd7108a08643e185c9121a1a042a4877f023a14fc65d818d0b5e2664693818d1a3e341c4c7864504ca0acc68f818d1a0e263c5608ab91a9203742ef85e100de379428086df0f8a02dc25e8158816f2ae4560806f14122afc48181a71bca3c746a481c70ae23acc2c9890d0ef214e473085410ae61b0c07e84250cbe04640a487f311ee376c0dd8ded0cc217bc2fa80b7086e38ac7218e5710661fbc35a819d11e21ed440c8ebb050e3bbc09783850676111c0db845f0f1506760ce87c90e6e116a159c5e1158502de2b88abf08a621bc15980b7029917862388a4b02961ea40ce44a786821cca0acc4cf06fe129a03ac5931cc22afc36d8ccf0016082c275890d15662d14302879b0c1e313429180750efe2ae42ca811d0a7e031c08982190f8605e42e486d308d211d423984610a0220246f28eef0f362ae426c8593121a1de429c8ac1012e2b0c78e873706fe387c4da8a130e4a1b7c13285410d8615cc2f087c5085e10940a2818f1c6a23c415488d702b2234c411881b13c1025e2c984711496218c25d880102621ad40ee896b029a1a6c3c8850d0ba607cc4d580970d311a6e55d86b713021ad234cc24b0905133637384cc8d03243403a453b95861db429d465b912e14ea32bcd07131d187655e8e210d350e361c688ae81432af406285c706e1015e55c8083121e015c05045c792d607cc08b45679572135402a4495957a08ac25982e887e72af411584b305c10fc61f883f302f1111678e80131e35110642b81dc887f1b4c42a802c87a7187465d8168823f165408f8cd71976333c30e41d1989a2ac461b81d107a617440c6884513321b042838cbb0d32333a0e8c5c703a110e61a08a3a83a3333455a8c4d156230dc2e8850703a10f4e5588c370ba209321d8cd2701b90cb676386ff04da39041dd85ef1cae17d44198788857f08ac14542bb9d662b0428d85c11032396475d89bc8573352455a818d018e26642bf80dc849f0ba43ea82e31562195c48987790acd083e1d88abc83ab111c0b2413b86fe106a031c06303a904de3bc843881df18ac06f8ab080cf0624025806680eb1de42204053907a1abc267813b100e0e3c4f28001156a106c02984bd092212cc1e98abd15621f24286824b0fba24b43f484191572043c33f80ef0b2204bc3408075038103be55b89f1041e0aec0d186950cb615dc3bb8aba80a71abc55a813b13ca0ae415f8137049e0144023805301de2ada15fc43f15622ad44f2838f088e0afc55b8ab90af22aca077c38f099e2ac41a089e501de03c4100850d0f96092c33c84190b22071c196836901aa0332127c38f099e2794286824b0fd2043c3168590826f1f242678807071e27940008447026e20d4486834100a2069c55d8ab715721de4525824f0b26253c28b80bd02be0c4425284950552270c2584137826e1c8c286862d0496043c3f4443f957600c2211c62d0b210f4e07780f101ea12f425983d30f2104ee222838f084610fc09d46af8d5e1a921f7c3ef15611abe55f87a9157a2acc56086af0002200c3df8ac1088e1ea455e84b3070a00043ec8aed0cfe1bbc39e47d995821ea44f28591157a2aec55880a7158212cc1c287d9081e01ac55c47bf90221ea455e834f1576004c5608447025e059455e84b3070a1f6c37786eb0e7a07d44cf87be90232ac44088643146d20464f28a0090072b044f282790b211f663bc8ab68d5f2ad455d86ac8a37146c25043fb87ee2c941fd46838eae2afa285cab10ae615043418548827704ec3578ab483a326646718ce11566313428581d08897112c21f47b59c6a13723bac4cf12811ce656188990eb5179e3e284ab0bcd1c1e2e7877513f10c9655e885900be0c94172451f82d2147c65d464d90222afa318c5af131d0ce627083390c9a38a42ae45c7999a171a2aecec713f609b2266c42f0c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x17b421e84a90bee080475985a7012614c46838a311cc2263c78d85f5076a0d643d940b59562010c49482910a59024e3e68abd069e1d9c1b8818501f605943d78129078202d42288473012512a61fb8dd1157a0eec710818d1dde38d42598f1b1a0e39844c783b51bb205347208e5707fe0f641d68d4911ed10f66e88c391976333c26f8ab11c6a18f46a482b91a0e17f47308dd9029a263c6308c4d1c8223dc12b8e57075a13742db88331032185414283a50bfe12a21fbc7cd0dde1f6c39a863901f610f43d742e1957a12cc78d8513069e1bbc7108eef1c6a121c730825d03ea12046a485a111ee376c0dd84cd07b20b6e72089f507fd097622981650dd6053c1d3841a84672ac42298165157a08ac2ce834f05c21f6c39a8a0b0c0218cc05880f71409056e11f840707ed001e5258abf15622acc35a81310d6e1db450e86e3000e17642fb8a1f038e056c0eb824b13c5056e0038ab30d6e1ad43b685d90ebe216c2fb8b450c12278c55c8a4b0a9a1f7428b81a302b608ca0ebc1130d12106c16d810b083211cc01683af0312061c31c876b114d001e52586b70d6a1db43718a1d083604c45588ab309d6001c55c811303ae07d431e86550f7a183c31c883b0106016c100871b13c5075e0c68c390b7e32ec0b486cb0d5a333c26f8999122e001c18e8ab902b237945598abf02621adc35a876d14961b8c50e841b03ae374446a85830b92099437085010f8a153468f8e6115623bbc71a87cd0f5a17b430982011d6620ec2fa810d189a318412e8dd91bda268c37f8e4113b2189c21b4613956604c40038ab902b22afc35b86b50eda292c3718a1d0836075c404846d031a30e42df8cbb02d21b2c3568ccf09be266448b831d1bca374446a85830b92099437085010f8a38d42a68ab10f9a1eb42f68d1f057237646f689a30dfe390472b8e6110660a146a486128c4f35241034613989a056420d818d19763bbc06c8207086e2762236c46d030a03ec21ec94508ed075e55c811314961b8c55884eb06a21674021860103ea18f432a87bd0c1e18e441d808303ae287c21e867e800f292c35b86b50eda1b8c50e8131157e2ac4559879b13ce18f40ee8201143e1f343e581c714ca29c4404850d0f92092c20c8409080a100c4bd836906c621645668673109619b4003849d119118062ce8ab106a2010c22989290cfe022a24ac6d31001057655e8ac1069608ac24a8831061205722f0c3d91171033e69a80cf1a6503e607c80ff0f61046608c811b0f611696369896e815f0b8405780b10cd9132e55e82a909951666280842e8b1335242da41238246376a270cdd1075a138433045678d962904509428191ee2684140455991ee10da29fc3a9029a17bc2fa87628a671b642d2425b8e86096a296cab1035a192c3dc819a8a4301fc31c44b59872137c558898f0969142633f87fe87332afc1cb8399096113de234844b871e112a19dc33b1a4d13b61bf8634899716244498554889704bc2254443806e110a258c09d1165122e41a87c90f29117e22f85cf1565117e00587790ac11106525889111750c7e56189490d6a03ac4c040c189aa0d9c13a85710cfe23440cd823b00e601fc06280c1063d109656186290c4e0e4a1f9c29d053e0fc647385a287df0b4406e43859586112444d838487db2ae453f866e876304641f74385958625241f181dc8293347c0a44359829a202a19dc18d133105062ca87c3031a0c72091c65711ed04360918601028204342ac4333863a144c423431d9332093a034c27309ea01a218ac0a304c10236373833880832b0455e84b308a608ac1a58495041a098c04682890f6e010414542f58d6a258a172c3c1030e2ae408984d102f22b043858473096618e402a805b05ca017c29681e783ce0bd2128c22f04560942188c9a30cc1083e55e8891041d0c0610084ca85bf341c4b2428784d20872127cd1f1a4e195c322420d845612cc4264199957a0d7403b83f2831f22f40cc80dc829b3764266414993320ec204bcabf0ad608341a885228017398455f86db199e13ac5608eb3156618143cd8613189a2ae468f859519ae21143e1800b1c42025c78d86a31a9213fc65d89a9026216bc15c85df075205343cd8ab91586252410581310a421e4c5a287970f462024504811d026e07743f381490ce60e4c43a80b71045053636d8ccf189a16bc0c68abd1c42082c2758ec702b20db41e082df1bca062477785010a9a1b7c0f4842f13f638a44d18ded1bb623dc683898e8293082c16f411d95861a8c2b28809129204c43c98abd0ef200c41a786ef0ce60e4c48488750aa20c443418035018203140a686eb01fa24cc071409780162acc3cd86db0c26181455f820b09d604c40a4400b956631342ca879b0db6333c66b88450f86183c3098605168a002c7308abf09d6164c48686810efe047465d85af012e0cec27586db157e39840058ab30c0a184c3078c4d0b2a1e6c6678cd7108a1f0c5a28681023a164c486877f197616bc04b84ed09e2063c275820b0db62b04559879b157218145a28593121a1dfc55f800b09e204c41b183330a46192c73086130c1e31342ca8ccf19ae21143e18681023a32ec2d7809706ce06741a087a30f2e1ad4149824f06fe0f040c581870c721b1410d8286831f082c3cd81310d6a1e5c3d1819d0526063c55c84d50a66) (q (ReplayFast.packedGroup 6 0x18ba037c06f158108ce381856e80df16fc65d81690d9614146a489a9031a032455e83bb1c423b1c6f28ab90a2634747778e3506da01bc6e885010d5a235413d8ccf085e17b426f8e411332395c2da8dd91bda268c1ec8283050a17fc6838e61131e206447b841e844b3bbc73083fe83d32af41a789c706fe059424a86f880df2ac40648abd15722afc1a785bf197605a436585051a9226a42d9818d077638846f285131a3a3bbc71a84530b3a08ac6838d110d5a16d466785df0dbe166426f83a91c82263c2f68e5711ee376c0dd83d9026239840b282e107fe1cd41198a0b1e360124037819a8193032435141578d6a1adc0ee89810eda0dbc1bf868c821b225c4f340c981922b02083cc3915623b1c0f881f31a0e10444a389b2819335247308c4d0a023acc61c85bf197605a43658505135206345258ab31562379455c85131a3a3bbc71a86b50d5a1adc3b68ccf04f6279c50f86e309be0774100813b13320dbc3ee85b513421b7c2cb8ddb037637b43308e411a0e17c44a3828e8173376c6f680c8800b2acc002800b0ef2173c2b04061957a08ac22985cf0ef208945108a250c8e00d41ad837109ce067c25e84b9090e150403080fd06d20d8c0ab4005800a1a8a055cae103e607c41b38abd11ce11e423181170eae0c0c05c828d00cd01de4a48ac1101a0d9c55e834f0dde01dc40980070dd6239c0f881f308f2118c14c83d080ef041c0c281650b4a05f2003c813033d00165588abf021a2af41a7800712921ab455984eb1412200456081310dde059400280ab15662ac455f800712921ab40868a0910022b04002813102ca2af4730807706ce0fca055ce6100ee0d9c409874f0c9e067c37580ab081600f414b806680ef2acc5588abf000e01dc4a486ad021a28244008ac1000a04c40b28abd1d6614042a683bb1c4230e42df8583197605a436585c91ba2063466784df1332245c2ee8eef1c6a37942f283a90bda17d40c8801b01b2352415c8d07135237640a68ded1c82268c72b83d9106620643f78ebb1daa183444486150b6e3134032843683232af41a783bb1c4226647778e35138e1cd40f48f1b097a341c0c882d11a3e0c744c788d5076a16646ec8e411bda395c4d181fd90660fda002c8090262059455e834f0dde28242a684eb157219643cd8a750e2207bc4ef8727000a193c37581f50c7a1204304874f053e25420c5c08712f1053e0c3818b06ce071c0a7410d800e2524525843914c229b42538ab911521ab455985531666282440487a90d6a1bd433881dd10b60d044f781110c82125c19a8087021a12742af855080ef01dc56040b584c62af41a884530dde059411584c480ef2ac42758abf06b2192c0038a091566153405a8d49187216fc65d81690d96341c4b289a9012206343568ccf09be34442bf80dd0bbe01dc71083a91c6a2af41dd85ed0d6a07d409881fd06a23bbc22986ef02ca08ac40485010cba3acc14482c512ba379441187f30dbe092c3f3859903ba216c72081ab0c7a249472b8c4d0c0a347c12c84b518c2376c0dd894707b216dc141826b0fde3aec3a68f1b0ae2073c41b4359800e28245598ab1016a35242df8cbb02d21b2c6838965135202440c686ad199e137c688857f01ba177c03b8e21075238d455e83bb0bda2afc35a81f503fa203413186f51cc2379436f85991c82395c419828506b220346a48dd91bb623b441183870fce347c42d840e86b337b45608e611dde38d41ac85011d663c6c4d183f78fde17843a643879976063462684b486b315c448d407795662ac405a86b70d6a001c3b680770f520772148cabd008612b20a7c12b070e1d9418940b585222afc275813115822af455880430b3a249c0a782330cfe0e9c05a4291957e001c55981fd0d6e04c435a89490a761db456084d90c020dfc404823f044e101c21f88a483fb2ae42538abd14ea1e6c5588b330a9a0ddc50489df000a07f40fa863d09021ad430485d9002619340c984310322291423d41fd826218045604007800e1a8a088c76d1075001e0038ac080ef176441d860f0c79001e55982910aa6155c26c8ab1000e2afc55e834f0dde13ac0988077073617dc1008769035618e41e0820b0c7a1f34375866d085604a401b86bd0366044203bc131187216fc65d81690d960634559829102b2155c66784df1332245c6f28007157a0eec710836d1d8e2afc2758eef1c6a01dc0fa8d4909fe0ae468389a90bbe1b7c1d485990bda390472b81fd02622af41b68eef046612cc78d8e6110660a143d987ef1d6507f66e885011bb237b44d183d905060a142ff81fd1a92155c667840f1cc217f440c8c61189a0e940328ed306b107f668f8c4d1cc212d440c841e80ef155c26c8ab1157a0d3c37784eb0f9a024c215807710120fdc23686eb047e1da437b83a7074207f221ece6113b1107e21b83a50b6e3b4c30a841e86b310dc479841e85232acc55c879b0a2616fc65d81690d96141468e8ab1157e001c55e834f077638841b685830b92063476384eb1dde38d409886ad0d6e333c26f89991a4e0ccc1328809052216fc65d81690d9614142c185c90d5a333c26f818d1a3a2664693833304ca1adc0988ab315721e6c0038abd0776388455f8ab109d638d42c48d070bbe263c1d485ed04660b841cd85f7040218f40d589290a590a466e886e10752) (ReplayFast.packedGroup 6 0x6ec2f38ded0bda19842fa8e411cae20cc3f787b31e3612cc2b884b102ba0d04073405d9cc2031c6678cbb1872137c0c687ab0d96266448b8ab11a0e0b44199804308a625ac2ce836d01220d2c1dd84d9022637947778e3502b623a41188d490bbe1b7c0328ddb0376179c6f685ed0cc217d47208e5710661fbc3d98f1b06fe15c427d84b10d1201e42028a3906c61d3a01bcf1b1cc206b2016c6a315822acc0168037157a017444a889703b901762e78779157a02f4109890d028d00de559802d157a014402e8087010a11c401b889503b9017655e805d112a225c0ee405d956600b42e780510ef2195455e8593149628743b4806f12aa01743a986c3017a10b4001890d028901be50e85cf00a21de432a8131157e292c26c895b0ae2071c0df857903ae08d43a9824b034e126c36180bd101228cc3ac839d057a2704411405d821a0772016cabd15660144558802d010e021401b8340805b2af40168895112e077201bc83b006e25540ee4037943a2afc02884d912b6071c0df83e503ae092c4f1402d80fa2ac455e8ab3157e292c02884d90226001450e8769005a255c2fb80b506d201bc0d4812d014a00dc100883b024e017424484d9038e075c12589c905f5017641c816f021219b417f8639030e092c02e835505560be2037c07d00a22af450e87691c6a055c683836d031a32ec730806e82af2acc03e802d12aa2ac40ee8abd157e071c0288571143a13640d5819b048a075c09840b5956601f40168051157a292c05a81a902ae080205ac07d00a213640898abd143a1a243b48abf1c6a02d41b6818d1976341c730806e82df07d431e857302be15043d18175042e1c241de8664805b014426c8113157a2874344876915622afc002895b038e08941b48363005a04b401b81d704960bb40f3866d03e20aac34b84fa805b2afc55881bf038e15c40898643033608d40d581f7005a1a5c0b782f8844b2af455f895b00a2292c21c84d9022628743448679016a055c4f141e78c72061c42c86970d8a079a0dfc1c709b209140eb813082af2ac401b812d0af62af450e876909b2044c2ec883b024e1e1408481f50ae6195420a805b033e24fc02483c0821319b431c83210aa902d6558857109b20bf4122867f0af6071c55e8a4b0f0e190c11a81f703f20c5c05a407d95662af4086807d112a0772074c0e9033501f6086879b157e292c0288005143a01f4086826a80fb10e44ad8731021212241b483630a5e03a4016812d07ca021405385710e522ac4321819b00fa1d7a084c05112b615c450e8769021a042404181bf0c7204a40cf80850d5a03a40cd83e500922462084c10d149610e433c89e2805b2afc55881c709b2075c12584d902261a24356802d09f6101442c867a81d300040ee402d805a166c0ee40b5956224ac2a5406f8f5605a436589071a9226a43a28d1f1c3e2af46f28eef1e363acc3c28ccf09be263c0a485df0dbe06b41d485991c92392c13688ff127a0aca028c6a3157201442bc8ab280a32b040288ab91cc2129c55e83bb1c6a388465d87ab02d21b2c28285131a3a0634558806f0d5a333c26f89991a4e211c2c185cb04ca35242da85df075217b455f8eef026202d46e8814d1bb2390472b8833050a03a455c8051094e2ac40988a7515661e6c009863d04b903a678d8eb30fde1d3475d881907b20eb447b8d07131d02261bf84fc80a32b0455c806f156209241198abf15660d3c07486ef0112014478d8e21077632ec3d581690d9614146a489a90b66063471a86ad199e193426f8dd113321b842da83a90bda01bc71083bb1a92063455c85131a3a38d43268dd1029a37647208e57044a0f641d688f71a0e263a044c79b08ea029c20681310c7a0e0c08787cd0d8d014628c8ab104ea0d9c1248475001e0dfc0e384cf011213f4206819b0e5e0bf42018051019613c450040e9956608cc5588abf069e01bc1b382491572292c086826b08721ab444f872b10a2250c185830905ae0424087819f081a1b2437880cd026207c40f9802f02ae03a434b423395722af41198ab3021a09ac4ad889503b909ae4aa81dc846701bc55e8abf06ce292c124847515720d041bf84cf011213f439782fd12f6076c0438003022a2024559879b0bae0cdc5168a6514e21cfc34a8673093a0eaa037c6a300de2ae42bc8ab280df08cc037425d957a25242b2887d02ca1f3439a834f157d01be6a4818d19762ae403784a71dde3c6c5608eb31cc2097466786ac84bb1eac0b486cb0a0a26a42d98abd077638846f28ab90a26347471a84df133216d42ef86df0b320ea472085ed1cae17d441987ef0e9a3aec40c83d915661e6c32c87110f62268c0918dec84672ae40378ac10026129c55e8ab114ea25242b2887d06fe1f6c2108abf069e193c4e38ab3007a249409883d6835b2b041b68eb31bca3bbc0d6406f957201bc559879b0c210186098845300c21bbc148848704b906b62ef86df0b320ea44d640c99dde3c6c73083fe80df1a8c2df8cbb02d21b2c282818d01922af41dd8e2115722acc3cd8ab11bca001471a8d490b6626a455f806f12ae25542fb878503ba2494098863d0d6e333c2d384df133216d42ef86df0b320ea472085ed1cae08cc55e8ab11582167402189270cfe1c5c0d684890e9d08ce6e885011bb237b44d183d9044a3c6c5188a2d0466))) (q (ReplayFast.packedGroup 6 0x173c35d86ad00fa118423986d3005a00dc4048abf000a0d3c00e845113e6200440a839b0b0a1da40138003140603140f881170eae292c48686c308ce1292013c19f036204a4085842d049615cc4358a290b020af200ec165003a006c01e808a803b067c21582d3047e08a412f805d0609005e558802d157e014400286b50d6e04c40138083061e229c2bd824b09120da41b182ab01622b0403d830f003e007400b834f09b2044c377876d1302194c50e81c709f6147434481e7075d009e56080510226136401b8ab102623acc0168abf189a0db465d87ab187205a4365818d0d5a333c26f8999122e20242808dd115660eec7638de5000a3bbc71a8d49135209ec46a85ed0056014408984d9006e2ac4098802d157e313435b86ad0d6a2acc777820b004e1b4c0b0802f15e620041cd85f704021da432a863d03561f34375866d085604a442986bd0366199c0cd402f877638d42808de51a9209ec2f68dd119761eac0b486cb031a333c26f8999122e26a446a8eb3156206dc0b28d07057237646f689a30cc2390472b8259005e0c2c385876904520e6c1d389810fa900be61c8ab1031a32ec06c8065086e10f2013c1f903ee082c09886b70d5a1ad4558834f09b2044c0ad86390816009c228844d061a013c17c837f07460e843ea839b1301009e31c8ab1069e06dc0b280f7033e1bac01380490c7a00542ec80e8805701f4369847308c2015c2288801073617dc3b480810262044c26c807d0da6202402b880107361da431c83c108a2118423983bb1c6a14046f28d4904f617b46e88cbb0f5630e40b486cb031a333c26f8999122e26a446a8ab1069e3bbc00c8a03005e00ac02480d903ea07c44b0840f022e341c6ec8d1f009e26e403280e703be13841258e41055627d41bd82591cc207ac0834081833e04a40f18d07057203844dc80651bb2077c21b84e11c8239844df40578226136403e846108e61b4c558816500ae006c11f80610fa5015e5588165069e18e40cf86eb078206dc01e802f009207cc0f885c701ee00540278057033501862d1805d90f6230202bc6690d79013e21580d50d2e00ac42040378d4600b465d87ab031a2acc1dd805109b2044c6f28eef1c6a1ab466780c70d9601743bc85cf0caa00dc4ac8083061e31342d78e61133235242bc84ff122e341c15c89a91a3e0d0c02a80570ea6263c2ef86df017a1fb447b8e21092202e41d485991e360f642f682da806f2b040408ab300ba173c02887790caa04c43568abf005a1364089822b08a615e4027803707361da42108639033e0f04319804901ee192201bc02d077638d46f2805d156615e43568ccf1976014462685af018e06346a4814908a6018461b85d11a3e081c6ed8ded03a21eac3658907049e1b7c05c86611c82395c27f85df0bce17b435b86b509b200dc31c813b13020f64064403788a6018461b8051022613643568131156601742e787790caa01f455f802d0782025401b4081800a01440168ab3157e1ad435686b702620174040830f114e092c041857b091202c456081130b9e1de432a830f010615ec453824b024e08ac18780830af60d8c1b485cf0ef219541a584d9022602842bc8054824f0aac0bf40b19392273c43240818102114c5604081958202c461b8ab300ba173c02887790caa04c435b86ad157e00b426c81130b3a01f404083c1012a054c01b80f701f60e6c10087690356067c084c04903350256230847304560d2c012803b0856025401a80e707d61c62073c4d905fe021437b409584560c2451082d30252025445b403780a2044c26c86ad02622acc02e85cf0ef2195403e802d04562afc1a58005006e122408480b501cd0426369828b101a21a44148476806f1ab40638ccf1976137c0c687ab0d96266448b805d00a200b455f89930666313408984d902622acc2e787790caa01f42e8834b021232ec3d580c70d96063466784df1332245c2c185c904ca167411583bb09b238d446e863f0c660f0443180f71a0e012471088d104620f844588036821300d4181823f07d60f8431c83d50f31039e01a80e68103136431c81630ed225b41c18085010219a2073c1530f32218c25e82e8816b237431f87f481632acc02e85cf00a21de432a802d157e0d2c26c811301621ad435b877915820c3c3e8807b0dde00d44a685730eda015c2be8652816301842298ac081430bac17383f5130101865608043156601742e780510ef2195409886ad005a2afc1a584d9022601f4239846101161da41cd8ab3005a2afc02e834b0262010c028811309b21ab42e787790caa01f42398461011608fc002830b0cd61e6c01a87d10d6e1ad438589810a8e05bc030408b82ca18e4375815310c6028203ec15b132d017602e8ac080df05fc1eb852880bb2ac4098802d157e0d2c02884d90226114c2ce816500ba0294051867f0cd203dc49487690d1218cc0fa80b105a6067c2408529129a020c2bd875306d20d8c04a405d80a200b455f86b50d6e398435680c7199e32ec26f818d0f561b2c4cc89171a0e0b441998c4d012204c41dd8e3500ba0e6c1bf8f1b1302388415c81ac80bb3acc02e84731cc2031c6678cbb1872137c0c687ab0d96266448b8ab11a0e0b44199804308a625ac2ce822b06da02441a583bb1bca3bbc71a8769011623a46a482b903e601942ef86df1bb6) (q (ReplayFast.packedGroup 6 0x5a43658505135223543e285ed1d663c746838d110b6a37646f689a30cc2390472b82591cc220cc3f7805d9d662b046a48eef1c6a1ab43a68ccf1d76137c40c898f0ab2137202bcab900ae109c5594057958237946a48cbb0f5630e40b486cb0a0a26a46838d110b6a1b7c04885df00a20eec0c68ab90a2634740028f1d15863bbc71a8453096608ac5598c4d0d5a333c73084df131e23dc6ed80b91bda179c33085ed1c82187c41982850a023acc3f7874d1d76206426e894718c2317c40b80ef0f4d01460288ab9084e2aca022c7cd0dda242c48a87ad0c72059443c866d13e60112028ce351c3e32ec3d581691a9216cc3658505135201446e886e10752379446a8501085e39042f88eb3031a001455c85131a3a3c7477786ad199e137c4cc85b51bb237b44d18e290c3e096473082bb086e23dc683898e80a3387c7308eb31c6a32ec3d581690d9614146a489a90b662ac45608d071a2216d42ef83a9005a39042f885f508a6010c55e818d1572144c68e8de5000a3c7477786ad199e137c4c788f7017238a430f8e3d10661fbc3a68ebb1032394c376890b0c72000c098404f8c72000e7248e4b11fe05943dd83d7122a000c358404998722ac471a8e570c3e3924725890b11fe0a0405c40378b6a00be6838d10805b379436f85988057020c18787d6804f217c35d402586ce11d412483f0804709d403a85710c861422010c28900ce067a00bc3670476086c4684007830a053a002c05109b22acc55f8017000a04c4356802500a2173c35d8319022626ba002c6a300a2005c0108949004a2acc55f8ab1004600ac1a780050d5a04c4013805104162ac40128021157e0d3c011801706ce1ab4098800700462ac40108abf002e01441508076800f007431e8ac10aca1bbc0b287cd000d009e2748027090e26c4560800701561f32013c4e9157e0d9c4c6804b11ce00f4013847908c60a5c153808700ce0c0c07780db022e14ac0f98931068d00ae1a783190312061424389b1000d009e2e18319054e05ea012c021157a2acc01185cf004a25245258439101219cc1ed402580a2005c0108ab30046173c3bc86550d5a2afc471813109d22b042b28863036e06240a7831e8047014400b802115662afc558827506ce252452588a915821ea435a80eb063e07742b881ab03160442010c01700a20564560401d814e1d3a00bc6a30262202400e80230ef2005c5048949000a1bd40108ab306ee173c33989ef084a04dc0ee87e710d620844884021802e03ac50486b50dea007401187791292004c5598377004a28fc51580210b0a286a012c0171566008c0098a090dea00743bc8005004a1f8c3f381dd0b0a142a012c86b1042209c2b189390ac1008633989ef101d00764048ac1002e1bd435a802700462524028800500422afc33989ef004a28fc55983770b9e19042728335003900964a48a0913de27cc0b288a915660ddc012802b069e05943bc84b3138e038c0c4803d02a21eec4b8822f08fa17ac2f482cb108500ae38383771292109408e891d0725009e40480211579008e56088090262014426c80170dea0014028894914122ac401189ef0ce61ad42b28165157a2acc1bb8027002e0014028894914122ac40118abf1d662af435a86730dea27bc2b28165156639841dd8e351c4237942808cbb0f56160c0b486cb0b9206343568ccf09be266448b80251ba217742f283a90bda17d41bb8eef10ea21e41658191031200f41eb87bb1a920ae423e89a90dbe16646ec84e51c8237b43208e57134611140fe4027859a21ac244891d04961f9c0aa85a303ba216c31f803d0f9a18f43cb849709ca04f44b840258aca05945598377069e20a4166886b004a122448e824b0fce055404285a310b62884319863d01ee1e5c3ae87fd07260e2c10e4025859a21ac24489ba80472024010c0171292292c21c8a6114da001437a831f00262acc320867313de0cd4567801d923a0b3200bc6a3158200b44048ab3002e2afc02885cf0d761de409887930d5a044c002801d035e020c18788a70af6092c24483690556138c432817310da05fc5068875057a0cd427281bd0046057a00ec01d186e014408984d91566005c3bc81310b9e1aec356807d0da632ec3d580c70d96333c0028037101217440c6802d189a39842d78999122e264c1998021073612ec3b481370c46009c55980170ef204c402885cf0d761ab4002802d006e17444048abf003a313473080c7031a32ec3d586cb199e16bc4cc8917186e264c1998021073612ec09b8dd11bca235408984d900fa118423986d306da3b1c7778a03004a039401583bb1c6a14046f28cbb0f56160c06386cb0b92374466785af1332245c2ee85e50f8a17b475985d103c235242bc85610572341c0328d1f0c063764111843709c211c40f2402b8056092c49c85608057132424140278856067c25783f88047017c01a4021986e044c26c807d0da6202440089e1004a10ac0118021047e0c2c114806104bd008e36984d90c72067c1e081b101f610840a1815307020e0c1f588690046122446840259d660eec71a85011bca32ec3d58583018e1b2c2e48dd1031a333c2d78999122e17742f288d50f8a17b42fa8eef03120f0401287bb1a0e084c1188e211bb210bc6f68e411346276421b8d4900c90076028811309b22acc00b87790262) (ReplayFast.packedGroup 6 0x387c40485011a92379478e8eef1566109c29c86ad09fe39842f283a90066341c7598e350a02387c6e88de519761eac06386cb120e26a446a842f1c8217c42fa8ccf1a3e06346888d27117a37646f689a31c520aec21b88f7189a18c2019cd331a6a033c3ac870c803f387c6f2800d0a0235246e88cbb0f56160c0028d07040617241a985e507522acc00186ad018e0b7c4d488d5085e333c2138d1f06da063478e8eef189a16bc730898f057237640ef826d1d6500460dc8128800700347598e1f1bca14046a48dd119761eac2c181690d9617241a985e507522af40c68051000a3c7471a86ad199e137c4cc8917135223542178e410be2341c15c801f1c6a387c6f2800d0a0235246e88cbb0f56160c0b486cb0b920d4c2f283a9031a00444048abd15661ab466784df1332245c4d488d5085e39042f88eb30d6a39842fa8a0902622ac40028f1d1dde0ae46ec8ded134638a430f8e3d10661fbc3a68ebb1032394c376890b008a18e40fa8ae100ae000c4a58800803f376468f8ded134638a430f8e3d04b239847598eef10661fbc3a6805d1d76033c4778586802339840028ac300a22acc26a813b001a06346268e351c3e37942808d491ba232ec3d58583187205a436585c906a617941d482df135223542178e410be2341c5588abd1e3a3bbc4da8dd91bda268c714861f1c7a0ffc72985cd0ee639247258437199e23fc4d08064801b2024008801f0092282455f800d1566173c115834b0ef2114c019826f00760a2c43d88230fce077409b85610016181c166403380a22afc0068005158615c41158ac306fe1e0c0d386488023007c028804914122afc0068ab30b9e08ac0028ac309661de422985711236202432e887b1046092c3f380770ac204c4166860700c2122404b80a500e90036404801f157a387c03e8d1f000a32ec3d5818d1a92379478e8eef1c6a2acc2e886ad199e031c27f87c3135231342d781490bbe00b41d48e410be2003461b8207017238a430f8e3d1cc220cc1428d071d660aec3f7874d1d7620647298e491c961bb4485804e801b38d470f8d4919761eac03e801f0d5a031c3e189a909fe06346678049157e31342d781490bbe0ea40168e410be22af42c98d1f0ef200145618a0908a601442b88de51e3a3bbc1a881c71236010c683898f1cc23acc2fa8081001a004409680a50c9600cc51987fd02ca25ac275891509e212241b18e5710ca20cc3f187ef0e9a3aec40c8e531c7a38a41bf869701721c6447b8227127902060028ac300a2012455f801f157a15c448d8ab300eb173c3bc8a090ac2002c3d1808104961f9c03a81dc81030d442c984531046219424487fd0716087c4438205059501f600f84271565007e0028ac3157e0124504845300a215c455883511236007c11588090cba21ec559882304961f9c03b82cd09121ff41c5828680ef13ac32581dd00eb06ac0e7847f0335007e404801f1a3e00140248051189a2acc7308e1f1a9232ec3d581690d96341c4b289a9012206346f28f1d1dde38d43568ccf09be12d415c8ddb01721b7c2ef802d0bce38a47208e3d0be2187c4198285026201dc4858e5300e901de7148ccf1562341c021800518722824229818d1976379478e8eef11d2140415d89471a6634d4067893d0eb20af408084c680eb206475983a51d761d3200fc809157e0014561804900a215c4558891b0086114c098896b00ea006c00f82270cba0b0c04f82c101320c0c1b486c50f4d01d60248abf0d6a2acc504860103ea015c4a587e713c220a44114061957a08ac22980430fb60d740a8404988a6001456180510ae213541bf8ab3157e167402487790b9e0184259834b04560dcc21486431196158409886550076002c145880910f602d4331878f0912181c48687fd0a450186559804919761eac626877d0d96352400280511a0e16c46888ac305be26a426a813b031a3c747778e35157a387c0308e1f197631343be800500a22afc6838d11156601242138d1f1a4e1eac3658d490b622b0c16f89a90b3a13541bf81130d120db42b8818d1bca3c747778351038e01e473084b10ffa13c41b186ad03d6333c45e85af0bbe00b44c783a911ee02e41368eb280c330dc12a83ef0bbe00b41d48e410be239842138d1f0ba235246f28e350d5a333c1ee80b91c52187c71e83ff0b9a394c7248e4b0dda013e48288ff082e24f44a34049957e16740028ac300a213541bf81130d1204ec229857115620d440e380790cfe0124259822b06e6074c0d081a70c86032c1f2803313d22532024c005158601442b88abf0b3a2ac403c81c706a232ec3d58c4d0efa1b2c6a48d070b62344416f89a9156613541bf81130d120db47638de51e3a3bbc71a8abd1c3e398425887fd09e20d8c0f58049000a2b0c55880511cc2387c0218c39197631343be8d071a2235243d586cb05be26a426a813b08a606346f28e350d5a04c4667857f11d216bc06e802d1c82013a024cd1f1a4e22f42ef802d075239042f8804910660a142ff89351dce3b4c3f78eb2809f38d470f8cbb0f56341c101877d12ca26a42d885df075217c40218abd08a606340028f1d1dde1ab40988ccf00ca02e4714861f1c7a0ffc72986ed009d015e42d892480a31a8c02b8cbb00a200140c683bb1c6a14046f28d491a3a2ae428987ab0b06172c6e883530bca)))) (q (q (ReplayFast.packedGroup 6 0x387c1d48051157a3984419828506da3acc3f7860b1c6a38a471e8d07000a07540c68f1d189a011466786ac808b3acc2808de51ba238d42d7804f131e206447b8ebb086e3b5430c85b703fe185448580d8806b00cc0018715000900ce0018ac309ea2afa015c5b51a0e3442012c79b0c7900861e980c6800f341c1f74005800a001c55e8ab11566173c3bc890d004211ac2b04021800a001c55e8a4b1562164c29a814b0f21001e5588ab30b9e001c09b8003025e11a455f87790a4e1584207820b00162ae426082cf004a062431f8ac10c0e0df44ea89cd1272198c125887b114e1f4a003c0071572044c26c8003025e2afc5588ab30b9e11a4002877915820df422e87070d5a15843c98025004e1e8c0ee89d5139a00a4054817f125a0b4c49c88230a920cd401a81bd00bd001e5588427156500160018abf158613d41cf80051566109c5584005957219f42c88ac080071a8c3568ac10066000c0028ac3000e04c455e84d50056008201dcab10b9e04141d8402188ea239c01d4007800a2b0c01984d500062afc1b380070a4a003c23a824902261cbc4a183970c2e23441fd83e5009a02b431c86ad0815005e71a805c800f001c001800515862afc01984d51285001e56080211566001c2ec85db07be04c4001800515862afc0198571002e13543568a0903ba200400081650102067c15388e6800f04c400380211012352465d87ab1566059c06387c31352000c0028ac3157e00cc0118e1f09fe09d42b880731ba21b841d48d1f1a0e019c0288e611d6617d471a814d1c82376466781c702560d9c26a818d1e3a3bbc0228ab30c8228240b3800500662afc010800304ea2b0c0e3857102560d9c26a8779040a1adc32a856109d21e8c0058061135e01d41ef81ab0da225e40e2807680eb24342c988090ce620040db80fd0a8215dc5298967059607ec48e855110e223ec3804045822601d4105863d189a011425a8e57075a020a00bc57104ea135411d801704e20202041c8331c521fbc71e88fd0e9901d62748061135d01ce55f83150b41019e6678cbb09be0ae2010c13115662ac42e787790caa2acc55885cf0ef2164c56085490c561714356800515862afc001836700661354274807508a60a2401080670476089c4bd807307361c6203acab31562173c48687790b1e164c15b8549040a20240398561138a1e8c301819d06621b0c52988a30e7501ce4048a0915662ac42e7890d0ef2164c2a482b706c21714339880113c2209c4178a09156618a42c985cf0ef200145618abf00060d9c01984d50ac21e8c303800b12ce21c434e81550c720c6418d845a800f2b0455986ad084e000c5588005158600cc04280a7026215c455f827506ce135403a8af70396070c2fd897905fa01cc14d87fd017e030c0034075957e071c2b8827502560d9c26a84e900ea020c030823b04820e54321819b053201cc06187fc810b00145618abf038e00cc2b8800304ea2acc3cd812b06ce1354098863d000e020c57b81cb038617ec4bc82fd0cfe01cc14d80bf0ad5020e274882500e901860c4806081030d9c13a88d080fb10ac455401786ce135411d801707162342003c7cd000e19b203bcac309aa0304120838b0436156c2518639077e0f140db407586060bf445081cd062626ba030c31308b1017630f80491c81014671a85f10bda39041dd8e1f0299012637f84ab0cc100ce560813115662ae42138ab100062afc13a800515861e6c02485a1014e028c31e8032809338d46a48cbb0f562acc55c8427187205a43658505135216cc0c686ad199e137c4cc85b50bbe37446ec86e70bce012470f814d1c8217c455e8e61189a2ac42898d1d000a3c747778d07131e23dc1d68e290c3e38f441982851d660aec3f78a170e9a318462f8ebb01be18dc4c5404f9ca617347248e4b1216257c47f89a10b2d01260018abf000a2b0c1b387751566352465d87ab1572109c61c81690d9614144d485b3031a1ab466784df133216d42ef8dd11bb21b9c2f38e35077617b47308c4d1562144c68e8003000a3c745618eef1d6617d46838eb31ba232ec26f818d1c6a263c47b84e1075a390430f88330fde1d3475d881909ba095c6308c5f01be00ee25984750492133c1bf83cf08561002019c92904c1007e486848b0249000e3518003158100360c68cbb029231342d74003803e000c1dd800d0a02374465d87ab1a92379471a803b1566109c35680c709fe1b2c48385e5135223543e285ed1ba2379465d87ab018e1b2c48389a911aa333c68f8eb3077606340028f1d1dde38d46838c4d0b5e05244c78dd903be37b43308e411cae096401983d905061fbc3a68ebb1cc22062019ceb314121de440480051e3a3bbc71a8593121a398429c883300661fbc47b874d086e1dba01dc005001a14046e88cbb0f5635246f28f1d1dde0db435689b51a0e031c27f8dd9040625942f28ded1352268c46a87c51cc2140471a832d1d65007e0068cbb0f5605a43658003077614046e8818d1a9201446f280051c6a2acc3568ccf09be266448b89a911aa341c15c8dd91bda268c3308e411cae0eec71a8de50a0209ec2f68eb304b2333c5618f1d1dde1e0c3858c4d002210dc26e82830fde1d3475d8e611031004661c8ab1031a32ec03284b501b2004468f4003801a007c5048abd000624342c98779000a) (q (ReplayFast.packedGroup 6 0x39847598f1d136a1584016800b13f601dc714887b0bf237646e8804300f20342022cabf0062352427a8eef157a1c2c560837f1d8e12cc71080030b7e01ac2b88ab3189a015c35186b50d5a1adc06386cb120e26a4037833f008a19fc00081dd0b521214317404580061adc35a8abd1c422afc56084b31d8e0dfc385803109ea3bbc03584f11566313435186ad1a9230e42df80c70d96015c48389a9031a32ec66784df00de0cfc24d8149005a14046f2827b0262347c26881130d1215c40e3836d069e3984759807b0da6018c049801901b203a46838ddb0bf238a472189f50be620cc12c87ef0bfe3b4c77384d706d608e44c2848f0df63aec40c84a1086e251c480822b008a27aa03dc4d1158215c438581c706fe12cc1a784fb00b21024090809d0416033400a863d00f6216c31c83cf00020424205409d8242186a02bcabf157a00c427a806b09e22acc62684d115820dfc08986890b7e3524777870b038e063476384b31c42000c42786b7019232ec36581310d6a1ab466784df1332245c4d4806f067e02743e681f503e2015c3f2859b134d02765608abd00060274098837f0966024c4e481e8813b2af41a786ee8127248440486cd079e22040d888010772160440a406f9976333c26f8d490a023794560827b06da39847598f1d04ce0ae4683802d002227ec6ed80a480d716fc55f80311a9213d477784f11582071c1bf8ec70a02379455e84b3069e38840018ab91a3a144c559879b0d4624842d686b700421b2c2d985050bca26a41d486b50d5a01ac24d849314ee024c19f80f3016615bc00087e50b3619fc344874705d204a4065406d8d9a14ca035ccbb199e137c6a48ac106da388455e8e611d663c7415c802d01b602944fd403180621de4560837f157a20242598003091a01ac0188427156501ae55c845f126e1e4c55985cf0e0e24841ba80bd00ee1ad4100887510ee0cfc197403195820dfc55e84b3157e00c455c806d00d61642036c5bf157e2af456080311572341c1018d4906fe044c2b88d1f0e1606341b68ec70a0237941a78e211cc23acc7778ab3189a1a8c08f8845197626d448387451426179401683a902621ab466784b51bb606ec7148e4313ea17cc41982590fde17fc7698ee709ae0dac11c8985091e1bec75d8819094210dc0218453041a027425888f5042a18e435383e100dd00c656080310d462b041bf8abd09662afc385834f00da15c449b870f037204a40988ab3015e029c33f80250442213437540af80061adc35a833f15822af42598abf069e15a406281dd10b619dc012844301cd01b677785bf0b061a8c65d81690d9617245608abd0966000c55f8513031a14046f2834f1a3a141409886b50d5a1adc66784df1332349c04282650bca01b419f8ab31242024c3f2859b018a0ba42b4863f015d024e00185ad0f361adc35a833f0d5a04c456081dd10b61c5c29884eb004a024a062c7e50b360bcc174406d95822af42598e610786113c062806d1ba201ca060c80915822af42598453120208ac045858b13d621ec34f406d95820dfc55e84b3157e114c115806d11ea022c1f38215144d01b65608abd09662afc115827f00da0302075c24d134903a665d8d070969039e0d58571090a066a072c35107320cf421482b481c70ea42f740e183e21fe206fc0150335036e0c68ddb0cae23da03fc2a5053a15aa031c063132901d6268847504ea15c43a8807506fe02d411e849b00fd034622982be819332ec0b440c58cae0ed2061c6b7067d00d66e88034818309a40cc8a32817f1b3435440bd8f46158205ac275014102b649082fa8157248443640a9958629dc52140a58bf238a2050c63b0486066a04fcab9144601640268642812f27344ea809681333b1c6e88ac106da2ae42898d1d1e3a3acc4cc85b51bb217e47148e431cae20cc3f78ed31dce1d2c25f86fb1d76206428d843711ee341c4c7409790ca1f940ee40098f3a002204ac263141d022e1c68ac0810f15343128620810b2ae468e85130f41020e6e880731369020602680b680ef1b3c436824b0b3d01d656185190c861e0a039c5011bca23543e28ec715820db47598f1d1bb217e4024861d0a1e14fc39b8e1e80c307743f286b50526278a02fca4b0d85014e3cd81ee806723ac0cf400380061a92002c11308d213641fe888d07221d542c8827900e5000e001800500a6017c1c88ac1157e00cc26c837d111a1d54441824b083600c4030859104f214340398075112e077203ac0030066292c379407386fa04bc08986430e1e04cc29081c080c32afc3aa834909e613641be888d09de1014089868901a204bc3288859059d017e560805f00060014018405f8006014c089803300be00cc00189e5113a196c44a81dc80bf164455f827704f2018432181330356017a033c7ab02d21f0a030c65b0f52077202fc7a903b901766e88de50a0210ca029cabf0006001402980311581014e55c80331566043413586b700ba000c5608ab900662acc086805303b901764c086b4809f20fc08781da808b274416381ea806700cc35140359bb217e2019cac3000600cc234844b157d00ce01980351582000c2c88abf158619f44814035958237440198003025e00d455989b51bb232ec3d58ab90a26109c61c81690ace1b9c2fc80171a92160c68e85cb06a6379428085e50e6e) (ReplayFast.packedGroup 6 0x1a9406485b30bca0ea436585051352063465d892108ca144c68e8f1b00da1b5c66784df133216d401681230bf238a42ae8eef1432272c3ad400f9572144c68e85950b06172c3be86cb12ca177468880850dc20ea46a480450b6a23dc6ec808c801b025455f400580462acc002800311e20b740ee40058006008c55988f1000a174c0ee4005801e2b0455f8d071e3a05642808de50d46352465d87ab0b062acc00280150d9617240128dd106a61794011801100ce26a446a87c51a3e202427a8eef031a000c1b688f11cc23acc35686b703ba018466787e5138a2724006868f1046376443985f90fe61bfc2ae8e2b086e23dc4c78c4d0b5d0046356800f158205642808de5157e1a8c6a48cbb0f56160c5598005002a1b2c2e480251ba20d4c2f280030046007416f89a911aa1f146838d111e3a109c28984f51dde0dfc3b4836d1cc23acc667857f117a37642fc86ff0aba09b47158135086e31340084025957e0014560800f0d4615c4089837f09a21a2400183510b3a010c22980790cfe15ac17b8363099228e44b586b2800b2b0400786a30ae200946e88cbb0f56160c55f8d07040617241bf80051dde35240ac8de50006008c55988f10a0200ac3518cbb0f562afc0078ac11a0e080c1bf80051dde35240ac8de51566000c0118e61003a032416f867514261794041859d00d20392015c067135209942f2802b0ba60772015ce61136a01ca012cabf06a216742584021880a194200accbb02d1003e00180231566003c47882dd03b9003e5598ab90006008c4788abf002a12043b8877b0042003c33f82368043029c0018ab90f3623c449088090d6e082435a806110ba27240368823079629ac19a4015899e2afc00a8dd115820db41bf81c7031a000c5598ab90b5a1e6c2898d1d00463984759802509ea13c442780210af23bbc6a485bf003a32ec36585b31e3a14144d486e1006e376437385e7005611d413a800f03b6022408a80b301aa096c2ba88df0e82013c70f833911ee202415e8063199e137c683898e805700542808ab9157e00942df8d491566213c01085b31ba21b2c28289a90dc2379446a87c50006008c00e8f1d197613d47778ac106da06342898e611d6600ac6ec85f90dfe1574715843711ee31346838d1d0089018e50888da809f0d3c28c80de804b133c00a8ac106fe000c5598ab90b5a1e6c01188f1101200940ed849f06ae02cc46c88c7086a0f243e481dc804b3744560836d1d8e063455c879b0a263474001850f1cc23acc6f286a31242140465d87ab0b06172c0128ab911e220b435b40258e6e341c70f82030a0a17740b485e50ace0ea402e85ef0bea35242ff809909be333c508827d11be01b200ec8f104d620aa00acac106da0dfc7638abf038e06345598ab90a263474001802311e23984759809109ee3bbc267859d009e3794034806b09e2213c01085790d6e35242df8cbb0d9620b468385051e3a34444d485b50bbe31340378ac108a60d441bf81c7096608ac47a808b01aa018c00a87f906c61d7400e802480df387c01683a9098602e447b804480d72afc55c8ac10b3a01a43cd80030c222afc191836905ee0d8c031841880d32b0405184810cfe0f940fa87771251018e06a80e10d2d015e3cd85cf010d014e77384d71d760dac37d8988808b263c2d78849199d00c6223862d1185008e55f803115822af40118e21157a00c46a48ac115661a8c65d87ab1572032436585051352000c022816b083a063466784df133216d42ef83a90f3616b40c987470af230e41f684d30d6e144c68e8abf00d23bbc7308eb306fe1c2c0e4812901b6010406c80d3099a374462685970bde0eb42fa8e291c86341c50b82bb1e3a11144428705124901160188abf15822af4351827509660dfc23a8519008a13442b8864309f618d405a840d00ea282c0c48131075d01160188ac1157a2acc3518abf06fe01046e8870b06da01a47778cbb0f5606346a48e211cc23acc0018ab91a3a144c3cd85ad0d6e032436585b30a0a26a437083a90d6a1ab466784df133216d46ec86e7189a011405384811a0e263c47b83391e3a29dc2b787050e061a144424045957215e461c85ad157e14641bf80691dde09d40e38d49069e127c27880451e3a29dc24d8493016603cc374819b01aa0052022c7ab0b661b2c28289a90dc20ea468e8ab908ea0db40c68abf069e398419c859700fe03640388128806300c400180450ef22acc2e788cf00161582022cac106fe000c01887eb1412202455e8abf15661514076882310ea21dc02284d10d6a014c27a80570026252419f86f50c8227bc24b4057957e000c5608abd00620dfc55980ed0fd62824404882310ea21dc02286a309a238840608dd10e1616fc1e38ccf19ae21843658cbb09be06344cc89171a9226a402e86b500a613d477785011bca160c2e485dd0bca0ea42598e611d663c7425182b91a0e37642fc8e291c8627d42f98259057610dc626801080a71514259893706f2004c539833f0c8225da022c9210f022ae453f805280632af455f80030e1600c40228ab3084e1ab4490813100ae126c013837505ca01640ee87e5055d015e55f80311a922af4560837f008a2acc3518cbb0f561ab406386cb084e241c4d48e210a02379427f85e507522ae42b880031242173c3bc84f51dde0db47638809069e))) (q (q (ReplayFast.packedGroup 6 0x10dc04a8ebb009e1bf426b836b0472261c37d80130d6a025c50486930ac2050c00588e48117333c26f8ab5031a23dc683898e801f004c04b8a090ac2050c0074089956214d42d5882c80af2ae453b880915621e4c01d879b00ae02240d1808b036a1ae2043cabd121a083a017cabf15761ab40178abd010e1e0c5604087956e2ac455c8579156500be0438ab1157600bc0558ac0805f026455a8ab11576028c27a8ab700021adc7308de50a0235246e885bf199e01a4365802b06a617947778ab90a0a029c4d48ac111aa1f140178e1f09661e92055c37f04ce12f43614087958202ac05780ab15821e0c04c8ab1156e387c2c980ab1576028c27a8ab50d6e2b040008e610b7e333c03486cb10123bbc6a4877906fe0b7c13389a9097a017404386b505aa006c26540879bca14046a48dd10b7e2ad466780690d9600ac1a985e50752341c6888ab1006e38a401a80b3101235243bc851301ae22f415e80870afd02ce68f8d2700fe063c15c40af8f062af2055c0ab157a2b0425987a4815700042808de5014635246e885bf156a333c03486cb00560d4c2f28ab70a0a26a446a87c515622ae455d84f50d6e2b0477780991cc202ac0178e1f09661e92017c05d006e38a401a802f0b6902ae35a8a3c814f1ad451e40a39582133c466409995762adc0018ab50d59000655d8ab70146000404c8ac11562029c3bc837f0156248c29340ab8d7e2ad443f8ab30496143405240a780062ad435640a3956e0004558809915762b040518779121a164c268837f094612f425980a700022aec449888f03b9029e15685391565029647881dc8147000c55a86ac813f0b7429a86b5027102762aa88bf1475026e3e7844081332ae455b8ab10af22aca04bc8090de900060008aba803b05b425b4001956e00740008ab50d5900760018ab50d59000655b8097157a2acc35986ad1562173c1ba86bb03ba000455884550e16007204bc097157a1e0c560409795662adc55c8579156102562e0874881270eec28140638a061704419806281230eec2f740638bde20742fa8062811b01fc402408b8fe22ae2021ceb3157a38841dd8e290085022636c806c810f14f434840858d6e0bd2041c2030055014e02288f900a501ee61b807b156101fe61b888b156101ee5598c4d0ba2178a03cc9f106c901be47c806e80eb16fc28f40718432241a037cee71d763b3c022821080db248405f406781562aca031c0451d76008c0278062806f2b041b68eb31d8e00dc71a850f008717bc2818042802f379446a85010f8a2b041b68eb31d8e01cc00b40619dde135a028c6d31422026a00bc6df1bb201446f685f5134617fc00b8060804f3acc0138ac0808717d44198eb315823b1c1b68066804b0eec2f7850304b20092013c0430dfa135c00f8027047101a60c68a34807b007c11c4037806e38f42fa803d00d101ae0c680ea80d317fc419897480c3008c419806104a5019e022897480c73b9c11c84d7003d0186350801e804f0dac1b68044804b17fc419802711f208e477384d70049013e1d28ed4808b1fbc30540438fde3b5201ece431cb100de72085f08057160c2e440279e3616e2012cf1b0b75008e78e85b880433c742de401f9e3a16ea00ec475013d006e00f8ab0803302dc55a401581e20dba006c00d076500463838aba801b05a4360400580060014561800d129211241f1889b03b900360068ac102b22acc00880051586000c448895b12aa23c40ee40118022007401e8abd1c422acc00680051cc206240c680031242044c560836d1d8e3acc011812f088e11a41eb86ad005205f432a84eb0bb2025a008c01d0312202400681131566001456180030022009c3568375026200a40c086d309d61b3c41484bb08ed004600280111582341c61c85bf0406388400e85011bca02442f283a90032006c06c818d06da3c6c7308eb31a921a9400a81671976259466784df13520ae40168c4d00ca02e4714855d1dde274a008ce21003a14046f280910bca0ea455e8ac10036006455f818d001a0db476380051e363acc0128ac1000627dc115812f06be0df438980111062060c1638020804b341c2df82030d5a333c66b89a512ca352435289a91976352461c8d0701b237947308eef0d5a333c26f82b9005a27ec71480b9189a019200ec5bf0b0600742808dd11c4206346f28ac106da001478d8e611d663524352801519761b2c2e483530bca0ea40158167199e137c4cc8917135201740128dd90bf238a42ae8eef13a500ae710801d000a1a945608abd157e0d3c0c6836d1d8e3984759800313ee008c09781d50e6900960b386a50571008e2808de51ba235242df85830d4a005436585c906a617941d48cbb1e363bbc3568ccf09be266448b89a900ba27ec71485f90572376200ecabd158208ac2298abf001a000c1a7801d073610843b486ef033d007655e8abf069e2b044fb88b70e69004656186ab08a60f52007c00b0d9d00360028ac3000600344a4844907c6226c0ee400d8006001455c800d158629dc7778a190e3d003600180051572341c56086a5031a32ec008836d0e5a388478d8e611d66003c55f8003000a1cb455e8ac10a3208ac131845300d2197414a800c801f3744626800e802300145598ac106da3984759880900062ae43968e21158608b453b879b0d161ec46f285bf1a92) (ReplayFast.packedGroup 6 0x1a4365802b1ba235241a985e51a0e25944d488d50f8a017404885f51a2206344a9806d197615fc68f84df0012037447b8035086e38a42e08093012a1b940374007800e014c55b8abb0072202450480131565001e0038abb0d5900362df8cbb136a05a42b38072800f00cc77780390a0237940078d491ba216fc683808306a6179455a8ccf00d2080c4b28a1311aa1f1468888091562014c7638ab7031a001c0198eef15622aec55b8779001e2ad400d80390a0237946a48dd10b7e341c04183530bca333c034820312ca284c46a87c500b6398438586a3197626d40258dd9006a10dc2708e2b006e010a003cabd1c3e2434287805d15823acc73085ef06da17d42ff804f001a3b9c47c88330a0638a401a89b5000e0f3400e404f812e014c55d8039009e2ada02dcab100722aec00780331dde000455b8779156a006c2808de51a9237442df8d0701060d4c2f28ccf00d2080c4b28a1311aa1f14029849b0d46398465d89b51bb200d40248ac11d661c2c1b6804b086e38ac02685d3014a2aca025cab51a9200e4404809700a62adc0258ab715621154559404b9a3e002447b893d156621cc3f0892102621c72019cab100022aec55b8779012e003c55a801b02262c0c01c880900a62ad41c4824b08d20e3c0978177125e13ac0d782bd00cd006e105885f0ac1003e0078abb00661ab2007cabb158620240298ab1156e1de448685930a6a22445258537143e0b643c6801b09f2003a019c0331c422aec560836d1d8e012c558805315762adc03e8ab280971a8c012c0390a0237946e885bf156a333c03486cb005601c42ee85e50752063477780531576398455b8eb3011632ec26f831d00ba009471482b9006900ce55a8469156e014c55d8ac106fa2ac404b877915860224089803901162024223812f08ba05e401484eb00660af436789c3139609444fb82ef009628642a184db00b601541714097956e2ac455c84551565023e404887713fe1b3a029cab3156e2aec0018ab515621de42e7879f0ac101367638abd1c42024404980950bea20cc0294009956a333c0044033835e16340194039956e2ac401c89ed156500e601c8abb009a00040478097034e06945588ab70ef2022404082dd014a2aca040cab50102028204bcab1156e2ae42bc8ab2811f00e40268ac311222adc55d85351562164c4ad878d0d0a2aca026cab71576000c55a86ac80332ad400c804d0c861464560408795823acc043408990be1952043cec706da009201ccabb0d5a2ac455d8ab7157e2af401c877900022acc22a85cf157215841058ab5003201343218519158100e655a8ab115762adc001808915722b0439082f502b100766278c371562137c283801d1975003601184d7007900260c687c080032adc55d800100062ad4356400195761ab40008ac315762adc5588097010e2ac40008abb00722adc04b807d189e2b0c0548e21011e00242898c370b7e2ad466780690d9600ac560838506da3b1c404808b1d6639843c98eef1ba21aac3518673147e32ec209818d001a153c42385dd0dc201741d480251c5200d46a48960812f2ac40008abb156e023c5618e61012e25540ee83751565025e6f285011ba216fc55a8ccf00d21b2c01580710bba179455b800100722aec5608ac3070a0db4763808b1d663bbc35586a3149632ec710818d09be0ea418e805d004a38a415c8034811f2aec356800115762adc558808915722ad455b800115762b045618ab115660dd404782010919023e0ac83e303b9022e5618ab1157a292c2c9853514862244355855504021e344628686811301f455940878f1a255434981dc80fb2b0c1ba86b50d6e0c02025cab31586000c1ba89d3009500e655d86ad15662ad40008ac3156e2ac455d800306ea173c01c87790ac2002c0ee89cd0fca02b2036cac314ee274c036403980722aec55b8ab11566173c3bc879b0ac1012e39c81dc8073000455d8ab7156600e435685351562164c5618a4b0b9e2ad400186850d5500e655d86ad157a2ae455f8ac1156a044c1be846f04e60d9c183807d00960ac401c812f02f901de5618a771432150a036cac30a861ad4061400f801e068a02ccab10b26292c2854057956a11d4014808f085622d2017cab1157a021c2c9890d0249004e01d806c801f164c154809a80032aec3568013001e00bc4f28ab715762ac4268838f00022b0431a805f15790006007838f0026134401789e5156e2aec55a800300022b0431a804e802700bc55b8abb00022ad40018ab3045a015a007cab7157600bc5588001001e03fc02c870b00262aca02ccab1156e00bc3bc8abd0b2624341a08a4b02e1004e55a80030ef215e42e783e902620dd4490856100b2077400586d30655003e55b8001005e2aec55a880900062ac43bc800f00022ad40098ab7005e2aec03b8ab3093220240018ab10ef215e401d83e9026201440364077956e2aec001802f0002134402784ed1581013e4048ab10ef22af40438593121a0d045258ac110f2006c081837f00ee255c04e4013956a00bc55d8ab70006004c1168ab280272adc0178abb156a000c0008ab915820db47598de50a0237442df8ccf00d21b2c01585050bba17940448e2107522af42898d1d1dde2ac4730818d0ef2352435189a91976017426f8091133217d42da80351c52024c41980450116)) (q (ReplayFast.packedGroup 6 0x248400387eb14122ac422f82fa80172ad40b34009957a2aec29a80031576001c55e8ab311e20b5407a801c80072aec0018ab50d59001e003800900022afc01484f71569002600486ad1575002655a8ab7003e001c55b803315722ad45598ab11576173c3bc8921002e158401b800b0d6e1ad400a8007004e352461b8c4d15622acc2e88ab50066347c667807f006a2ae45608ab7001a341c00786d500262aec2e78017006e379436f87790ac21e8c008800b0076000422986b5124216fc00486cb120e00ac13285df06fe0db47308ec70456091c07e80210b2623c400e88870546150421887e5032e29640b981fa80433acc71085010041005655e801d05261f940588014803f000c55d4017986e16fc5588ab30ba2313400486cb0066241c0158ab5199e01fc55b801304ca009c6a48d1f006a2ae4560800d1a0e003c36a85df06da3acc7308ec70f062af470f850f002e2b040198ab902b22ad200bcde5005a038c2fa85ff004608e400f802511f220cc281818d069a32ec103898300710036558800715761de455985cf06fe00cc55c8ab5022613441ba849b001a1aec0ee856103b20d0c359800b00ae005c4908431064d009e61b85bf15622acc2e88c4d00121b2c019890700562ad4667807f156e004c132800715820dfc1b68eb31cc2347c01a8ab91d8e00c455e8e1f0a1e009c683800f12422aec2e787791a921b542ef856100221e8c005802f156a00cc0ac8ab8805f00b401d80e30bea17fc0118253003e009447c88330a0602ec07c81190e4a1b0c28a402795822adc0188abd15662ac455d85cf0ef2009c0174031800e0dfc55f8ab500662ae42688ab300022ac41a5863507862aec214803106ea173c1a286b70d6a077435d81310912080419f84310fca15b440f871c80772acc4908de515621de42e7898311ee033c22b803b1012023c2ea82f0806300cc55c8007006e2ac2010c311017600c404980208073140405d40378ef206940d3801b010100d6004833a80672acc5588455156d00c61dd80e2804317d441988f9008a0084012803c80532aec356402780be2ada010cee700410096773806080473bbc011401d814a2aea00bca0900a1004e0048140801f023403d400d8d6a2aea003cab7000e2aec35640079586001c0068abd1122290c007895a801b2b0c558800715660dd400687210401003655a8001001a2b0c0038abb15662afc558877907d201f41a58ac10456114c3558329059203dc3ae8047007e08d2006cac3000e003455e88911486256c007cac312aa2ac455d878d000e07744708686801b2afc559800115622aec3bc8ac3156a04c40038375158208ac0068ab90112114c35a86b703ba08044fe833f12b61aac45b8329001e248421887e50e3a207c2b6400f869608ac55a8113135e04fc3fd80d0801b001c5588abb00fa2aca004c06b00e9001e5588ab31576173c003897f156d001e55d8ab500062ada000c0390a02379455d8001001a35246e885bf002e341c04183530bca001c067800f00a62afc27a86ad156a333c034856711aa1f1400980351bb237b433086a3197639847598eef093603fc08283b7003a347c00488f7086e38ac0128039002e2adc55d8001001a003c0298abf09ea1ab40098035000e033c6a48d070d4632ec00e8d1f001223dc21b8e2b0a0237946e885bf01060d4c2f28ab5199e01a42b388d50f8a37646f686611cc23acc777849b0122024c2fa8833004e3aec04a8e21013e2aca012cabd1c3e143c031401d95622adc22a8ab2802f2aec0298385001f2aec35680390a02379455d8001001a35246e885bf001e341c04183530bca2ac455f84f51cc2001c777849b156a333c034856711aa1f140098dd9006a012402186c3006e38a47158e1f086e22b403c8cbb004a17445594013936a275a007cabb0d5a2aec0038ab1156e003c5618a4b0d85003e71080390a02379455d8d491ba216fc55a8ccf00d21b2c01583530bca003c0c68ab70d4632ec26f8999122e26a446a87c500a6022c7778e6100ba021c71482b90069003e4e98abb001a2ad455b809700a6022c55880070ef202240898469087600a41678ac106fa2afc0d889f7079e2b0c3558a4b06fa13bc2798a1900ee1f1c02a87df080a0c92006c00d001e014c01c83c71565003e5588ab700722aec029800d156a117c4678ab2801b2aec35680390a0237940008097001e35246e885bf1a0e020c1a985e51606001c0678053156e2ac455a8ccf00d2159c0068ab1156e00e455d80070002025c00780131d662b041b68dd11bca30dc2df8ab5199e01a42b388d50ef21a8c4da80351bb2012465d818d1dde39842808d491a0e020c1a985e50f8a046c5598c4d0ba2173c0328059086e0072006c0311dde398456083c3157a164c00680170a221fda018c1a5034e0e3c5608031157d009655a818d199e341c6a48007019e2adc61b8ab111ee01940048c4f08aa347a00ece2b0099004e55f8ab5034a069c2118ac0801f2aec029838515761ab45618abb000e2ac455b800f1c42292c361400f9d8e003c5598ab700a62aec560836d156201f43518024801f2aec356805315762adc0458ab115762b0c0038ab700be00e455a80971562014c55d8007156e2b0423481130ef2022409780ff005207b41b68ec71cc2033c7108eb30a0237942df8ab5199e) (ReplayFast.packedGroup 2 0xc55a8001156d000e55d86ac800300040028aba80032adc55d8001000e000c04240019562000422a8ab280032afc00580091582003455d8ab90006059c007800700021afc24c8040801f2ac43bc878300360062005c00b00062ac455d80071566117c467400d801a00240ca8000801b000c0058abb1566))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008100400a000000408000000000000000080008400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008100400a000000408000000000000000080008400000410200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100400a000000408000000000000000080008400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 87, 103, 171, 178, 205, 207, 218, 228, 235, 250] 0x40008100400a000000408000000000000000080008400000410200040000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)

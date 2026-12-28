import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10d1b3)) (.fork (leaf 0xc21642b849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1521a414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10a20c02803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1171bf)) (.fork (leaf 0xc217c2c851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e474879)) (.fork (leaf 0x1a626c4a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1e43b837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1a2334648c5)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1842e855) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23d45a875)) (.fork (leaf 0x18e29c47887) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235469895)) (.fork (leaf 0xe21bc34851) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xe21b41882d)) (.fork (leaf 0x15a2a452825) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ae32463847)) (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1b22844c889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe218428849) (leaf 0xb9d6c2d6)) (leaf 0x1622b4558a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(bitC h 24 1 0 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 2 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21842c819) (leaf 0x121892))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x110a1f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3205c0a813)) (.fork (leaf 0x1c629451883) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1c619431823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2644a885) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1d638c51863)) (.fork (leaf 0xf21dc3a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb3d60234)) (leaf 0x2e0580a914c29044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1842f857) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1962ac4788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1d638c35863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d21e438869) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x64048)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23a4648a9)) (.fork (leaf 0xfa1d43685d) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xbed7623a)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 4 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21642a819) (leaf 0x120890))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1121ed)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1f43886d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb21240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822c450841)) (.fork (leaf 0x380400610bc16028020) (leaf 0x12681c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xb0d5a2b2)) (leaf 0x1622a452829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1922a448889) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e21c436851) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x19a32c2684b)) (.fork (leaf 0x16a2b452825) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x42004)) (.fork (leaf 0x13a26c4981b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x10317b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbc571238)) (leaf 0x1622bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 3 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe16c2981b) (leaf 0x122894))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c476871)) (.fork (leaf 0x3105209411822042882) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1b635469853)) (.fork (leaf 0xfe1c43782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x14226410819)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa33462885)) (.fork (leaf 0xea19431845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16e25c49817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11b806)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023e47b879)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f236464899)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1da374668cb)) (.fork (leaf 0xde1ac3184b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1422744a88d) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc1d7c23c)) (leaf 0x16e2d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 5 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x16a2cc52835)) (.fork (leaf 0xb215c24819) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1e23b45686d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3a05406805)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x2023045f8a1)) (.fork (leaf 0xc21742c821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a62cc4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ee1e43b867) (leaf 0x108609264))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x15229c44829) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1f43085d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15226444885) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ea35469895)) (.fork (leaf 0x1e21c437851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xa213424845)) (.fork (leaf 0x1ca2a452885) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c63847)) (.fork (leaf 0xf21c434867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc788c1)) (.fork (leaf 0x17627c4e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xbad6e238)) (leaf 0x1da2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 3 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x17e2dc59837)) (.fork (leaf 0xf61742d853) (leaf 0xce595242))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1101ef)) (.fork (leaf 0x3105209411021441004) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62cc558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x19a32462845)) (.fork (leaf 0xda1a432863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023fc778df)) (.fork (leaf 0x13a25442815) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da394718c5)) (.fork (leaf 0x1f21e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb55632c4)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1be1842f84f) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15a27446885) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1e43a865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x13a25446885)) (.fork (leaf 0x16e2a453827) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1d63346584b)) (.fork (leaf 0xde1b435863) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf3)) (.fork (leaf 0x1422744d81d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc0d7a2f2)) (leaf 0x1822c454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 1 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xf21842c849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12223c0880f)) (.fork (leaf 0x1822844c821) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x400608be1782c050040)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x10ea1b)) (.fork (leaf 0x16a25449885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1d639471863)) (.fork (leaf 0x106a0b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1842f85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623c45883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be35c69897)) (.fork (leaf 0x1e21c428831) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x10c17b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xbdd742e6)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21742d81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c458871)) (.fork (leaf 0x12e23c43883) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1b634c49853)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x10613f) (leaf 0x15229c14827)) (.fork (leaf 0x16a29451885) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c44819) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x134838))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb8569236)) (leaf 0x1d62ec5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x10c15f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d4748d9)) (.fork (leaf 0x14224447889) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1111d9)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423807) (leaf 0x2023c4608b1)) (.fork (leaf 0x1622a4538a5) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1422744681d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3785f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc3d8023c)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 5 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x16a2cc52895)) (.fork (leaf 0xc21642b819) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1521a418829) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1dc3783f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x9211404805)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc588a1)) (.fork (leaf 0xc217c28821) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1622a453829) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742681d) (leaf 0x123816))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x19222443885) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e21c437869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ce32463847)) (.fork (leaf 0xee19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1b22844c819) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214424811) (leaf 0x11c808)) (leaf 0x15a2ac5282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x17e2dc59897)) (.fork (leaf 0x1b216424819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x3105209411822042804) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1c43786b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1a624c29813)) (.fork (leaf 0x1c62cc538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1c619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2744a885) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1f21e43b859) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb45612c0)) (leaf 0x1762bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1be1842f857) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1181f7)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c64899)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422805) (leaf 0x15229444885)) (.fork (leaf 0x16e2a453887) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1b63346584b)) (.fork (leaf 0x1d21c434849) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x70060)) (.fork (leaf 0x1422744d88d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f23a454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xbfd7823a)) (leaf 0x1822c454891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 1 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 4 4 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1ea2d452835)) (.fork (leaf 0xb215424819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1c43682d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822844e891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x20230450841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13a25449885) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb1d5c2b6)) (leaf 0x1d22c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ba1f42e81d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e21c434851) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe21b42884d)) (.fork (leaf 0x15a29442825) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21a432849) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x5a034)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10817b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbcd722e2)) (leaf 0x17e2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d84d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023c474871)) (.fork (leaf 0x14e23c44887) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69853)) (.fork (leaf 0x1de1c43784f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x19a31442845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16e25c43817) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xb7567236)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fe3045f89f)) (.fork (leaf 0x10915f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15e23c4580f) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23644c859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1622b4548a5)) (.fork (leaf 0x1101a7) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61ac3182b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1422744a81d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1f63ac718cb)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xc2d7e23c)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 2 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642a849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1c43684d) (leaf 0xf35df258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x9a11406805)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f841)) (.fork (leaf 0xc216428821) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1e43b837) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x119882)) (leaf 0x1622a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfa1742a84d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1922a444885) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0xe21b434851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xc216428849)) (.fork (leaf 0x16a2b452885) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1d239c648a9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x104151) (leaf 0xbbd70238)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 3 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x16e2cc53837)) (.fork (leaf 0xbe16c2984b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234464851)) (.fork (leaf 0x1de1c437867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x16e25c1b817)) (.fork (leaf 0x1c62cc51883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x19231442845)) (.fork (leaf 0xd219431845) (leaf 0x12789e))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023fc6f87f)) (.fork (leaf 0x16e2644b893) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1f21e434859) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb65652c8)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be1fc3085f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a2344280d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235464899)) (.fork (leaf 0xfa1e43a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x107145) (leaf 0x16a2944a885)) (.fork (leaf 0x1ce2a453827) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1b632c4584b)) (.fork (leaf 0xda1ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e07c)) (.fork (leaf 0x1ba2744d895) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 1 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1b21842c849) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x14622c42883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1f43682d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x15e23c1780f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1c619c32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x101133) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1d639c71863)) (.fork (leaf 0x10c177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a804)) (leaf 0x3a05c0a914c29044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be1842f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15626c4788b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1ca38c32863)) (.fork (leaf 0x15229c51827) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21c434849) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x43)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4648a9)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x11d88a)) (leaf 0x1e2304588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xd259d244))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18e23c43883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1b2354698c5)) (.fork (leaf 0x108a0f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15a2ac1682b)) (.fork (leaf 0x15a2a452885) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1422644a819) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1f43d85b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8d6a2d2)) (leaf 0x3542e8570ac1562884502a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xc217c2e851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23d46c879)) (.fork (leaf 0x340580a012223044010) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1e43b867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1d22a4538a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3346288d)) (.fork (leaf 0xe21b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1201c02803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc458123c)) (leaf 0x3643c85d0b616628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 2 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1141b3)) (.fork (leaf 0xf21842c857) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc3785f) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3205404805)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x118a2f)) (.fork (leaf 0xc217c2c821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e46c879)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x107607262))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1d22c4548a7) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1842e84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15222443885) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe21bc34831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a452885) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce32463887)) (.fork (leaf 0xde19c31827) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x14226444819) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214424811) (leaf 0xba56d2d8)) (leaf 0x1622b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 2 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf216424819) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x117183) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3a06c0a813)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1aa334648c5)) (.fork (leaf 0x1c61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1f21e43b875) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb4561234)) (leaf 0x3a05c0b015229852088))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x112a23)) (.fork (leaf 0x19a2744688b) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x130830))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf21d434865)) (.fork (leaf 0x15e2a453827) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a424829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x6604c)) (.fork (leaf 0x1422744d895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a464869)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x11662526c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xbf57723a)) (leaf 0x1e2304588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x16a2944a835)) (.fork (leaf 0xf21642a849) (leaf 0xc958b240))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1181ed)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b42682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x20230458841)) (.fork (leaf 0x380400610bc17028020) (leaf 0x12689c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13a2644a893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb155b2b4)) (leaf 0x1d22a452829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ba1f42e84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1922a44c889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1b235c69897)) (.fork (leaf 0xe21a428831) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc21742884d)) (.fork (leaf 0x1ca2b452885) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21c434865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xbc5712e0)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x17e2dc53897)) (.fork (leaf 0xf616c2981b) (leaf 0xd0599244))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e23b458871)) (.fork (leaf 0x12e23c44887) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1aa34c49853)) (.fork (leaf 0x1de1fc3886f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15229451885) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1ca33462885)) (.fork (leaf 0xea19431825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11b886)) (leaf 0x1762ac5182b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fe3045f8af)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x11e22c4380f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f236464859)) (.fork (leaf 0xfa1d432835) (leaf 0x131832))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1422744c895)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac3182b) (leaf 0x12b826))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc257d23c)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 5 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21642b819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da394668ad)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5a09406805)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc50841)) (.fork (leaf 0xc217428821) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x760d419813) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1a626c49883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x119802)) (leaf 0x1d22a453829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1842e81d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x19226444885) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e21c437831) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x19231c24847)) (.fork (leaf 0x15229442825) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e4788c1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xbb56f238)) (leaf 0x15a2944682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 3 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xba16c2981b) (leaf 0xced96242))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x114a27)) (.fork (leaf 0x3105208c11021441004) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13225c0c817)) (.fork (leaf 0x1c62ac51883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1aa32462885)) (.fork (leaf 0xea1a432863) (leaf 0x12781e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023fc7787f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1da394718a5)) (.fork (leaf 0x1f21e43a859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb5d642c6)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1842f81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x19a27446885) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1e43a855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x19a31446885)) (.fork (leaf 0x1ce2a453887) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19a32c4584b)) (.fork (leaf 0xf61b435863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x7c078)) (.fork (leaf 0x13a26c4a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 1 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc216424819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14621c42883) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1da1f43684d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1c629c528a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x400608be1782e050040)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x110a1f)) (.fork (leaf 0x13a2644a885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ca38c51863)) (.fork (leaf 0x108177) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb355f2bc)) (leaf 0x3a05c0b015229844028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d81f) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x60040)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23c4748a9)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11d80a)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x14e23c43883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10716f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10b13f) (leaf 0xe21a418829)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x19e32463847)) (.fork (leaf 0xd219c31847) (leaf 0x128820))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1b22644b819) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1de39c718a7)) (.fork (leaf 0xfe1f43d86b) (leaf 0x10f617268))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xb85692d0)) (leaf 0x3543a8570ac1562884502a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xc217c2e859) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f23d474879)) (.fork (leaf 0x16224447889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x10a175) (leaf 0x105603404))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15229c52889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374668c5)) (.fork (leaf 0xfa1c43686b) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3783f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc3d802fe)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 2 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xf21642b849) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x1521a414809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1c436865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11221404805)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742c851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1a626c4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21dc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023e4788e9)) (.fork (leaf 0x1d22a453889) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfa1842e81d) (leaf 0x123896))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1111f5)) (.fork (leaf 0x1922a444887) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc28831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x16a2a452825) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19231c43847)) (.fork (leaf 0xee19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x11c888)) (leaf 0x1da2b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xbe1742d853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x3105209411821441004) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1a233464891)) (.fork (leaf 0xfe1c437867) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1322540c815)) (.fork (leaf 0x1c629c51883) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32462885)) (.fork (leaf 0x1c61ac31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023fc7b87f)) (.fork (leaf 0x1aa2744a885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf21d434859) (leaf 0x10c611420))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb4d622c2)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfe1842f84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x19a2744888d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b899)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x19231444885)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a424829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x73)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc057923a)) (leaf 0x1e2304588a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 21 [17, 5, 85] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 1 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 4 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xf21642a819) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2744a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ce39471863)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb255d2b8)) (leaf 0x1d22c454829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x15623c4688b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1e21c434831) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ca2d452885) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5b036)) (.fork (leaf 0x13a26c4581b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d2394648a9)) (.fork (leaf 0x10a17b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xbd5732e4)) (leaf 0x1de2fc5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1842e85b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023c468871)) (.fork (leaf 0x18e23c44887) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1de1c43782f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1c628c31823)) (.fork (leaf 0x15a29451885) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1d239c718a7)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb7d68236)) (leaf 0x1762ac4582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x12581a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47a879)) (.fork (leaf 0x19e23c4580f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x1ea1f43a835) (leaf 0x104e02262))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1131a7) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374688cd)) (.fork (leaf 0xd618c2582b) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1ba2844e88d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc357f2fc)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1ea2d459835)) (.fork (leaf 0xf21842c855) (leaf 0x120810))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10e1ed)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1c43682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11e21c07807)) (.fork (leaf 0x14227c4e899) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x202304588a1)) (.fork (leaf 0x380400610b816028020) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1a62cc49883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xb0559232)) (leaf 0x1d22c4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15222442809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1b235c698c7)) (.fork (leaf 0xe21b428831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe21a428849)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x112201)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x102a03) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 0 1 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 63 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1ee2dc59897)) (.fork (leaf 0xf617c2d853) (leaf 0x122814))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23bc74871)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1c43784f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc216410819)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219431825) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea394718a5)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb6d662ca)) (leaf 0x1d62ec578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1be1842f81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b446885) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x109145) (leaf 0x1d232454889)) (.fork (leaf 0x16e29c51827) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da334658c5)) (.fork (leaf 0xf61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7f07e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e88c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 1 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21842c819) (leaf 0x121812))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3043085109211421841802) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1c43786b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x105133) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ce38c51863)) (.fork (leaf 0xf21dc3a869) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a884)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217c2b84f) (leaf 0x124898))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19626c4788b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee35c69897)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19e3346584b)) (.fork (leaf 0xf21c434829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc3)) (.fork (leaf 0x17626c4981b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23a454869)) (.fork (leaf 0xfa1ec3685d) (leaf 0x115623444))) (.fork (.fork (leaf 0xba15429845) (leaf 0xbe57523a)) (leaf 0x1822c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 4 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742a84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x18e25c47887) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe21bc36851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ae32463887)) (.fork (leaf 0xee1bc33863) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1f43d83b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb956b2d4)) (leaf 0x10f1ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xc217c2e821) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x2023e4748d9)) (.fork (leaf 0x1a625c4a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1e43b857) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212423845) (leaf 0x2023fc608bf)) (.fork (leaf 0x15229c52829) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43582d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2a04c02803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x138840))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc4581300)) (leaf 0x3643c85d0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 2 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9c5f242d585a20b5616a8bd285a30b3c168c2d117710b3e5d882cf854e2eca0b2c16518bd00a601482cf85c60b3e16982cf808a0b3e17282cf85ce0b3e16a82cf98e60b3e63a82cf98be0b3e01e82cf98ae0b3e08b82cf987a0b3e61582cf98360b3e60582cf97f60b3e5f282cf97a205965e2816596262f1a08bcc5f022f30bc08bcb27186100f662f803d988a00f65958c46805300a401ec2e5007b011401ec2e3007b0b4c01ec2e7007b0b4401ecc5b007b317401ecc45007b311c01ec165007b2f9401ecbfb007b302c01ecc1b007b30ac01ecc3d007b30fc01ecc2f007b30a401ecc19007b302401ecbf7007b2f8c01ec03d022f2ee408bcbcd022f045c5e2403d976200f601e8bb282cb0b540b2c2d102cb2f440b2cbd302cb2f1c0b2cbb902cb05945d94029859e00a6171802985a600a6022802985ca00a6173802985aa00a61688029858e00a66208029988600a66178029985600a660d8029981600a65fc802997f600a65f6802997ca00a65e8802997a600a65e28029977600a601482e9973a2e8a172c2e705cb0b945f342e797b60b9e1548bdc859f0b8c167c2cf18590b8e60f82e380063082167c2d3059f0b3c60e42d3981e0b4e1558c10859f0114167c2cf18190116174804585ca01165fe804597fe01165f6804597ce01165ed8045808a2f72167c2cf05a70ba460042cf85a60b3e1678bea85a70b8c169c2d317b10b8e17382e385c62f0a173c2ef05cf0b9c5d742ef9f0e0bbe7c28b9a85d30b3c174c2e517d10b3e16982cf859e2f5a169c2e305a70b4c5e042e385ce0b8e1718bac85cf3e14173cf8317310b9616782e585aa2f52167c2d3059f0b3c5df42d385c60b4e1698baa85c73e0c171cf81172d0b5616782d585a22ef2167c2d3059f0b3c5d442d39f020b4e7bf8b9485a30b3c168c2c7174d0b3e7bf82cf9efa2e4a163cf7d058f3dec5c842c385863d0a162cf4105872b9c79f400b80163892160c00b1c450afe0058e20857b002c70f42bb8016387215cce1b00172b7470c40098012002e5b0800a856f002415bcb5f0015001e004800796ba002a002c005000f2d6c00342b5800a0ad65ac800685670014159cb57000d0ac600482b1966e002a001c00500072c9400340018002000e58f8002855f0004157cb1d00050ab600082ad9636000a155c00105572c6400142a980020aa658a8002854f0004153cb0f00050a9657482a595be2bea151cae705472b7457c42a195be0a865748af6853f2b7414fcae715e90a764fc800a853727dc005428f93ea002a146c9f300150a2e4f8800a851327b4005428793d6002a142c9e900150a0e4f3800a85032704005427d937e002a138c9bd001509ae4dd800a84cf26e40054263936e002a130c9af0015097e4d5800a84bb269c005425b8016096e4d0800884b3002c12cc99f0011095e0058257933a0022123c00b048f266c0044245801609164cb8008847f2624003423b930e001a11cc985000d08ce4c18006845b2604003422b92fe001a113c95f000d08964ae80068407256c00341fd92aa001a0fdc953000d07e64a8800683ef253400341f59292001a0f9c943000d074e49f800683a324f400341cb9276001a0e4c007039324e400241c7800e071e49b80048387001c0e1c9350009070600381c1926600120dcc007037324c400241b7800e06de497800483671f5c00141af8faa000a0d5c7d3000506a6396800a834f1cac00541a58e4a002a0d1c7230015068638f800a833f1c74005419d8e36002a0cdc70b00050636347800683171a3400341878d16001a0c2c689000d05ee343800682f31a1400341778d02001a0bac67f000d05ce33c800282e31964001416f8cae000a0b6c63d000505ae31d800282d318e400141678c6a000a0b2c6330005058e27a800882bb13cc004415589de00220a9c4ed001105462638008829f130c00441438982002209fc4bf001104f625e8008827712e40044139896e002209bc4b3001104d62588008824b12bc0044123895a002208fc4ab001104462548008821b0024086c4a7001503c600480f1894a002a077c00901df128c00540ed801203b6250800a81d70024075c49f0015039600480e5893a002a070c42b0009037e214800481bb109c00240db87fa001206cc3f70009035e1f9800481a70fc400240cf87de0012066c3ed0009032e1f3800481930f9400240c787c60012062c3e10009030e1ef800481830f6c00240bf800a02fe1eb80068177001405dc3d5000d02e600280b9879e001a05bc3ad000102d61d5800081670e9c00040b1874a0002057c3a3000102b613180008157097c00040a984ba0002053c259000102960d380088147069400440a18346002204fc1a1001102760cf80088137067400440998336002204ac1770001022e0b78000810b033c00240818196001203fc0c9000901f6063800480f7030c00240798182001203bc0bf000901d605a800080e702cc00040678002019e056800280cb0004032c0ab0005014e00080538152000a028c00100a3029c001404f8002013e0528002809b0004026c0a30005012e000804b813e000a024c07b0001011e03c8000808b01dc000404380ea0002020c051000100f6027800080730134000403180960002015c0490001009e0238000804b0114000401f8086000200ac0410001) (ReplayFast.packedGroup 6 0x149c226c51f05451116433889c887f216456c443d8d2e10f635582a088770f6c21dca550877292c21dcad708772bbc21dc32507890b861708ad68873264421ccaed0873114c57144358afe10be15a842e82ab2bbc0aac60f02ab055421ac5270545053636d814d829a2b62219cadb08671c4c44b4431856a10c62c9842f88c20ffa1c4c56507132cec2af438795c20e1e1c38389969e0e22216c861113910ae20d8ae088531044214c405053d109e2df8aec883b2b6c20ecac7083321bc44e40cd95de03360668419819e184a20bc973082f25c409741e78ed2079e0f38ad6882b3b4420ac0051da50f2e3d983ca88270c641a6440f95b6103e0c9834482ab183c0aac1550c2506fe0df8818881b2634206c98f0541102e55f8aee88131e9c15244078fd620721fec08f15a10fee54483fb97122a121fcc7eb10390fde03b83f781ba031a116caef045b2aec116c22d15810fd60a782a287e719ac48043f192d60fc64b182a080c7018c1f8c64f15a1037608b80dd81b2037606e829e82a7054c1f8c15d0ac50fbe5a9811682eb05d415043ed87860fae3b382a487d31ac441f43e793960f9e4ea82a487cb0c341f2c32706c10f8e28783e184de156a1efc62d15a10f761e48ae487b7295c1edca4f07b72b5c1edc59515dd065e0cb8ae487b3111c1ecc44307b32b4c1ecc67115c50f5e3a783d78e6a0a921eac1cf04910f4e2e083d3952a2bba1e8c251079f084c1e7c21b05450f3630a8aee87971ee41e5c21707970a941e5c2b705450f163098aee87872b5c1e1c75b07871fb442043bf912e2b6a1c5c38b15c10ef65208ad487733de47c442fd85fa3a721dbc2fd1d350ece17e8e9887630bf474b42f585ea35821d7c2f51abd0eb617a8d5c87570bd46ad43a985ea35621d3c2f51aad00a60148cf082af055c66e43a582ae336a1d1c15719b10e860ab8cd6873f055c66a42e585ca32da1cec2e519690e6e1728cb287330b94658439785ca32ba022c04519490e560228ca285a30b44643439385a232120adc15b18a10e460ad8c4e81d303a461a438f81d230ca171c2e318490e361718c2285a70b4c60a438185a6304a0acc1591809025e04b8bf286f3025c5f842e785ce2f821b8c2e717bd0b3e1678bb686df0b3c5da42c7858e2e921b6c2c717450dae7bd8b8e86d32ba4530436795be187a1b2cae70b2d0d8644e8ada807f00fc568435f8fd60d7e1ab83598b022b5a14ccad9053316fc14cc21305330a6418343578fd60d5e3fb835185be2b5a1a7c4dd066d0d1e56a83398e76206219bc3c1066f143c19bc2730ab50cd656a833586320cd6188833595ae0cd656c83358fd6206a191c75906471d8415243218eba0c863b682a486171494185c52d05450bf674982fd80023a5217acd5305eb0abc6aa411789222b92022c2d1008b322c022c045022d0b5608482d582160b5656b82d5853e0b5635b82d585660a82168c15b05a30b54168404585aa01160228c5882b703a40adc15b186d0b560ad82d585aa30ea074cc2f01d330c4071c0e301d32b4c074c6a901d303a456842d198aa0b4663582d198da0b4601e8c4e82b7056c168c2e3184d056e0ad82d185a6305a0adc15902b70b446034159812e05660ad8bf4812f2fb404bcbef0127025c049cad3012719b4049c09315a100a60ab80298052337a0abccd102af0ac466940298052055e022815785aa055e66681579976055e178815782ae0566637815998ae056662c8159988a056661c8159822a30ba0abc2e502af00a40abc15b02af0b440abc2d302af0b540abc2e302af33340abc2f102af333c0abccb702af0bbc0abcca302af32240abc15902af2fd40abcc0702af055c17acc1705eb309c61d42f1997a0bc665d82f19662317a177ccbd05df32ec177cc9105df2cd4649415782b6055e168815785a6055e1718157997a055e65d81579912055e645815798ee055e63c815798d6055e62a815782b2055e5fa8157980e055e60b8157984e055e61b8157985e055e618815782ae0bbe3718ad282b331e40accc7702b332f40acccbb02b32fb40accbef02b30564177c6e515a500a61728029805232e2172ccab05cb0ab4656402980520b9616a82e5808a0b9665382e599520b9664882e599260b9617282ef98720bbe62c82ef822e0bbe64482e998ee0ba65998c78822f045c63742e599260b9664882e5985e0b965948c30808b0b54022c045187d0b5616a82e585c630a216ac2d505cb0b4c60c42d585a20b561728c088053056c01442d182b60b4616a8bf682b7056c168c2e717c5056e168815b859e056e163815b979a056e5e7815b978a056e5e3815b976e056e5d1815b973a056e5838b9e805300a40adc2d502b70b940adc04502b70b8c0adc2d302b7323c0adc11702b731bc0adcc8d02b731e40adcc7702b72fdc0adcc0902b730640adcc2902b730fc0adcc5902b730e40adcc3b02b730bc0adcc3102b7309c0adcc1702b7301c0adcbf502b72fb40adcbef02b7056c174c6eb15a5045e022811785a2045e173811785aa045e172811785a6045e1718117807a045e08b82e982ca0ba661e82e9979a0ba662b82e997c60ba663882e997ee0ba662982e998120ba661c82e9983230a2022c04505d30b8c6154045808a0ba61698c1a808b0b94022c04518150b9616a82e585ca2fea16ac2d505d3)) (q (ReplayFast.packedGroup 6 0x24c0d7cad1035f2b640d7c7ab035f1ee40d7c1af0bdf073c2ba41af95da06be56881af95b206be3d581af8baa06be56d81af8f7206be13c856e82df0a740b7c28902df0f240b7c3bb02df0f040b7cae102df17b40b7c5e502df2b440b7c5e702df0a6c0b7caed02df2b8c0b7c28d02df00240b7c25b02df095c0b7c5ef02df10e40b7c52d02df05bc0d7c671035f17540d7c56d035f143c0d7cadb035f15d40d7c5eb035f09e40d7c747035f06ec0d7c1b5035f07340d7c5bf035f22740d7c56f035f0a8c0d7c4d9035f06bc2f8c7bd0be327842f8cad70be31efc2f8c7990be31e7c2f8c6210be3191c2f8c1f10be31dd43b945ef853a17be14485ef879217be1dd85ef95da17be04985ef8a5a11222f6caed0bdb2b4c22345e78de2179e379852c860f0c1c57645e3907e2b5a183c3070bc72b4c22345cb95b2172e43085ca860f0a74183c289060f0f24183c3bb060f0f04183cae1060f1794183cad1060f2b8c183caed060f107c183c009060f178c183c5e7060f17b4183c093060f19c4183c6f1060f17a4183c56d060f1fa4183c575060f154c183c1cf060f06d4183c1cd060f2b54183c2a3060f12ec183c89d060f15bc183c81f060f0c9c183cad9060f176c183c3070bdf16fc2f7caef0bdf21bc2f7cad70bdf161c2dc45ed853a17b614485ed879217b61dd85ed8a5a10e22f4c56d0ba5179e14d85e7853a179e14485e78792179e1dd85e78782179e57085e78bca179e56885e795da179e0cc85e7851a179e13985e7869a179e2ea85e78f56179e56c858c8bcb2b8c2f2c66b0bcb229c48345e395b6178e139840e8bbf001415045db8fe2176e14a8ad68bb306d42ecc1cd0899175e39d881e8bab15b42eac2730ba7143c2a745d18dca1746373852c8b9f207c56a45cd9ee23dca2e5c7eb087d06660cc85cb8e2e2b6a2e4cf4d0b930f6c7a745c39e8a170e1de8f468b831fac0ee41e1860e2b620ebc1d703c3078415145b78a2e0a8a2dac2730b67143c12845898b122bba2d8c55f0b6304e42ad45af99e616be3b48cf48b331d94579454f8a9e0942272c4e50b33278c570459795c6165e48285979702240a2cac41b0b2b01a4093458f8c4a2b422c6c3110b1b0c342c6c3130b1b2bbc2c6cad70b1329342c1438b870a0e2e582838a8b0b0b9c04b458395822bba1bdce2706f722d471443739c760dce71e837386e60dee1bd8af08af7229c5684579886e15e622085798a9a15e614f84018802045a2bbcaed088d15d612585759682094a2b9cac315dd09d613a85738fd22b6a13cc2790ae7143c126456f95aa15be44e856f908e207a2b6c7b90adb087456c452d920a2b8a193c3270a59158657684368aab1cf42aac64d0f31153e585824c8a9b11642a6c461053d128e3a184a28a8b064c2a0c52b0a8310a429dc4fd0a77041c09445398ca614e64f0879883bb2b5c0eec8611081021656c808586060216042830683ab07740eac1d5054513f627484fd824e13f659084fc8a6f0a5440f433191ba0cc64738af2864f0c9c198c86915b10c7e18f8331866214de56d852d90e22b5a295c0f70a5303540984525916e149645f84b68a470164291c0f5025514860a48521829a0a7a0ecc1d90a43076c578451d90ce226a16fcad705bf0a5416f451b93fe0a9219cc33915a9146604f8519842614661ab8ad88a2b07c415145098e0e2b4a282c6530a0b25c436344a5894a2b5a280c0d509fb039c14f44f989ee13e62e58aee89ef2a5427bcaed09ef172456c44f593b613d61ed8a8c89e713a4278c41f15c913be06384ef81c213be03c829e89db2b5c276c2dd09db1fdc276c29515b113ae4b984ce89d304a4274cb0302590b7616e8ad689cf21bc273c86709cf2b5c273cad909cf0a5416e4305860a2b62270c1bb0491136657784d9958e136652684d990de2b02267c9d91509131e2898248898b12e457744c395ae130e3f584c390f221021c1c38315c1130656984c18e0613065b88706897f0c441a644bd943212f650a82a4897715bc40c42db85b62b5a25cca1f0973288415244b78d9212de3698af2896b2b4c25ac43d096b0a8425ac6cf0e050fae3ad83ea8967038c40f427f84fe12ce3ef834489632b44258c66b0963229c31244af943612be50b82a4895b2bb421b44ab95ae12ae19882d889532b5c254cad909531fac254c3ed09531eac42d44a784e6129e287855a894b1fac56c44a38d4a2062250c44d0ac507162148ae4836306c40e2c1c508990fb656b83ed87da210224fca4110311276352849d8e86207a24dc2730937143c124442592e610962128ae085b30b6456b44998ebe12663ec879e89231244760448f891e3c4224bc4911d8512562488ec48927123c78944919d7a124615a8ebe891f3c34247c2b71e1d10263d5840889070c64241cad709070c64241c31109070c7c241cad909071fac41f448195ae120643084818fd6120636c8481887a12060fd848183f220fa20ac4151da911e620a8ed688ef105476c446d9dca11b62368ee688eb3cb423ac5331e5d11ce430847390ce11ce434847395ae11ce57784738b020b620fac55b03eb157c0fac11f089905de56981778dfa05de380817783ea05de0bb82a088b710dc576445795da10da229c3db08a72934229c42f15dd114615a829e889f001c25a4197832e113e389812e889b) (q (ReplayFast.packedGroup 6 0x38c093456f8ade2b6a365c6530d95193e34e864e8a3b147456d44a389462b52273c32709cd127624e8ad489ef10b456d43f987f22b521b6c4f706d91cce44e8ada886b10dc5724403880610d2068c00301a10c261848ad886070c0c56c42ff85fe2b6216bc2d715ad183e3078aee8e5f217456c472d91362b6a395c89f15b51c3644c8ada855b0ab4386472990aa2b62393c85715b10e161c28ae08e4b2aec57747038e062b4a01dc03b15a100de01b8ad08e4720f456b472190b62b6238fc84315ad1c764208ad68e37207456a471990362b5237fc6ff15a50d961ed83648e1f2424571470b800a262a384c90315c51c1e00489fa8d23000c34842d581f20b52382c8d315c105f6156817c87ff0ad41ff46118c222bba180c30115b1185e30b8aee8e0323645704369800e26ca155c3db06d102f615580bc86970d2c56d46fd868a2b6a1a4c34915b517ae2f58aec8df71c0456946f98dfa2b4a317c62f15a11bde40c8ad4806b00d4568467d855619f237ac8d715c11bbe4688ae08ddb235457046eb919e2b82312c28d0c490f2e11183ca8dd30934374c2490dd3086c374c2130dd3049415146e78776156a36fc90115c513e6030812687a713e41e9c3d315b11b564eb86d5939a0a92365c0630d971934365c52b15a1041e07b8107820e0a7a362c2b31295189613586248d830fac3cf462d8dfa18b6284862d839618b6115862c855f2b54157c69d068d099615782648d7f2b9422146bd8f561af650087ce8d731fac27642c7858e2f2a310c6211acd1abe3108d688d5b18846b546a99b7236f2353cdb91b7d1a7e6dc8dba8d3737846f246959bc2379a349cde11bc50c4e1898df48d1f0c4c6fb468d862637ca30fc61f1d6d112e2258ede8c2b1854784460d8c1a3c62303c6071e41170e2e18f488b9317247a845f58bea3d8a345c6211ad91a263108d6e8d0f36e46e046859b72370a341cdb91b891a066f08de88cff37846f5467b9bc237b233cc3131bf119de1898dfa8ceb187c75c46738c3e3aea337c44b1dc119b62258ee28ccb185478546638c1a3c6a330c6071e45197e3108d708cbb0c4c6fe465b8bea3d92022c04519dd19662e18f4a8caf17247a9402980523422067c0db019f033c096461d95da18762df861d8a1e17aa30dc61d0c37186c579406b80d201ae03588ce8c9f038c327c6a50c9f049c327c05f15a119063a18ad08c7f2bbc31fc1f70c7f07e455f463d8eae18f639c82a488431084572463b8f3618ee0ce87988c73276c31bc7e70f3118d656a8635903a18d60bc88188c67128c56a462d83160a82315c9db0c5727942ad462981ae0a7a0bfc17f0c5304b4314c0950699189e3cc86278f42189e4e5862583460a92309cad50c27207c309c49d0c271cec309c3d515a117de57783958b7e2b621b6c3db06db17dc561418582f606160c2843e86371fac40f42f18d9e0bc636c82a085df1d14177c73109790b9e3148ad085cb0c6c172c87d15ad0b3e39d8ad482cb16f43094157903e2b5208dc3eb1081025e0b28c66805300a4022c157008b0b3c022c15b008b03a4022c2e3008b0b4c022c159008b025c022c2e7008b0b1c022cbcb008b2f14022c0450237332408dccbb02370e4408dc11b18890b3e16782e585a20b9602282e599920b961788c66859f0114167cccb059f0e74167ccc9059f0bbc64f416582ca0b3e01e82cf872231a20b2c165059f0b1c167cbcb059f0b9c167c097059f0564167c2d3059f0b8c167c0e9059f00f462542c7859e0b1e16382e586d60b965c682e597160b961b682e5973a0b965808b9e808b0b94022c045072b0e4c1cacc79072b31dc1cac3950c4b3244312cb33192518866b1862184ea3592189c62106272b64189c62506272b6c189cdf106270c4c6f746218c42189e57786279be2189e43d8dee8c4b37c4312c3271bdd18866f88621863e37ba30fceb30c3f0acc75a444b95ca112e30f844b95a6112e76e844a8c3f3b7421c46159e0a18560038f068c1b3c5c306c4e51e29181e78e860780123c7a2fac5f50c0f2b64303caed0c0f3d84303c3d31ebd17d67b085f589f23d7a2aac9e10aa9179615185e5889a1796266855c8bab11341e643c98c9a0f263a18798860f0f6c183ca4d078909fe713827f915238a20e7ce3b039f38f40e7c8c7039f22ec5794199801a2bc20b7c48702df09fc0b7c29d02df0a240b7c3c902df0eec0b7c3c102df2b840b7c5f502df17940b7cad102df2bb40b7c5d502df2b6c0b7c71302df06640b7c4e902df27840b7c27f02df0a740b7c28902df0f240b7c3bb02df0f040b7cae102df17d40b7c5e502df2b440b7cad502df05bc0e7caed039f0ef40e7c5e7039f0c1c0e7c5d5039f20640e7c1cf0c0f206c303c3c70c0f0ed4303ca8d0c0f2b6c303c56d0c0f17a4303c5750c0f1fa4303c2690c0f020c303c89d0c0f209c303cad70c0303ec300c10115e109fe14e827f851209fe1e4827f877609fe2fa827f95c609fe576827f8ce209fe2968448835f09fc0d745f98e761e622facad30beb2bb422345ed949a2a2a0b7c16f15a906be3ef8ada82df17b40b7c16f035d17ce57085f3854217ce1f885f3950e17ce10188d08be303542f8c0e70a9917be02f853a835f0a740d7c289035f0f240d7c3bb035f0f040d7cae1035f17940d7c5e7035f10e40d7c52d035f) (ReplayFast.packedGroup 6 0x9f4544480393a60a92400c7ab06c11ffe57087ff93921ffe54387ff84e21bba3feca3d0ffb274c3fec8a506d11fee48f8af28ff313243fcc4d305451fc64fe82a48fd33b943f4c7c31dcd1f6679787d989723cb23ebc3c115c11f0e4ca87c28fab0d6c22747d394a60a923e8ca490fa3272454347cb93921f1e5298a888f272b643c9c3d30f271eac3c947c393260a82237cad908df0f2c390446988d211be2378af08f8339ac3e0c8e51cd11eee72687bb9c921eee3a987ba8f7f27143dfca4915191ef61e087bd89c6156a3ddce610f7739743ddce770f7739cc3ddc68b0eaf1a243abcea70eaf3a943abc7570f771a9c3ddcef90d251eae43087ab90de17da105c20b05451c1e19887068f53024c3d4c7cb04951e9e2dd87a78b8a1e9657787a590ce2b623cbc7cb04911e56439879590c617da3c9c7eb0e411e262df878995de1e2625e85828eef2b5c3bbc71f0eef1c8c3bbc7eb0eef29342fb47758e1e1dd614386de8ee7395c738476d9cae39b21cbce2d1c7d0c4e7168e44857b0e5c15e42b986260ae232fc397057116162c2865e8d0b362c32f438f9b160e3a1b8c3711af10dbe1b78d7887430e8469446599a1e34a232bc3a11a5d18866878d2e8b93339c67c42e399ce33fa163c2c705c50b4e16982e282b31a140acc15905770aec189c3130b8719642c2c6570b0b18841b8c371092f17241d0c5c3073316141ccc49707330e84163c15b073103a616380e88ec70b1c3b14097858e025a3b4c2c70ed91a16163868482b30b1c0ac42bb858e0aea189c2c70625196616386588caf0b1c32b4621858e18821b8c2c706e1172616385c88b870b1c2e14585858e161224bc2c7092d0e8616383a087330b1c1cc448f858e123a248c2c70921056e163815a8b3b0b1c3b44391858e0e4229ec88314c90cf64418a1285a30cf42ce40718a7a01c204bc09705a11db604b8c808ed3025c3b6439187221da23b1c3910ec5123e2478c7c8923124463e40e981d231f23b6c48f19051da62488c828ec703a4641415b81d2056a34dc69b1ed9196e32d8f6a8ebb1a6c7b542c39e6a0b0a3accf3305851a5679a86948d533ccc34a447788ee3caa349c6931e55105620a86a88d1f1a3c3544757882a3bba3aac68f1ddd0bf673e82fc8d1b39f434647539cf61a323a8ce511cc91d2e7278e648e933944733400b801638e2341c00b1c6d19ce3418e36875719cc1d5466f8cde0eaa33dc6730cf51d06337867a8d5f360c6cd461f9b06367217acd3905e9125669c861e805300a4690439d8052347a1c9c39307390b461688494891f123c63140e981d2318a248c0e909211ab67b78f7286d72e741b5469f973e0daa23ccb9f08f1112e2258f28875f0ebc34f46a9875e3bc2353c3af1dd50eb61d68ee88d3f0eb477640e981d2312a04bc0e9012d123e074848e8cb73d7432d469b9eb6196a2facf590be90b0e79e82c28d2b3cec16142c59e720b1223bceff08ed1a4e77e8476882b3aac20a468f9d52105217ece9105f91a3674782fc876f3a341db468b9d160eda1d9ce8907651a2674383b287633a141d846879d060ec2342c6851c8105660ac8e2e8d0b0564715400b9c2e002a341ce1500150b0670982c08d03384416042bf9c1a0afa15ece0b057919fe70482bc857719fc15d42b99c0a0aea0acc159057119fe0ac8e068757377c1d5467b9bba0eaa1d4cddb075119e66ec83a8874f375c1d346779baa0e9a1cfcdd3073d19d66e8839e862719d418943979b9a0c4a0acc159072d19d60ac8dce8ce736dc341466f9b6a1a0a336cdb30d0919966d886848cc736bc34346619b5a1a1a32fcdab0d4d19766d486a68cb31964354438f9b4a1aa20acc159071d19666d3815982b2362232bcd8d02b305646bb462182b235ea17acd4f05e9187e6a882f4871b35341c646159a960e321c0cd49070118366a3838086f335141bc46079a860de21b8c60706e10dbe69f837082b305641b746079a8205660ac8d268b9334ac0acc1591a19170e688815982b233da2c2ccfb02b30564672449782b233a21d2ccc707490e8e66283a28743125c1d042e399820e820acc15905c5125e0ac8cc2873b32841ce4495993e0e721cdcc9d0735124e64d839a8733124c1cc42d3992e0e620acc2d302b1124e64c82d385a631ea0adc2d318fd025e0ad809687230e4404b42d385a63182248cc6505a70b4c624448f85a63132163c2c70b090ee67bb83b886d72e2c1b54479971a0daa161c2c30cad0b1616285c885870b0c32c42c5858a170a23bc4770cc1112e225860688ef11dc331444b8896183223bc4770925112e225848e88ef3c0c332444b9e02185220ac4150cd90ebe1d7866e875b0eb42254415892211da1d7c3af08f10eb61d684148923124476743af875e3b321d6c3ad1d95124630f8494875f0ebc24b43ad875a124230fceb10ce50ebe7578674875b3ab430f42b99c060ae21d5c67b0cb90ea633f8676874f1a0433c439f8d2a1a3a189c69b06250e5e34683979b961a4a1c7cda30d3d0bd617a865e871b0ebc3444381875a1a2a1bcc3ab0d590dc61d486ae86df18841b7cd3d074d0b8e65f839e82b332541cb40e982b203a2169c2d3071d05660ac82e285a70dbc1c6415982b20b4a1b7c38106df300c1b7c37906df2f241b8436b86de0dae1b58ba08e7f194c39fc6550e6f)))) (q (q (ReplayFast.packedGroup 6 0xdc632a837092f3195467549778caa33b2022c0451a0d25d63a18638845705ec115c22b054125ce56a89738fd61272496c92d0ab525be576896f89f625be3d385ea92d31a9456a4967863e259e577896790de259e433896795ae259e1f28ad8829f2b5c0a7c587029f053c1a843e987d22b5a4b2cad712cb29341e1496188820a7a4afc24912bf09444afc04312bf02a4578495d80c6257602f879a92b71a7438c495995a62566178870292532494494c9290ab51c963f388a087eb2bbc1faca4d0e4905760ae83f492af1cec1ea48218d4a20863a1882086d3282c1b4495581262556338824892a702bc30b49518a4e25462668562841f0d74107c8a915c1082e107820a91d339ac474c8e91cd1253e576894f8b52253e264894f929617aa4a6caef129b183c4a6c611129b04ec4a5c5bb05451f5626a87d492931fac56a41ad835a25260de82a28edb228c362439d95a60e7637b839d8dd60e7637c843887271a1c1c9c3b105d323c43b64029808a00a61ce80299a1600a601482e999e60ba659c8cf4812f01b404bc09705d3324c174cc9105d30ba41c948f19cfe23c64788e80928f3b1c4a3c4211d9122b679388ad8a223c92022c0450cab338432ac74719c501b65e3806d80da195657086558caa2f12036cbc700db01b45e240299a0a00a21c9c76907250d561aa88ad915a2b824a2c30b0b0523fe43d88ff91fe2b62087cc45021f043c623494395da250e1e985ea8a23144457649419c4e25061ae8e288b5716ac54245d5824e175609885d581a61756040829e8b3b175457743918722167601e859c86a70d4c01a432186421e7a46ac5b111ab23542af493f89ba24f61e0855a9277157c49dcb4f0ac524e6393893983161c8249bc187126f063421f4935951a24d65c18a8a85cb0c7c172493387961cba498ca53150d136e3fa8718884b109408b44d189b61342497c4ff0545236646c879e925b16c4496c55f125b134c46a492b81c604aa48ec7eb07d9246e35489199e5e24661858f2c922f03d414f49158e76236a489cea112270f7474f481d87ee04a2185c81d0615244610d81e0921f08bc69d490d9c7a24365a58e3a86c7389c1b1c3631c51242e18c834892130c341a449078e62173a482cc79120b051463b48eb8ed223ae63c88eb98ee23ae36e88ea920731e4481c6db18ed24066be8d8e917333d445cc8b919e523fe69288ff8796348a47ccc4511f3042462348eb98be23ae3b188eb91d6311247bcd8f0cb923d602d88f5820604a2478ce6b11e32d4473448ef8e861e72475cc5f11d71d8c475c76911d7311c475cc7711d7053416a48ad9c4e22b64568e2889a3134415148e7938e239e4e882a491cb33d4472c32119e5238e0be8af086ef38f41bbc3771c7523761f58ad691b71b0446dc3eb11b32dbc3d048d78cea235e75288d78cfe235e34488d79c62235e73a86b19c86396216ac6b105a923560ae82a291a714bc30b48d18f4223463cc88d193a20faa467c31115dd23263a288c98e620a92320c0630c830184320c6410f31231e083812c918721dc461ca4d0e3922ee62288bb8d62311a45acd8f11691b4636e86d08fa72b5c3e9cad50fa70fb43e9c85d0fa5038603e80e181c20a7a45cc3211173002440f48b58cba22d633a867e8eaf0c4c3abce5f0eaf39e43abc68b0eaf0e5c3abce5b0eaf39d43ab427b95b609ee13d834a91671d3456846d18a421b4636888b3856a0a82046ca531519021e043808d811a2bc2458c10b053d22ae21288ab883622ae3b78a8691031484182477187d61dc6529871c8edf278457042e585ca2bba2efc6b70bbf177c14f453d8ee21dba155c881055714f4155489f94a20a920ebccf503af075c679489d9dca2276773889d88ba2276232829e8edf1dbc152489995b622660c9889891371a94568489995b6226613986fc822b045416e48978dba225e36882a091071e7c441cb650f3521f6354875c86ab389c1aac3551c5121ee692887b843a348a43cc35310f3024401a487193c21f5a42ecad510bb1fb442ec7310e3516663af859890b71d7c42dc765096d077656b81dd95b207763c981dd8fd6077631281dc86af2a1c1abc27106af2b841abc7ff06af2e0438242df86ae0b7e16f8ad890b3113442cc30b09b11ee63dc88598f660a9242bc27306991d1e3a38ad48c5f0eec572438b87162b821fec79907fb18ec317415f8126057e0af83fd87fa215e569885788721be242acaef10ab0c7c30744e789da139e2738843863e2bba03bc0771087036c14f434386860efa420cad310830bc4284483f95a620fe17884c08d43138c350c3c107c50ff634e83fd8d420ff61fe8ad2907b35cc41ec5db1ae920ee2878839878216c2419cf2f10670c2c79648319cd620c67348831902620c646f8af290473cbc411c4af1e5917de43285f790ea17da0efccf503bf077c679411395b2044e109811385220c22087c113021f043c14f481f83ce145240ec2b1097120664f088198fae18aa08ec11d05b9205e51e881793aa2a1240ac9cb102b2a1c40ac27d0f3d050663c8141828231da409ce6b102723ac734415185ba05460a882e08c5f098425e42e795a20b9e173862f96d618ba407ca4d0bc520361f5879a8f2f02841fa46eb81261e5a325cae10c97192c375c8a70dd5200e4e488029013272c404c79f1013) (q (ReplayFast.packedGroup 6 0x1c16074870585a61c162e487058c421c1630387059afa1c166c787058cba1c1633a87058cfe1c1671887059c921c1673187058d1a0982380ca55150d1bbe3778ae08d471a8c3b64645883e26da0b9cae102e7229c0b9c70502e71c040b9c1730c8b19143fd44c78fbe0d8225dc273098d10e625d8aec832b10e40cac19515a51bd637a8a2d96de1c020b0c09302c310e40b0c1610df128ae21c8a2987b228a622386f8896f395425bc90d1ca5000600084b6944f19045704a2188862bb250fc44315d915ee034857b8af62b822c4c5bf0b11287652983ec94370a2450cc29d0b2d1e9650c8ad68b1f16f42c7c5c70f4904f609e858f81420a8a2bdc0630af7017c2bdc57b0b1d286635b85e2901f0a7c407c107101f042c407406b80be01ae2bd806a9407280c57049af81f2203a069c13101a7034c4d7476f80c21dbe3b7897780be25de031879892972b4c4a5c43912b124be307892f8c2224be2c8894a88971134225c55d089724ec225c4cb125d0b0e22582c2808b011468e4717808a346a04bc09712ed11566228455988e115647c845585aa2b5a0cac45515d906260c4819595a6065638b8195832a2b6a50bc43715c9266e324899a8c5b18b45694a1586362b5246bc05f11ad27b64f68ad293d327a4569403b80762b424adc95b15a9190603486409187230c56b427b84f62b6a3d4c7470f511bae3a386ea9427176c0f04a118b8a17aa501c4e51407276c19b47f194061fc24e7ce59139f396c4e7c9cf1ca9283e7aa8a0f9ece1d72504c4e913ff10dc4ffc441020d27ee56d89fb8fce27ee564873293f3219c18f497995b625e63f3897995961cca46bc06311af01a446bc4b115c10e8e49283f284c31da4130c49304c30e8c130c97904c32b5c130cda104c323e4130c66104c303a4130c67704c30b4c130c2bf04c30b8c130c26111af38cc46bcd2d11af391c46bc60711af397446bcd7d11af39e446bcd8f11af1a2c46bc65d11af235c46241f983f22a324fbcadb13ef2b1c28e49ad95ae26b643089ac923b247456b49f595a227d635289f58c9a12c24f9c61113e72d1430b49ad8fd626b24f7c9ef15b527c672389f19c8627c672e89f19cb227c673c89cc93df1f9c1df49ed8d4a27b633586f893d706ec568427f86aa09fe13f8ae293d31c4c4f4c69d0df1279e17889e7907e279e37d89e7931a10f24f2c87115c9278e043824e93bf2b6c4efc8610e59275e1d68efa93a72784542431f95de0c7e18f83c493a32b6c38fc86f0e59034e09380d381a604c20bac9ad02eb05d438f45a587b616962d28a8a939f394c4e7c90d072d273673a89cd876e27364dd8912938f0ed457849c395de270e23589c3865e0f124e0c46715e126fe2988af08ddf1c14377cb810ddd244e4c38913922626fe75288c4937b0edc4dec8c5137b3a944ddc68913770ecc4ddc8f11cdd26e65288a86936f16042dc435b86b60a8a4dacb3d0f9d26c623289b093670694152480f901e2b5a4d8c45d13631f0c4d8c003053d112622489b1888e26c622189b195a626c657189b18cd61dd21f9cae307e7229c1f949af80fa0a7a130cd1304c33454130cd0b04c3077c2e4419d84c206760ce82a4935b1c744d6c2270e3d26ae0318128882b1d4c20ace77082b1a2c20acea7082b39cc20ac689082b3a9420ac415135739bc4d5c68713573a8c4d5c3af135711dc4d5cef913573bec4d5cef3135711b41d649a995de26a656889a9803626a634f89a988f226a62a689a9803a05524d3cc79134f31dc4d3c903134f148456c414d98f205360a68c76934b3bdc4d1c44b1e61006e568801b8d3e006e00d8478934331144d0c0f9188d267e0008af293270e8c4bc40d180320342429cdc910a7214c6e341e383c60a8a3d6cd250f5b1eb469148c59d4e231620a88c58d4e264a02bc8c51c7900ee02b803b801e00ea4cec609022d266e572899b80c6266e326899b95c2266e20d8999903a049a462c8c51c75265e3f98156932b12e42b9436383262b921aac36306ab0d5456849939df21a4a29eccf50a7b14f467948b380be22ca4c5cad51317262c152427b863209ea41ecd73107b35d441ec83d13271fdc56c49918fda1c6a4c5c3d713131fcc38d46959df21a5634a89899dee112a198c75f06631d94198c33107d5261e79b898788ea1aa2460ce3d1183230471d498591c21c2a4c1c81f19e526060da8981842609524bfc54d022d25f61f5879c92f72b644a3c861128f219c4a3cad7128f160457745b78a0616da115c22b0df123ae0488ad0845708ac28448ad898e22b612688ad813624b23ddc40d0df5057604f815c8a1b1434373476388361d8e030812e8eaf018429d406d80da23aa32ac8ad0cab251c3ab45c3915a170e4a387ba875f251c1d741598caa056603681588577195415dc06d0575125e32a849780da170a1ccc06d0733195424b42f58caa0bd60368398805300a417a449580521252074c06d01d1195e0368762891f01b4247449180da12420adc06d02b50e460368390874b01b41d2c6550cad0b8e32a82e2858f01b41634097812e0e923b4c06d0ed11a3e4a3868e8b0b19542c2c06d0b0910564a3841488ef22b423b45c98caa1722349c8ad0d25112e456844a8eab251c3aa46a7928e1a9a1d6c94707590e8603683a18caa0e8215cc06d0573195415c437180da) (ReplayFast.packedGroup 6 0x197c32ac655107b0c4c41ec4b7107b397c41e4b1b88f60f1258cc60715fd2c5e33a8b07857e2c1e33f8b0795d62c1a4c4c731131112162428564962b167458ac57d05452c4e33a8b118cfe2bf2587c7470ae92c365a38616890b12143074b09879e2c261268b09836a15d2126c3cf049b0a8c126c4ff04992c1e57e85c28283050463b4b058c422c163038b0595fe2c166c78b058cba2c161d38b05857e2c165758b058b862c1657e8b058cfe2af633a8abd873e2af66e38abd871e2af643d8a9d8cb20dba523ca4715a1273e18989cf9cbe273e4c989cf9ce6273e4dd89cf9cde273e57389cf8d0e273e35389cf95f6273e77c89cf875a273e77b82c292030fac3d142c38586240623a89a286ab2bb41aacae5088d09fe13f890080172a74005c35500172af4005c27f0015264e13f89ce8eab2af44c9426186aa098655e826184fe098654e8260882b2a7420a465584fe195654e865482b30d540accabd02b309fc0ac42bb86aa0aee55e82ba892f0d5424bcabd092d0e6655e839885eb2af417a43a5957a0e92163cabd058d0b4e55e82d28d0709fc341439784fe0e5a347ca9d0d1d0c4e13f83128b0b0d542c2cabd0b091abe54e875487432af41d042b986aa0ae655e82b88ce709fc3394371957a0dc61aa837086df0d541b7402980521abe1aa86ae8c3f0d5430fc0290c3d2bfe1aa8d7c95fb09fc7184afb953a3a8a022c0451a69025e04b8d0295f3011469b4af786aa35fa57ac3551b012bae13f8e3295d309fc71a4ae7953a3a9256fca9d1d4d2b7604b8d00959f0ef438d4acd9cba2b36721883d9cf220f2370c3bd1281050663c814182821b8209cc139159b04ec1e64a79928e29e61e78ad8940b3934502c7490b8523162b485ea813b026c04ec09d03c120064008ada8b872a742e1ce4d0b8739242e1ce630b8739dc2e1c68b0b870bf42e1c8c50b87170c502cea5140b12dc53c43518b020d4228dca050a3526f662289bd965a311a4c1c98319e9265e721883d9cb2100654e84008e2f101c56a4495932e2b521c9c7730725100673a89bc86f71184200411b82362b5a014c04500531254014c37b00532b64014c0290e2f1eb469d437b808a0dee43d8494808b025c022c04506f734041bdc37b0e2f2b5c38bc717107b077c685437b812e0dee022837b8b5e34021aac83d15a909fe13f835595c20d561aa837b86f62b8a24acd3509292b0e51e86f695830924560c24d1583026c46a4abf81220f5204bc097157b32f455ec1891975250656a89418e760fe2480ca9d12032b54480c83d12033614480cd2d12030e04480cd7f1203364c480c661120319dc480c2bf120338cc480c5c3120338c4480c67f120319d4480c65912031974480c37912010dee1bd894192822b4243cc87915a1227e3e0889f91d2227e44f82a08397072c1504abb87822b9225dc0910975273672e89cd9c86273673c89cd9cb2273617e89cc95731fbc38c48a5877a17aa1b4c8a506d12abe4c3875c85170a3c145c28b0b052ab64708596915b0244456c513115b0eec45649f595a227d63a189f492272b64489c7eb12270bc421f47c994021f263e489139416236a00ec69f003b007423c48ed918223b60e788ed91da0a82486ca9d121b2aa4486ce77121b1a2c486c68d121b3924486c475121b3cdc486c6a9121b244c486c5c3121b1a24486ce53121b39cc486c90d155b390c72f46e18dc22b624bec6d512f92aae43d8d2c95533934554ce611553398c554ce53155324347234aa79b2619824d2c6a7134b0eb44d2cef913492a962bf83c495430f645184a9f821a2a7e0758a9f8d5a2a7e3ae8a9f90661aa254ecea1153b0f7474f4a9b958e2bba54cc79f153306942e74a958fce2282528cad314a31be4528ca51098121a656d88698e5a21a64ef886990d20d420f9c6f903e707cc11544d189a22a562b4844e95172494545cae314fb110c5724a799c8629e63448a799cbe39ca484c5bf0bd512964848ada80ef049c03bc07702510c3e18b830f861e129250ecad7143b095c50e4a7595b629d613986fc94df2b4c537c9ad13cd299623e861094c710343b64a6180c6298602f8a618ff629865688a618e9a12c252fcad714bf0b8452fcb4505b501f603e830494bb2bbc52ec10d14bb16ec2ce4a5995b229664308a598fd629662e58a5785361cba528c98f05e1293e50587fc948f00fc523cb05006d29164f68ad094830624520c193077d24be233892e947325545714a3795ca10da51ac6030ac902364e5808c8b6709d42d9c7df0b6528c60ca8a31888e27a2517c50f127528b65468a2d906a1e7a1a1c189068709d41a149af914226be39689af84ea0d32407c107101f26bc40745778aee2b924dbc73b0edd259e02f81269167111c459c44311672b4c459cae311671fec459c8b311ad0cfe19f896784ea259e4b3836090870cfc421c27510870efc421c72b10872dfc42147fb8d4a1fee02f8ad08e0b0624382c3410e5507a60c481e986821cb20f1c1e903c5002e6d0800b812e002e680800b808a002e68b800b9a6e002e30a800b9b02002e6cb800b8cca002e33c800b8052002e357800b8e82002e340800b80161c1671a87058ed21c16249870593261c1667e87059a261c1669987058c1a1c166bf87059b261c1633087058cee1c1615f87059c661c1672687058e92))) (q (ReplayFast.packedGroup 6 0x2bee698838c95f333f404b4af78026291a1d7c773075d1dc656b877184ae1dc257aca0115eb282c1f54ae9967e16724d0c5470c2d22c662288b1988e22c64d088b095cf0364573c0db063d2abe1e28aaf827e1842349c29f0d27164c30743ad9dee0eb617483ac8beb39642fac6a70beb17d4349ce6f0d273be4349c6930589264e3ef83be86270c4c4c949318fce0efa373c6e715dd239e68588e79a5a239e31088e795fe239e4c18b548c97192c568480d91ce2032347cb47060105565778155889a055658681548763272c49843af87660ebe34783af9df20ebe1d782e9955e0ba617483b095bf1a1c16249a3889a268e4d182a293af24fc57249a389961572357c3cf0ae90d4e1a98ad088ef1a9c23bcaaf08ef275c23b469396ce268a23bc6af08ed1a3e34786928c2b1abc34943b187622bea1c6caf907190116022861495bb2be430a4097812e34624d7c0971a2d0b8e56e8d16858f0b1c17142d385a60b8a15ec2bd15f90ede1db8ade87670ecc57342c185822ba21c6c38d15e9185630a8af487030e0457b460d8c1a2bda1a4c9af0691253e269894e94c72d8c56b47c98f9a1f2250bc1b714c5134607684d09377285c57645ef831217ba4c4c9bb15b525b64c48ad486f70dec57246a392da1a8a5a1c43715d910e621c8ad4943b091450e44c7898e2b6a485c90b15b5057e0c4815e893f1d1c24f4a0d8a2228320dfc3bd037d2cce5a18ad6962f142c5b949f393e62bba37ac6f515c107a619381e895ff349457fc2231a452b365708acd9caa2b361bb8acc8d6b363c35acd130d692bae7728aeb93623b9a4ddc7130e5926467308991955239521bcc37915fd23c626a855a9177198445dcd8f117719dc45dc65d162d124e3ec8493854a124e24986a88d171a2c56f46818d022ba23aacaef0eab29343aac86f0eab0a0c3aac28b0e111cd672c8b328cff0b1433fce75072726ec1c9c3930cfd0e0e1ee8382892321bc450448f96aa196201ec48f007b00f4248468d95aa1a3639d86f685fb1a3417ec2fd0e6b23c473b429185220b5a35bc8bb0d6f0a8435bcc450d6f1adc62346b59a5a2c62343c3130d0f264c343ce5f0d0f39d4343ce6f0d0f26ec343c6870cff2b9c33fcafb1349106620c8ada89b3393426cc67f09b31d245a542838506136614284d888ab1f0422a449595aa125639a84948d671d44582460795b2181e6e38607963e181e33a89908b932dac33a449391d2170a15fc045057f185415fcaf5057f365c15fc029057f199415fc3ab057f19cc15fcadd057f1da415fc493057f1d5415fccfd057f346415fcd31057f183415fcaf7057f364c15fc661057f19dc15fc2bf0b932bac2e4ce4d0b931d242e4cd130b9334b42e4c6070b932bfc2e4cd8f0b9319742e4c6750b9319fc2e4cafd0b9339242e4c5c30b93398c2e4cb350b93197c2e4c38f0b930dbc2e4c6590b931724359c2d30d6703a4359cc450d67311c359c6b30d6b1ad44184b5d81d22d725b3cb671ded2dce0e687d48b0b01142c2c6150b0b2bd42c2cadd0b0b1da42c2c4930b0b1d542c2ccfd0b0b34642c2cd310b0b18342c2caf70b0b36642c2cc5f0b0b123c2c2c2d30b0b17242c2cd150b0b34b42c2c6070b0b2bfc2c2cd950b0b19b42c2c6790b0b1a042c2cae90b0b19642c2c36f0b0b36442c2c6630b0b19dc2c2c2bf0b0b2bac2c2c5c30b0b2bf42c2c67f0b0b19d42c2c65d0b0b16145b9c8f91b3d2d6e031812690ff0b4c5ad42ab855621fa1a9c06106a52dc62498754939327244984b6f8cea2dbe6898b6b8cba2da66968b699632363a2efcc450bbf311c2efc10b0bbd24462e2891096cf2abc1d64b6595b62d96437872c96870b645a1cb4305b52d8e1938b6390ce2d8e16e8b6385262b625b0ca4d1269296e52d82a096bf176c38d45df988a177e62385df9176177e4d085de81a30a5c0684b5d85a62d7252ec0eb14b928660758a1989f6286628f8a1994ba2866421856292a7254c2ae490194321f3a36ac6d512012d665ac865e96bb197c5adc5c916b32a741c7439b8eaa0e6e249839b87362d666498b57920603a2344c68915cd2d5616985c896a7003c01f43f9947a0fe2509ca1315b12a965778aa58b7e2a925a8cd2516a3085c6914b4d945e2b824c8c659132319fc4c8c36f13232bf44c8c38f132339244c8c65f13212d2e57e8b4b9c922642064c0c9006d2d2609a803488e311c430c48b5916a2bf25a2c0f502651a563538695875a1a5259fc303167f028c1824b3d8cfe2cf657e8b3d9c922cd259ccaff16730de459cc87b0cb1293e58889cc9323398c59a43d7854a0f5e1eb89908e9f1d3c5274b378a5e2cde1da856480232b44008c47900231a7c008c011166f005c5784b3586262cd672f8b3593262cce73c8b32803b0074568492f889a24ba596c32d15e1273657089cd9552273679b89cd88ea273635489cd9c9227362e189cd939a2cb2599c2fd08012cc65bf872a84ab0f3c12a4b2d8f820a82594c0070545138613784e0964f15a42dc4b25956e0c7a557c68715f51b9e55785cc8a27144c3734b138d0a2c4a591c67716430afc5754b1f9a4a2c7e3dc8d22932f2b844cbce53132f073c4cb49cd95c2273672989cd918227324cbce5d132d270623589c0963b19d458ec2bf163b19fc58ecaeb163b2bf4502483d8a8e184232ac38f0cab) (q (ReplayFast.packedGroup 6 0x38c5e7c69d179f04ac4ff4bcd95a62f3626b8bcd95ae2f365638bcd95962f365728bcd899a2f3659d8bcd97962f360868bcd89c62f3614b8bcd95aa2f365708bcd95da2f362728bcd83e62f361038bcd93ea2f3622b8bcd88522f362f78bcd979a2f3e0718bcf825627fa5e6cad3179b2bb451541f395a607ce33881f395aa07ce57081f392e207ce38981f38d3a07ce1a381f38ca607ce37781f38d8e07ce11281f297972bb45e5c44d17970a8c5e5c389179716ec5e5c47d13e52f260c48bc983261caa5e3cae1178f394c5e3c05713e12f161e08bc5883616525e1ca551787258c5444bc189aa0f3a20ac415077105e60bc8bc183161bfa5dfc435053d22d669288b59a4622d63d688b58f6222d669d88b4977b0e3c5dec39f16212d6610e854e967b2b6459ecdc9167b21ec5ac49898cbe26261cf8b3c92ff2b944bfc42912fd0aae29382ab89962cfa133c867131106ce0d9826784ce0aaa523c275148f09cc21944fb95da0f62248cac70921066628f819989f6158a052cad1014b2bbc052c3c1014b291c052c0a5033301240ccc44d03332cfc0ccc94d0333119c0ccc46b033306642a647bb8f762b4a4f2ca850c572794315491192222b625aecae308852b3632b8acd96e22b364d78acd9a622b363068acd9b262b363308acd8cee2b365908acd99fa2b366898acd9a5a2b3658c8acd9b1e2b3632e8acd8cea2b365888acd9c922b360228acd9b2e2b363328acd8cf22b363408acd80522b3633d8acd8ce62b367268acd8e922b364c88acd85fa2b365668b5d966a2d764d38b5c977706e45ddc7c117772bac2e147bb85e21eea5dcc6d118ed2ede2208bb7886e2ede5778bb78a9a2ede552829e869f1f9c1a7463793b618da5dac189176b064c3964bb38cea2ece55e8bb39b922ece5ab8b54976321843954baf81262ebe33886ae8d1f1a3c184488191022b6240ec193069911de73984778d1211de1db847795ca11de7378477913a11da070c12d01c1165657285958b2a2076034881c971b06445c6c18115e10f8626f83e0924f0c9c5c6467d95ca19f65d5867d95e219f61e3867d933a157a333c7e50ccf1944333c9270ccf199c33e4bad8a4a1bba369c0450da7365c369cc910da72b4c369c9030da71da4369cb710da72be4369cd310da71834369cd930da719b4369c6790da71a04369c0290da719ec369c6730da7394c369c7510da733f4369cd130da734b4369cb190da7363c369c6630da719dc369cb210da72644369c2fd0da72b84369c6d3175b1b245d6c1cf175b2d8c5d6c261175b2c445d6c2bf175b19d45d6cd9f175b123c5d6c9bd01d122d658c88b5916a2d8a5d5c3b5175714bc2af49919c9a26421a8c35115ad21d63f3887590ea2eae56a880d8e6220363a2880c90eb1f9c468470d95b61c36388870d90ea1c321d1c3a315c51ace33986b2827b04f416e46918fea1a425d4c3b50c012e9e1ed8a8c974b1dbc0934afd88422bf620f8afd88362bf2516c73b145b1f7c516429795ae0a5e07b829795ae0a5e151829783aa0a5a361c0630d871b0c093406b87e201aa5d1ca3f151d2e863f88a3a973f218454a4b9d8f82273a0d6c1ad07a12e6e1de86f697332bb42234297852e297a598cb31077d2e5e57684468b130f4c2c44b95877a2dda129c21904a52aa613684128d631f64358c6a90d632aa4358ce490d633974358ce790d630bf4358c4930d631ac42004b939a5a2e4e5aa8d1494f3161c53c4b91877a0ce25c7c3d1171f2e1c5684829864e20a6188872a8e13209c54646b180ae1ac21aec59706bb0d7438446999052367a27cc7ef09f31a642e740bd80ba02f210fc21f09f308543fc4423884613e2584c1cd1611028605082dc86bb0d745704b8d928e0f325c5c5bf0f25123e32e848f8d0a123e6d0848f86de123e2d7848e946b3bd451acae5146b2bbc51ac3b9146b11b45b1487f946a045a29ec0450a7b365c29ec6650a7b19e429ec9af0a7b34c429ec60d0a7b364c29ec6610a7b19dc29ec2c10a7b00a429ec7410a7b1a0c29ecb210a7b393429ec7490a7b0b4c29ecd130a7b34b429ecb190a7b363c29ec65d0a7b19d429ecb110a7b392429ec5c30a7b398c29ecb350a7b23a429ec65f0a7b14f443f4b6f91d22c12483cb11120f33f45b747f38fe6241a5c0c7db17012e2619382e0815f02bc42a47ed8fda2e2639c85ce8a170924285c50b0d5d2e1e0da8b87839a0a8a3eec7dd1703218c1b04a998e622a625bfcee516ff11a477345c18b822b5a5bec743087127763a189dd8c9a27722edc5db15b128b6516836096f703cc5bdc0fd053d02ae13780ab81562dee2b18b7b899a2dee26b820a96ef1fac38c4b7590c21caa4eec9dd0c6d2a7e54f82a296e71d743564b6b853a1c825b3c87d0d592d8e5708b6395522d8e17e8b639ca62d8e7248b638b862d8e72e8b6390262d8e73c899696c31d1c1e844ff81de13fa5a5c9b10ae517965638b60871311341c4c3890bcb13ec2f246e79596133a359c6810d650ee637383b8953f2a7c1dc45cd8b9a0ee2356c6ad07712ca65238b29814a268a3e3c9cb0f8d15764d88116875b15741d6cb290ab50b0e3b982c387660b0e35382c39df20b0e1d682c289ff13fc1e84b4791521b7a59fc565167f2d042ae4b298a161132118c231165308a446a4b0d96521ee257ec9d315c1) (ReplayFast.packedGroup 6 0x6b4084c1d70213056c084c04502132b64084cdc702132be4084ccfd02132d54084c61f0213240c084cd3102133454084c3a102131834084cd2d02130de4084cd9902133654084c67b021319b4084c673021319e4084c68102131d44084c1b10213367c084cad5021304246d041b1808a06c632b81b196e206c657c81b19a6206c630681b19b3206c667e81b182b606c65aa81b19a2a06c669681b1874206c61bc81b19b2a06c633681b18cf206c634081b186de06c66c881b18cc606c633b81b1964206c64c881b18cba06c633a81b1962206c672481b1966a06c632f81b1871e3612021c47f00872cbc021c18900872b44021c05f0087111c021cad3008710dc021c44100870654021c7df00870f64021c57700872f24021c6fb0087038c021c327008704ac021c10700872b5c021c86100871eac021cad900871844021cae700871484021c52f008714c4021c1b100870a7c021c52300870204021c07f00872e34021c2ff0087010c01f442b89d610aa2bbc577155b2b4c556cae5155b2bb451546998d3236821ebcae307af19c41ebcad507af1a5c1ebc7cb07af2f0c1ebc3d7155b10f4556c40d155b280455642b98cbe0ae615c8bb9920637225ccc4871733122c09349079ca6241e01489078e82241e3398907935e241e57d89079b2e241e33289078cf2241e34089078ea2241e69889078c1a241e6c989078cc2241e33b89079642241e4c8890785fa241e152890791ca241e4838bc69573258c55ccad515730fc455cc43d15712e5e5638b648faf25c43ebc7d715c911665638458918b2b9421b450795da141e28388c492a714bc4a94b6994962da64b18a8696af08cc5abc23f0815288e5dc8c788c3712e430dca230c3513e627c8ad492032b8c480ca0112012c1e1e98b078b7e2c1e2e58b0795b22c1e371831a95d70ef4575cad515d72b64575cb9515d71c5c554c6e3155329644644a638782298e1dd8a6384f62b8a42bcdc710af19d442bcb1110af392442bcb3510af197c42bc38f10af0dbc42bc65910af348c42bc2fd10af156c42bc8d510af001c42bc4d510ad29862d78a619a162b32164c2c909d127ae62f89eb91f20e62459cc791167225c63b4857978e181a401c65710072dc4401ccfd1007344c401cd2d10071884401c87b10072d54401cb5715b11f8e33b87e3874e1f8e6e387e38cba1f8e43d8b688e6b392c39ace430e6b398439a477585c61dd632b877596e21dd667e87759a261dd66998775871a1dd66cb87758cca1dd61c087759b261dd6330877587521dd6340877596321dd66c787758cba1dd61d3877597662c1a348ce5f0d233974348c4b71c8515be56b856f81ee298a270c6870eb1133623684cd95d62bba200c99108033924200ce5d080339e4200ce7f08032b8c200c2fd08032b4c200c401099b170c266ce59099b1f04266ce43099b2304266c43d14a112c6549843e88b309b4577418595b2061649b8185830a11661788690871311644aa429780be0a5e0dd820880d701a4035cae100d7017c035cad100d7229c035c77500d71c3c035c80300d708ec03541f3863207ce0c9885682132b8c084c26f02132b84084c9f5021304240f9cb9704f504263f5810990c204262a08109965e04265e481098f2204263c2810989660426203810982560426533810982122112086c1f3021b2b44086c6a5021b1d34086c10d052f09b418d410d83e60436568810d8e9a0436352810d8cd2043614b810d8712043618d810d943e0436571810d821a12c63f184b1940e12c62b787ce87132aa414bc1f3052f2b4414bc6a5052f2bb414bc189145507ce22b81f395da07ce59d81f395c607ce33881f3899a22ca086cad7021b2bb4086c6a1021b2b84086c26f021b143c086c457021b04340f9c55b03e727d4266410d95ae0436576810d8a1e043622b810d8d420436570810d94c204364a8810d89ca043626b810d93ea043608681f3852e07ce21481f38a7607ce5cc81f2821b04341c4c4cd071109b62bb826d95da09b6569826d84da12c604984b18a1e12c659d84b195c612c633884b18cd612c62708ad084f72b4c13dc69d04f720645e8426d84f609b656b826d84da12c657684b195ca12c656584b195aa12c64ff84b187c612c656984b1946212c622184b195c612c61e084b1891612c624384b195c212c64d584b18c9e12c627484b1896227ae3a18ad091672b94459c441116728c4459c8b313d727fc4f5c9eb179706245e5cb2f179724ac51549eb8a5625fa266c487099b122c266caa1099b22cc29d44598cd627aa13dc27b15ad059622c816484db1334136cadb04db09b45e5cad7179713345e5cadb17970c641a544cd9676133657184cd899a15da59dcae516772bb422144cd95a6133626b84cd95ae133656384cd9596133657284cd899a2cee59d8bcb97962f360868bcd89c62f3614b8bcd95aa2f365708bcd95da2f362728bcd979a2f3e2878bcf835a2f3e56c8bcf93ea2f3e2568bcf88522f3e56b8bcf95c22f3e02f8bcf979e2f4e5e98bd195a62f465708bd192e22f463898bd18ca62f462608bd18dde2f463638bd18d9e2f461128bd097a72b5c5e9c5ef17a713045e9cad317a72bb45e9c6cf17a71b645e9c3f117a72f445e9c2b517a70a7c2204bd195a62f4641f8bd1881a1db651f876c979f2bb45e7cad3179f))))) (q (q (q (ReplayFast.packedGroup 6 0x25ea349c0d50d272bbc349c5f10d27039c34949499376041a43acad910eb218443ac0e310eb1b8c43ac94910eb175443ac1d710e9268e07189a3825a267e1aa8ad48b5710842d541af835e12424c9cadb13271f7c20e463d854a18f631e8ac292a31af4360428f851e2daa493c04315dd079e67981e783ce33d2123c247124f096c4724245848a249e12b88e48d233924348490982b62426074890988f22426008890998f224260b8899e91a328b456d41858d2e06122bcc57915c9099e1338ada91572ddc56a48778fbe10ca222c44515b5215e18d8ad4828306e40a0477595b61dd6430873286672bbc199cad706672b64199c877066501be031806e8363200c3ba406b80d62b8a047c08f036107065e28ae4830b07040c2480d93ce2b4a30dca250c351fce40688d083672acc0d9450b9612142a3f6cb1515dd1c7e38f8ada8fbb2e5c56d47b7883e22aa0b2c16515dd1dce43389268ee3110c57644ff8fe62b52075c0eb09fd1c763f68ad4888b1f7c22247178fba2b6a382cb7515b51b0e12287708463026c11846b58382285a268c0eb09a1199e38a86668d3b0c9c38243ef87de2b92347c68f15b11a564c98ada8bab062436145a596622b6a2bbc3bd1285101e2038ad48a7f24245764529884216921cdc657073505060e18140885b10b456d45238b5e2be2290c1930c9d09ee111827a89d7016c275c1010251068637b81a183421c620a0c14109d722cc56944d987521aca1aac69d06ab0d5456943b38cc20ece33183b39b420ece6c783b38b5e0ece5c98b1885d31dcc174ce7505d30ba41d9c3b707670ecc4d244d79b92135e56c84d790f6135e02284d79b2e135e3b484d796e2135e4d784d79a62135e30684d79b26135e33684d78cf2135e34084d798be135e30f84d78cf6135e33984d795ae135e6d084d791f2135e4c184d78cc2135e07484d78cee135e1f184d796aa135e59084d78cea135e59e84d887c70b4c1f1c6b5091d0eb66d083ad9b3e0eb64de815a85ff2b8c17fce7f1739094e04182528223371c088c67502232c44088ce4902231a44088ce7902230bf4088cad902232bbc088c46d02231734088c3b902231d74088cb350223197c088c38f02230dbc088c65902233494088cd2302232bfc088cb5102231ec4088c7b70223265c088c3c10223268c088c3ad0223044442b42978ee60a5e1d9829785d21a5213dc2171619075e52b843e8363024c0d8c09103631eec57141ad95da06b60b0849a82132b54084c71702132aa45bb408195ae02066d0808191f202061c7808185ea2a7203ec08100f903ce1e980f38b7e03ce3d580f38b9603ce371872a81a72874464404395ca010e5768043888e010e56980438086034e06980f3877a18ca069c04301a72bb4069cae501a7111c069cad301a709b4069c61d01a725cc56c407f942a01fe3528ad480872b44021c1bb00870424021c04300ff2b1c03fc1ad00ff03cc03fcaed00ff2b6403fc5bf00ff2b9403fcad100ff017c03fc43700ff110403fcad500ff06c403fc42900ff035403fc13100ff175403fc0d300ff01fc0ebc30103af08d401f41b195da06c657281b1888e06c656981b1886e06c622081b18c9e06c603b81b189fa06c64cc81b188c206c630b81b18a7e06c65c885ea835b04240d6c043035b2b440d6cacb035b2b1c0d6c1ad03632b6407941ad84de06b657681ad8a1e06b64a881ad80be06b657281ad886e06b622081ad8b7e06b630e81ad8a1606b612881ad87a206b604181ad842606b610681ad89ae06b60fa81ad852e06b624381ad88fa06b603b81ad89d206b627e81ad878a06b607e81ad806219f2079cacb01e72b94079caed01e710dc079c44701e72b4c079c04301e70424079c50f01e72b54079c0f3035b2b440d6c05f035b15040d6cad7035b2e540d6c1d7035b18740d840f384de03ce5d580f395a203ce02f80f381c603ce32780f3835a03ce5cc80f3826203ce21480f3810603ce04480f38abe03ce079827b81ea26fa0ebcae503af2bb40ebc43703af15040ebcad703af2b540ebc7eb03af21840ebc44703af2b4c0ebc44103af06540ebc6ff03af2ddc0ebc6cf03af1b640ebca6703af28fc0ebc2a103af0ad40ebc7a503af14a414f41b195a206c602f81b195ca06c657681b1886e06c62a081b195ae06c656a81b195b206c63f581b190c206c622381b195a606c604981b1835a06c618d81b196ee06c653381b18efe1c720d6cad1035b017c0d6c0e3035b193c0d6c131035b00fc0d6c07f08510426568810995ca04260dd810995da0426221810995c60426223810995a6042613781098a1e04264aa810994622b52021caed00872b94021c48b0087010c084c109035b2a8456a410995da0426572810995960426137810987c6042628781098d4204264a8810989ae04262af81098a3e04260d6810995b20426576810995ca0426221810995c60426223810984f62b52021cae50087064c021cdff0087122c021cad10087017c021caed008710dc021c441008722c4021c44700873244021cad30087110c021c46d00873d9c021cef500872b2c021cac70087317c021c65700872dc4021c043021334ec084c26f02130f8c084c50f02131a84084c9510213137c084c4d70213157c084ce5302133d54084c44d0213147c084c3b902130074084cb510213) (q (ReplayFast.packedGroup 6 0x8ac037c41f00df267c037c19300df268c037c1d100df2894037c2cd00df2b5c037c0e300df049c037c01500df033c037c27300df05fc037cbed00df129c037c33700df143c037c3c700df02b4037c60500df04fc037c3b500df2bbc037c36500df2bc4037c59b00df0b44037c07100df0cec037c33300df0864037c1af00df16d4037c54f00df07fc03741d195a6074620f81d184e607462dc81d1877a074656a81d18946074656881d18326074651281d185ca07460e881f781c607de1aa81f78a4207de5ea81f782fe07de09381f780aa07de02e81f797ae07de28781f78a9e07de05481f783ee08b6115822d894e08b61da822d95e208b64af822d843208b63a3822d95b208b6203822d95ae27fa115cacb0e4907de56981f78b7207de1de81f7894607de56881f795aa07de1aa81f781c607de09381f797ae07de13981f78a1e07de02e81f780aa07de0bf81f797aa07de17281f78ad607de44881f78ede07de3a381f7900a07de4af81f7937607de08381f7901e07de2ee81f795ae07de57781f792a607de25f887483a32b4c0e8c41f03a316e40e8c3bd03a315a40e8ca2503a30b940e8c19303a3128c0e8cad103a32b540e8c56b03a309cc0e8c33903a32e6c0e8c49f03a328b40e8c91b03a306840e8c33503a30c3c0e8caef03a32b1c0e8c22b03a313a40e8c49b03a3276c0e8c2ef03a3143c0e8c6eb03a309240e8c09103a326ec0e8c10703a32b5c0e8c8ab03a31fbc0e8ca4d03a30fd40e8cad903a308b40e8ca8f03a30f440e8c1f703a30adc0e8c19503a30a840e8c2a503a307443aa449b944a126e5f6849b894e126e24d8513878e144e0568513876a144e041851395e2144e07a85138206144e4dd829e84572b4c115c44704572b1c115c27304571c4c115c8a104571f9c115c34f04571e34115c78f0457129c115c51304572b84115c50f04571f5c115cae304571bac115ca8f04571b1c115c6b50457292c1154bed8a1e158a278cad309e30624278c4f10c9d10ae20f842a97d7111c5f5c6ff17d710fc5f5c5cf17d7024c5f5c3d917d70bec5f5c74704952f9e5f38aec97d32b1c5f4c61d15dd2f9e2df85ea97cb2b645f2caed17cb2bbc5f2c5bf17cb0f345f2c0c517cb11345f2c21314ad2c5656c8b1595de2c562df8b1494af295c5774be383262f8e2078be3897e2a6a5f0ca8d17c30d8c5f0c96517c32b5c5f0ca4d17c312fc5774bdf91ae2b4a5dcc44719212b4e2238ad296472b74591c61f1647365c591c66516471d04591c679164719cc591c68116471834591c7511647364c591c66116472c8c5dc444795da111e2238ae486bb165c1ae4bdd91d22392573c86f15cd069639881a497b70f9c1904bd9935e2f6656e8bd98c3e2f666cb8bd98cf62f663398bd985a62f666898bd99a662f665cc8bd99b262f663368bd98cf22f663408bd98ea22f663308bd98cee2f663598bd996422f665aa8bd98b862f661228bd996222f6658f8bd987c619d25a4cadb16931f7c1b04137826e2d225ebc7df136d027656c809d81e2027604e83d0974312f45d042e793560b9e27482e795a20b9e3a182e6958712f451d42db8bb60b6a48dc7451585135e26b891a92cb0c341a641a5834a1e7a25cc96509712f560718bd586aa04b25b7cd3b16dd0e0e10d854e86bb14b41aec35d07052f4e0ca8bd387b21b7a5e7c3cf01092f36109808494af295c1e245d78bae2b52475c74711d71cec475c74311d723ac24d4bcb86aa2f2e3f58718978b33d45e2c1ef19e52ee65718bb99cfe2ee63e08bb98b862ee65888bb98cea2ee632e8bb99b1e2ee658c8bb990f634b2555caab07012db65678b6d96da28b25cec3db173b1604543487790ee2b6a5ccc60d17330e045cccd3b17331eb46964b9781c622aa5c9c12b17272cbc09844db89b62b525bbc48b15c92dd621b8aec96d711fc1e24b3195da2cc62df85ea8d73345435cc5af16a90d6635c83598fd60d62457c273145d1b1645786c4948716fc521c5270c311b1652186c490372b5440dc35510352c560428bb6961b2bbc586c0f1161b0394586c311161b16fc2ce43f987f22b52562c0f1158b03bc562c7f9158b0394562c50f158b09cc2504989808a26263b4898996e22626074898985a6262604b89899a62262630689899b32262617a89899a2a26266968989963226266ca89898cda262633c89898d02262630f89898cf6262633989898cb226261b789899b22262633189898cee262659089899c9a26263a48989932226261f1898993121efe17a87bf8cb21efe1b787bf871e1efe24b87bf8b5e3682161cae5058711b4161cef505850c7656287be8573056c15ccb550573196415cc36f05730e3c15c4183863a060e0c1834c80ff1d1c03fc1bb00ff01fc568479785b21e5e3cb82dc96131394584c4dd15090d36139834c8fc31a943f0cad10fc30d543f0c0e30fc3049c3f0c7e1136d07e60fc8a84899f0fc42674aad89162b92522cae3148b153c522c19514892aa637c819494af02142a64a2d877a1c62514c6530bf12896139881c8fef065451445ab877a16aa2edc7f70bb51e261e98788818f049c063c5eb018f031c512c0df00ed285e5768aa093cf20d446c49b38f3226ce3d089b384c626ca4dfc53f15dd269656a89a586aa1bda4bdc07d053d215657788558c22215642a897b8b7e) (ReplayFast.packedGroup 6 0xc5c168cad905a30b94168c22b05a3129c168c33705a3143c168ca6305a32b84168ca0913e907de11081f7887a07de5498726835f0d8c1a6407d85a201f6038807d835e01f6570807d866e01f63f3807d952a01f65cf807d892201f6577807d95a601f63d5807d85ca01f6287807d878201f6452807d83ee01f6251807d904e01f6183807d95a201f60c9807d92b601f62f8807d8ec601f603e8578835f2b4c0d7cad5035f0b440d7c1af061f01c4187c273061f143c187c333061f0c3c19dc577067728fc19dc8a506770cec1b2c7ab06cb2a541b2c91306cb129c1b2c48b12c90c3e2f2830f95de0c3e1b1830f8a1e0c3e0ff830f84e60c3e1878365822e0d962b383658c120d3219dcad3067715dc19dca3d067728fc19dc8a506771eac19dca950677158c19dc9130677162419dc5bf067712e4577433392c61c02187cad3061f2b54187c3bb061f2b8c187c9f5061f0b44187c1af061f2a14187c1f7061f2f0c187c5e5061f25ac187c363061f2ae4187caef061f0c3c199c2e506990c3e569830f888e0c3e1dd830f95c60c3e4c6830f83920c3e287830f80e20c3e139830f952a0c3e2b1830f8a660c3e2ec830f92aa0c3e3dd830f8df60c3e56c830f847e0c3e2c4830f8b1a0c3e183847c85a32b4c168c44705a306bc168c07105a309cc168cac705a32b2c168c2d1061f2bbc187c337061f2b8c187c50f061f2b84187cad5061f158c187c9f5061f1764187c955061f0c3c199c6f903290c3e223830f95a60c3e571830f95aa0c3e4fa830f958e0c3e577830f84e60c3e34b830f8d560c3e0f9830f95ae0c3e187833397860cce3dd833397c62b62187cad7061f143c187cac7061f2bbc187c88d061f09cc187c3bd061f299c187c577061f28f4187c8a5061f202c187c61d061f046c187c4a9061f17a45c541ff83fe0c3e187833395ae0cce572833383e62a6a187c071061f0c3c199c7e706672284199c2e506672b9418bc19306990c3e253830f95ca121a168cacb05a3143457241ff83fe0b4656582d1894e0b46572848683ff2b940ffc42103ff06bc0ffc50f03ff07fc168c52905a3074454241ff80e207fe45281ff8f5607fe24381ff952a129a038cad300e309cc038c18900e31c4c038c89100e32254038c88b00e32b94038c07103ff2b540ffc1af03ff07fc168c42105a32bf4168c7b705a3106c168c81705a328fc168ca2105a32b84168cae305a3143c168c9f505a324a4168c56105a315dc168c8a505a310a4168c48705a3129c168c2d1061f2b5c187ca4d061f2954187caef061f16fc48942d195c20b4620982d18a8a0b4636582d195de0b4602f82d18c760b463ff8ba083ff2b4c0ffcae503ff06bc0ffcad503ff22440ffc71303ff06240ffca2103ff2b8c0ffc1ff05a32b5c06341ff95a607fe03881ff912a07fe57281ff835e07fe56a81ff831207fe38981ff912207fe44581ff83fe0b46168830f950e0c3e1de830f94420c3e571830f947e0c3e51e830f84e60c3e287830f8aee0c3e452830f818e0c3e1e1830f861e0c5e18b83338ac60cce19b833395c20cce4b1833392260cce29f8333898a162218bc789062f2b6418bc793062f077418bc91d062f0a2451d430f95a60c3e445830f95aa0c3e0c4830f8e260c3e448830f912a0c3e572830f835e0c3e0ff830f85a20c3e510830f95c60c3e287830f818e0c3e1e1830f914a0c3e2bb830f947a0c3e38a830f87ba0c3e253830f8f120c3e490830f95b20c3e2e5830f90b61702168cae505a32884168cae305a3143c168cad305a328fc168c3bd05a315dc168c0c705a32b5c168ca4d05a32954168c9bf1225031e56980c793fe031e09480c789d2031a0ffcad303ff06240ffc89503ff2b940ffc07103ff26ec0ffcad503ff22440ffc71303ff09cc0ffc4a303ff2b440ffc1f703ff07fc168c50f05a30f1c168c3b505a30b44187cad7061f1514187c34d061f1dbc187c055061f2f5c187c317061f1d1c4af42d195ca0b4652682d1845a0b4657782d186220b462df82d188fa0c1a166c77115c508b6569822d95b208b6529810883ff2b4c0ffc89503ff2b940ffc07103ff07dc0ffc4a303ff2b440ffc1af03ff22440ffc71303ff06240ffc27303ff13a40ffc99903ff2f840ffc9ff03ff25740ffcad903ff2b5c0ffc27d021106be4ed81ae83ef24d40fbca03151906be43884a6819f0c6c56b40c793ea289a056cae5086d01c6569807195ca01c60e88071883e01c65128071911601c644880718e2601c60c4807195aa01c603880ad815a031e4d580c78252031e27480c797aa031e56880c78e86031e31980c794f6031e51080c78f32031e5ef8ae2815b2b4c056cad9015b2b54056c3db015b0b34056cad7015b130c056c7eb015b1d9c056c3e9015b1e94056c109015b28fc056ca3d015b0a84056c913015b2a5c48e407195a601c656a807195ca01c60e880718b4601c620f8071944a01c644880718e2601c60c4807184e601c65ba8071944201c6571807180e202b628780ad903202b606380ad8bd602b632080ad80c602b617580ad95c202b62fc80ad8a9e27d2038cad300e32b94038c5a300e32884038cae300e32b54038c41f00e31c4c038c18900e313c4038c071015b2b44056c743015b235c056c50f018d01c6274807192ce01c606d850080df2894037c2e500df))) (q (ReplayFast.packedGroup 6 0x246067809195a202463898091833a02462748091812a024638a80918e22024657280918a1e0246037809189ca0246139809180c202463b7809180ba02464ae809180aa024657080918e8e02463758091859e02461ea809195aa02464af80918122031e3a280c795c6031e06381d1832a074656b81d1866207461f581d18b2e07464fe81d197560a0a0cecad3033b054c0cec189033b0d340cec0cf033b2b440cec895033b1c4c0cec001033b2b940cec50f033b01bc0cec4e5033b09cc0cec421033b16b40cec41b033b2bf40cec7b7033b15dc0cec5eb033b28840cec561033b2b8c0cec1d1033b018c0cec76f033b25740cec357033b0b3c0cec19d04032b54100c54f040315b4100c80704030bac39041d195a607462a281d195ae074656a81d194aa074652681d1947e07420e0cad30383054c0e0c18903830d340e0c0cf03832b440e0c89503831c4c0e0cae50383143c0e0c06f0383081c0e0cad503830704100cafd04031edc100c577040328fc100c56104031514100cad704032954100ca4d03a3233c48941c195a607060e081d195c2074606781d195a2074600081d195aa074603781d1840e074610081d182a607460c481d1869a074638981d195ca074628781d184e6074605681d189fa074627481d1933207462f781d18c9e074648d81d18206074608581d181b2074604a81d195ae07461f781d1832a074657181d192aa07461e381d1876a07464af81d18bd6074639d81d1920207461f5877683832b4c0e0c06f038306240e0c71303832b940e0c41b03832d3c2ca40cf8312033e03780cf819e070632681c195c207065a7899a819f2b4c067c713019f0624067c06f019f033c0e0c4e503832b540e0c743038307043cc40cf95a6033e0c480cf869a033e0e880cf8e26033e57280cf8a1e033e03780cf89ca033e13980cf95c2033e56a80cf8946033e1e480cf8d4a033e3a180cf914a033e51080cf8ac2033e10080cf840e033e57180cf84a2033e4fa80cf85d6033e2a280cf819e2b620e8cad303a31c4c0e8c18903a301bc0e8c4e503a31cf40e8c1d1066f1e6419bc7a3066f081c19bc969066f0cdc19dc999067704a419dcb4f06772b8419dcad3067719a419dc73d06772b9419dcad50677246c19dc1950677288419dc9ff0677240446e433795a60cde037833789ca0cde39e833783a20cde4b483378f460cde3348337912a0cde572833788360cde3db833795c20cde0ca833784fa0cde510833792020cde5718337914e0cde56a83378c620cde2e78337835218f20e8cad303a31c4c0e8c18903a32b940e8c06303a319340e8cae103a3106c0e8cb4f1331000656a800195a600061de800195ca0006037800189ca0006251800195a2000600081d18312074638981d1912a074657e81d183a20cde39d833483a32b940e8c1d1066f2b4c19bc3bd066f128c19bcad1066f2b9419bc001066f225419bcafd066f1c4c19bc189066f13a419bc3370677015419dc103067726ec27e433795a60cde1de833789460cde568833784e60cde287833780de0cde272833780020cde0c483378e260cde5728337912a0cde57e8337866a0cde4ab833781220cde57183378dd60cde3a2833789d20cde04a8337866e0cee56b833b8e2a0cee388833b86220cee0ca833b876a0cee08b833b93320cee05b833b80c60cee103833b80c20cee4ae833b8abe0cee3f9833b95c20cee198833b93fa165a19bcad3066f2b9419bc3bd066f000419bc895066f2bf419bc713066f062419bc4a3066f2b4419bc4e913fd0cd65cd833592ee1cda188c7470623255c188c08912bd0006572800182a60006450800180020c4656b8311958e0c460f98aee8003054c000c8a100030004188caef158d01c61de8071915601c2000c15300032284000c3bd000301bc000cae50003143c000c4e5000309cc000c00106230b94188c1f306232f8c187413b82762c32187cad3061f1aac187c697061f128c187cad1061f2b64187c407061f1fac187c957061f034c187c08f061f2964187ca55061f120454442e5888e0b961de82e5893e0e72000c44700032b4c000c06f00031374000cae100032b94000c1830003107c000c4df00030ef4000c4a300032b44000c50f00031394000c27300032074000c19300030c44000c33500031afc000cad90003038c000c35500031cfc000cae30003101c000c6e10003049c000c79b00030654000c66700031d1c000c6eb00030174000c05500031d7c000c76500031bec000c00112bd0b4656b82d1820e1e5a09ec7a7027b163c09ec7ab027b2b5c09ec107027b04f416c41d183260d320a9c2e502a70d340a9c19315c901be0378ae480fb2b6403ec56900fb15f403ec5bf00fb0f3c03ec54f00fb284c03ec73b159d01c656c8071877a01c62b48071887201c619c8b6080df2b4c037c07d00df01c4037c06f02a7054c0e8ca7703a31bdc0e8c33903a31d1c0d6415395aa054e287815380e2054e0a981d1914207461728a2482a72b4c0a9c07d02a707440a9c07102a701bc0a9c27302a71f7c0a9c7e702a70d3c0a9c50d02a72fb40a9cae102a72b8c0a9c13f02a727d40a9c54f02a7054c168cb87035907fe02a812680fb2b5403ec07d03ff2b5c0ffc44703ff2b4c0ffca2103ff2b8c0ffc1ff05a301c4168c27305a3064c168c96505a3) (q (ReplayFast.packedGroup 6 0x2a34054ca4d01532b5c054ca8501531084054c1f9015316c4054c36301532f84054c1af01532b94054c4e901532b64054c0a901ef0f1c07bc3b501ef0bc407bca9301ef180407bc2210e4d037622380dd95a6037603880dd95de037600080dd8fce037644980dd912203760a980dd8a1e037603780dd89ca037613980dd8946037656880dd81ba03de26480f78b6203de26580f7950a03de0fc80f7951a03de3eb80f795c203de2d580f7949a03de4b580f786c603de5f080f795ae03de57280f78d7e03de1a680f789d203de56c80f7862a03de1e380f7876a03de57180f7907e03de17880f783ee180206ec44701bb000406ec89301bb224406ec50f01bb01bc06ec4e501bb09cc06ec3cf01bb2b6406ec0f701bb1bac06ec8eb01bb2b8c06ec0dd02bb29440aec1f90b51037622380dd95a6037600080dd81ee037647580dd95c6037625180dd95a203763ef80dd84e6037628780dd87aa037604180dd879e037656c80dd8ef2037637580dd8416037603880dd95de037644980dd912203760a980dd80de037627280dd86aa037634b80dd8d56037609d80dd94de03762b580dd8b4e037606e815d903a2b9207bcad301ef0f3c07bcad901ef082c07bc4a301ef2b4407bc07101ef2bbc07bc00101ef224c07bc15301ef01bc07bc4e501ef1bdc07bc63501ef269407bc40701ef1aac07bcad701ef03dc09dcad302772b6409dc1f902772a3409dc2a102770bc409dca4902772a4c09dc27b0e4d03de03780f784e603de2b580f78b4e03de10f80f781ba03de40e8ae481bb09cc06ec0e301bb05fc06ec34101bb2f5406ec12701bb040406ec0f701bb017406ecaf101bb037409dc3b515c901c65698071800201c63f38071912601c63f280718fb601c644880718fbe01c60a980718a1e01c6037807189ca01c61398071833a01c61de8071823e01c6251807195a201c62a7807180e204ee542813b961204ee2b5813b8b3e04ee562813b843e04ee1e7813b95b204ee09d815d83060576567815d880e057656b815d8632057656b815d841605761a4815d831e057616f815d8a320576276815d82ba070615181c1820e070630081c18b7611c20c1cad303071aac0c1c69703072b640c1cae10307153c0c1c74503071e340c1c3d5030723ac0c1c80503070f2c0c1c08f03072b8c0c1cbad0e5d04ee1de813b819e0652038cad300e32b94038c50f00e30004038c7df00e309cc038c19d00e30ef4038c4a300e32b44038c54f00e301bc038c11f00e3224c038c89100e3054c038c4e500e307cc038cad700e301c409dca8d0277293409dc13b03072b640c1c30f115504ee09d83ce80e32b4c038cae500e30004038c7e700e307cc038cad700e3064c038c42100e3143c038c7df00e309cc038c19d00e30ef4038c4a300e32b44038c54f00e301bc038c11f00e32b14038c21f00e32074038c0710307060c0e0c20b0383038c0e0c355038307fc33e419d800206763f3819d80de06760ce81c1884207060e081d195c207465a781d1915e074657281d1832607464ce834c83832b4c0e0c153038306740e0c50f038309cc0e0c3630383258c0e0c96b0383104c0e0c4bf03832b5c0e0c94312250676569819d80020676037819d89ca0676287819d82a60676449819d833a070626e81c195c207063ef81c184e607062f581c18b7607063fc81c195ca070622181c18326070657181c1882607064fa81c195ae07062a781c1842e2e2a0cec273033b2a140cec577033b28fc0cec53f033b06740e0cad70383104c0e0c19315c90676569819d8e02244a06ccad301b30f3c06cc6e901b3153c06cc89b02c1033e22380cf8df2033e37586f68123111c048cad301230654048ca2b01231be4048c54f01232554048c163170d0006223800180020246572809182a6024628780918122033e45080cf958e033e2f580cf9286033e51080cf97d2033e57780cf95aa033e0ca80cf95c6033e4f680cf95a2033e06780d981b206760f98ad681b32b4c06ccad901b32b5406ccac701b32bbc06cc15301b3143c06cc27301b3172c06cc7eb01b31b6406cc0d9033b0d540cec43d033b29540cec1f3033b1e940cec19309d1036656980d982c2184a067cac7019f2bbc067c153019f08ac067c50f019f09cc067c489019f121c067c55f019f17ec1a640c7853e031e28080c781f204ba048cad30123033c048cad101231c4c048c18901232b94048c50f012301bc048c4e5012309cc048c34d01230704048c19d012302b4048c4e901230254048c091018f13f4063c999018f040c063cad5018f031c06cc79f01b31cec06cc3b50621031e56980c78312031e0ce80c7819e031e56880c78e26031e27480c7912a031e05680c78122031e27e80c781b2031e1f780c795c6031e0ca80c7824e031e56a80c781c6031e48d80c795ca031e2a280c795ae031e4cc80c787ba031e08580c78206031e1a680c7812a031e0e080c78e2a031e38880c78a1e031e03780c789ca031e13980c78662031e1f580c78782031e1e380c7876a031e00480c795c2031e06381d18e8e07465c381d18f32074625981d18dee074618d81d18992074641581d1914a074656c81d1950e074624181d185d6074646681d1850607465e9854e818f2b4c063cae3018f2554063c95f018f1f24296409195a602460c48091869a) (ReplayFast.packedGroup 6 0x3de27685a281bb2b4c06ec71301bb143c06ec0f701bb0d5406ec0dd02a72b4c0a9c74702a709240b040dd95a6037638980dd8002037639680dd86aa03762e780dd8dee037606e815395de054e2238153832a054e38181539092054e30e8ad8824b2b4c092c119024b143c092c0f7024b1c4c092c971024b2b84092cae5024b24fc092c00113dd046656981198a1e046607b811986aa04663898119823204964b881258fae04965708125824a054e000815393de054e2ad815389aa054e569815382c22b02092cad3024b2b94092c355024b1c4c515411995a60466223811981ee046628781198c560466543811987b604664f2811981ba04665778119877a04661aa81198e26046609281198ca60466324811980c60466570811995a2046600081198c3a046658b811988660466396811993de046656c81198f1a04661938119945e0466430811994ba04662ec81198f2e046608c815390f2054e57181538982054e42485ce824b111c092cad3024b0d54092c713024b1b1c092c227024b0374092caef024b28fc092c3bd024b1874092cad9024b06544ac40dd81ee037628780dc81ef2b4c07bc27501ef09cc21940dd81ba03de35d80f781ee049640c8ae481ef2b4c07bc71301ef000407bc87701ef274407bc9ef01ef099c07bcad901ef1cb407bc32701ef037407bc0f7024b2b84092c12502a720ec572412595a604961aa8125877a049638981258002049643b812593a204964f7812584ce049656c81258e5a0496193812581ba049607b812595c2049656b8125824a054e2ed81538a6e054e24e81538e8e054e56881538faa0f42092cb2b024b2b84092c9d7024b2a1c092c3db05b903de56980f795ae03de1aa80f7965603de07b8125849204963a381258a6e04960a881258a160496374812593ea049657181258a1a2b9207bcad302c1037656980dd86aa037638980dd8a0a037656980dd8002037613380dd95b2037638980dd93de037643b80dd95c2037657280dd9072037649e80dd832a037626a80a88137111c04dcad30137065404dc443013728e437f407187122b4a037cac7124d000656a8001888e00060a98001800201be448806f813601be287806f832a01be2bb806f912601be038806f80de037631f80dd83a6037606c80dd8fbe037613980dd914a03761b180dd869a037635f80dd85d6291206cc44701b32b4c06ccad901b3256406cc2f101b3202c21f40a9888e02a656980a98dd202a61e880a9812602a658580a991361be2037c44700df2b4c037c15300df143c037c09b00df15dc037c07100df2bbc037c00100df1f9c037c89300df2244037c7df00df01bc054c4e5015309cc054c8a5015328f4054c0a901b32a1c06cc58301b3134c06cc4dd01b3132406cc5ad01b30c2c06ccae501b32b8406cc0d901bb157c06ec19301bb288406ecad901bb077406ecae301bb298c06eca0913e902a656980a9888e02a604d80a9947e02a651e80a9832a02a603880a995de02a600080a98fce02a644880a98fbe02a603780a9949a02a652580a995ae02a605480dd82c203760d680dd92b2037613c80dd824a037611880dd95b20376556896481532b4c054c1530153143c054c09b015315dc054c07101532bbc054c00101532244054c7df015309cc054c6a50153202c054cae501532b44054c1930153153c054c965015311bc054c0e501ed026e223809b80e2026e577809b8002026e449809b9122026e3ef809b82a6026e287809b80de026e272809b84e6026e04d80a981ca02a609280a989a602a626a80a98b6602a612480a9950a02a60fc80a995c202a604980a997c202a64b580a995b202a607b884081372b4c04dc0010137224404dc7df0137143c04dc2730137026c054c2790153153c054cad101531a940b0409b888e026e038809b95de026e000809b8fce026e449809b9122026e3ef809b82a6026e287809b80de026e272809b84e6026e06e809b8152026e04d8163950a058e0fc8163951a058e524816382fe058e56c816382c6060e13d81838996060e570818392d6060e35f8183907e2b8a0bfc4e517c1058e4a181639272058e5698163888e058e56c81638e4e058e39081638db2058e316816387e2058e049816395c2058e5a78ac081372b4c04dc0010137224404dc7df013701bc04dc16301371fe404dc09b0359058e287816382c617aa054cad301530374054c07101532bbc054c00101531f9c054c89301532244054c7df0153054c054c50f015301bc054c27301530d54054c6a501532b44054c0a902ff13240bfc3cf02ff2b640bfc0f702ff05fc0c1c7470307101c0c1cad703072b940c1c41f0307064c504417f95a605fe56c817f800205fe037817f89ba05fe570817f8d4a05fe568817f80e205fe449817f8fca05fe3ed817f912205fe3ef817f82a605fe287817f89ca05fe139817f849205fe25d817f812605fe571817f82fe060e292818395ca060e20f81838326060e39f81838dde060e4a1863e82ff111c0bfc1950df50576111815d842e1fe207bcad301ef2b6407bc6a501ef2b4407bc6ab01ef1a5c07bc43d01ef0bc407bc08f01ef2a4c07bc24901ef1c9c07bc223170d02a656980a98d4a02a656880a98d5602a634b80a986aa02a627280a983f202a621e80a9815203de1e7813a81532b4c054c4e50153)))) (q (q (ReplayFast.packedGroup 6 0x976430825d8eea097613a825d84ba097e2b4825f972a097e5b6825f8bba097e567825f8622097e0ee825f95a2097e2a7825f8e8e097e12f83cb87961a963bc86a58e5e1a9642f86a582ea1a9654986a484bb000412ec6c904bb2b5c12ecae504bb2b5412ec77504bb09d412ec51104bb1f9c12ec93f04bb2b8412ec25d0d9f1704367ca4d0d9f29b4367caef0d9f1874116425d90c2097656a825d8fd609763c2825d8ef209763ad825d8f020976203825d8b9e097612e86cf83ba1b3e4be86cf85121b3e142885e8d9b2b94366c41f0d9b0624366c9ff0d9b13a4366c48315a11b2636486cd84ea1b3606e86cd83121b363f386cd8d7e1b3657286cd95aa1b3657186cd8a221b3649f86cd95c21b3625d86cd93761b2e20f86cb89d21b2e22081068d930374364cae50d93107c364c1890d932b54364c6c90d971d0c365cad10d9713a44ff46c995ca1b2600086c986c21b264a386c9864e1b2643386c982ca1b2657786c981ba1b2620f86c983121b2636584408d77144435dc0dd0d772b9435dc41f0d77062435dc0010d771f7c35dc7cd0d772d2435dc3270d771aec364cae30d932804364ca0b0d931b24366c4450d9b10b4366c9470d9b2bbc366c1650d9b2b5c366c4410d972b54365c8c70d97041c365c0e30d970d642e746c995ca1b2620f86c988821b264dd86c98d921b2e56b86cb918e1b2e08386cb81c61b2e4d586cb82521b2e2e786cb894e26ca364cad90d932004364c4190d9317ac364c5070d932bbc364cacf0d932c54364c2990d93086c3f646bb95ca110a334cad90cd319a44ef46b98c0204aa35ac4c90d6b134c054469789121a5a107c20f089d0d465c383518b6e0922051c72d014721241a0409f813e028e05183508d571cb40e7c849039d1a9607586a585da1a9610987ec8d2f2d1c227467195de19c62308aa48cd72b64335c2730cd709d4335c8610cd71cac334cad50cd32b64334c5cb0cd307744554667907a045a07acae501eb045c07ac97f01eb270407ac0f50ccf0154097464f80aa193e280864f853e193e07a81968c932184324c7730c932b5c324c5430c8918fe139863f84ea18fe19f863f885a2c522cfcaef0b3f16742cfc59f094118ce58889f08c5b118c578462b84ea18ae13983be82ff087c0bfc17f0c57278c309c4bb15c50f4e1e98aec875b342c1d6c65d075b0eb424745fb95c217ee32385fb917e1bba258cad90963074c25845e995b617a63ef83be8bcf1f3c2f3ca210bcf0c6c57145d197722f6226bcbb909ad0ae65dc82b985722b4a03fc07f15a5128e2518ad28b6b1f8456945ad90ee2b4a2d3cbb91311166e5dc87be888f111c554459595a616565dc8a608b1f2ee435c43e397720f8a079c0f315a516365118ad28b132c1c569410982122b4a2c2caeb15a50f5e1eb8ad287672ee41d9458395722b4a040cbb90101159e5dc89ea8ac7225c5694179888e05e22a2c66715a514fe3868ad28a7b2ebc5694533948e2b4a0c2c18515a50e8e1d18ad28a5b111c3dd41b195a606c65dc81b08a4b2204569452195a614865dc8bb28a332b4c28ccbb91005144e2238bd08a1b2b4c286cbb91599142622386d28a0b22cc5694401888e1002086c10d15a5123e5dc848e89bf2ee429e44c59772239a261cbb916a90b4e5dc82d289832ee45b844bf9772161215fcbb9057d12ee4fa8ad28973244c56944b58ff62b4a0b0c16115a512a622389e8894f235c5694261977209821f9c3f315a51276223894a8937111c4064497888e27b20a6c14d15a512464d38ad289132554569448392e62b4a240c44712b111c64108ad280db01b4569446f92062b4a21ec6d115a510ce223883e8827216c56941599772056215dcbb9057510365dc849687332ee41cc42f597720bd21d2cbb907490e865dc83a086e32ee41b843f5888e18b2157c2af15a50fbe3198ad287d7193c56943e98bce2b4a178c2f115a50f0e2e88ad2873b1494569438989462b4a1b2c49d15a50d8e22384c086af111c25a4177888e05da1a7c43d15a5065e0cb8ad28693263c5694341888e1c0a19dc40d15a50cde22386fe863719c456943198cd62b4a18ac66915a50c463558ad2861f1bc456942df8de62b4a167c71515a5099e3888ad284631c4c569422b8d2e2b4a113c6a515a5082e3668ad2840f1b6c56942018d922b4a0ffc6e515a507de36e8ad283e71b5c56941dd8dc62b4a0e9c6d915a507463678ad2839f111c28441c1888e1bea0d7c4470df106b602c81ad806204a20cec0010695063e2368ae483072c640c1c379030734ec0c1c7ad0cb105fe041817f843e093a005cad300172ee4005cda10017240c005c76900172dc4005cc5f00172b5c005c8f9001703a4005c2d30017025c005cd13001734cc005cb990017364c005c661001719dc005cb210017394c005cd3b00172b74005c61f00171d04005c6730017365c005c665001719e4005c68100171d44005cae100172f64005c8e90017204c005c8e50017073c005c803001722d400540498256012601f8049809218020b1c093024b2ca412740dd81ba2b5208cc50f15d903de2ee8b6a81bb2bb406ecad301bb037407bc00110ed037656980dd824a037608c80dd86aa037638980dd8002037621980dd8e5a037619380dd81ba03de51680f7973603de3c680f78d8e03de59580f7904a) (q (ReplayFast.packedGroup 6 0x297403ec86900fb02640c34069864e01a656a8069832a01a62f5806982c201a635a80698f5601a613c806997da01a60a783ce805b143c016c0dd005b01a4016c02d00fb2b9403ec00100fb065403ec44300fb044c03ec07d02871b340a1c483028721840a1c77502872b440a1cb4902871f9c0a1c14302bb05d40aecae502bb24fc0aecae102bb2b8c0aecad502bb153c0aec5eb02bb250c0aec79302bb172c0aec15d03ab085c0eac1ff03ab07740eacbed03ab24a40eaca1503ab21640eac6df03ab1d1c1074175890605d6568817590c205d656a81758fd605d62b48175972a05d6567817583ba05d62a781758e8a24ca0a1c7e70287120c0a1cad1028721840a1cad502871fac0a1c54f02870bec0a1c21d0287084c0a1c5eb028724b40a1cb9502872b3c0a1c3dd02870c440a1c1dd02870fa40a1c7790287217c0a1c23902e901f6089807d95ca01f6221807d95c601f60ca807d80d201f6016807d800201f656a807d95b201f603e81438bd6050e4a181439002050e2e281438fbe050e3f38143927e050e57081438976050e2a781438426050e49681438ff2050e1ee814397da050e42c8143839a1a5a03ecad900fb044c03ec0dd00fb2b9403ec43700fb110403ec8b100fb110c03ece7f00fb2b8c03ec19500fb01a403ec02d00fb062403ec00100fb37fc03ecc5f00fb3d9c03ecad500fb0ef403ec56900fb0e2403ecad100fb01f40a1caef02871ab40a1c86f028710640a1cb49028727ec0a1c7db028734ec0a1c54f02873cdc0a1c93f0287084c0a1c21b02870f3c0a1c83302871fe40a1cae10287394c0a1c2b702872fb40a1c9290287050c0eac6cb03ab38ec0eacd9f03ab097c0eaca2d03ab2e6c0eac7ef03ab1bac0eac8c903ab165c0eac6df03ab0a2c0eac8e103ab228c52d407d877a01f61c4807d95a201f62b4807d95b201f6089807d80d201f6000807d837a01f620c807c837b1f7c0dec7e7037b153c0dec213037b086c0c3c7f9094101f656a807d877a01f61c4807d95a201f62b4807d822601f6572807d800201f61b0807d864e01f603e8be4822701a4089cae502270004089c27502270cfc089c42d02272004089c41902272b64089caef02272edc089cbe702270214089c56902270f3c089c57d17c901a6287806981ba01a603481138216044e56b811280d32b5c034c06902272b94089c441129101a635f806995c601a606e806995ca01a620f8069831201a6274806995aa01a6094806980d2044e25d8ae082172b94085c41f02170624085cad5021713a4085c9ab02172b44085c38902171d0c085ca7b021718dc085c799021709d4085c6bf021724fc085cae300d712ec570402d81ba00b6572802d883e00b60c4802d95aa00b6288802d8d7600b612e802d888200b64dd802d805a01ae56b806b918e01ae083806b97aa01ae274806b935601ae094806b95a201ae085806b943e01ae0ca806b95c601ae18c806b866e01ae089806b95a201ae571806b863201ae288806b80d201ae253806b837a01ae268806b95c201ae39c806b915201ae1ef806b830e01ae03581d587ba07565c283e082172b44085cad502172df4085cad102172b64085cad50217287c085c5eb02172b8c085c5c50217042c089c4bb02270e24089c74302272b84089ca7b022718dc089c799022709d449f410b95ae042e56c810b894e042e0ea810b8e8e042e599810b8b0e042e2c5810b87a2042e151810b89de042e19f8112805b0974016cad9005b1444016cae5005b0004016c02d021709d4085c33f02172004085c419021717ac085c63f021715a4085c2130217086c3f6402d81ba00b6288802d95ca00b620f802d831200b612e802d95b200b64dd802d888200b6000802d8d7600b6167802d84ce00b656a802d850600b650f802d8bd600b64a1802d832a00b6571802d900200b63d5802d8b8a00b63f3802d927e00b6570802d897600b62a7802d842600b6496802d8ff200b61ee802d97da00b642c802d800e00b6072802d839a00b6227802d8a1600b6244802d805e00b6454802d805a042e463810b8e1e042e0cb810b8662042e3bb80c78216031a141c25d05072b64141c6bb05071444141cae505070ef4141c56905070e24141c85d05072b44141c54f05070f3c141c2b705070a0c15fc7f105990a0e56a828381ba0a0e35d828384ba0a0e56c82838ad20a0e2888283877a0a0e1c4828395a20a0e2a78283879e0a0e15b828384260a0e00082839bfe0a0e69d828398be0a0e572828383120a0e4dd828388820a0e45882839ece0a0e79b8283927e0a0e456828389920a0e41982839ca60a0e57182839cfe0a0e5f6828389420a0e0a1828395de0a0e35682838d960a0e71d828388320a0e6cf82838fb60a0e12f828397360a0e464828284bf372412fcd8504bf2b6412fc87b04bf011412fcd9704bf195c12fc4c104bf148c12fcd3104bf183412fcd9304bf19b412fc67904bf1a0412fce4b04bf398412fc66104bf19dc12fcb2104bf391c12fce5d04bf39e412fc68b04bf16bc12fcef504bf2b9412fc2cf04bf2b5412fc31104bf13c412fc58d04bf133412fcd0b04bf03a412fc2bf04bf0f8c12fc4c304bf1aa412fc52104bf2cf412fc65b04bf2c4412fc31304bf0e5c33f425d8d760976288825d8002097656a825d8d92097656b825d8fd6) (ReplayFast.packedGroup 6 0x18f4141c7f10e0d09e630e8ad884cb04fc251425f832a097e221825f866e097e18c8ae284bb2b9412ec25d04bf0f0412fc25b15c1097656a825d95960976572825d877a09765f4825d95b20976237825d8ed20976260825d958e0976577825d88da0976256825d9b8e097677a825d9ece09760a1825d87720976539825d947a09766c2825d80520976113825d800209766ff825d832a0976221825d8882097612c825d95c6097673f825d916209760c4825d84ce0976167825d84620976447825d863209764bf825d98be097619b825d81d20976169825d812e09761b2825d8e86097612d825d89060976428825d95c2097672a825d95ae09766d0825d88b20976692825d88360976320825d93fe09763a0825d9a160976441825d8f32097657d825d9a62097608b825d825e0976339825d9a260976321825d9b2e09762f8825d80f60976332825d86d6097633c825d85ea09762d3825d8d02097669d825d8ea2097635e825d84fe0976191883084b70e2412dc3bd04b72fa412dcad904b7120c12dc45904b72b5412dcae504b729cc12dc3c904b7223c12cc19504b3110c12cc49715c5060e3108182849b253c322423b86221db20fdca5503f72b540fdc7eb03f72a240fdc40703f707ec11dc779108908e602f85408437000410dc7e70437200410dc50f0bd5085e0718b92841f27144dc419983322b520fbcae503ef23140fbc12f03ef110403441e38842078e20d81e38f962b820eac06f005906f6576843683331d340ccc2270ded05d62a08ad682bb1eac0aec5890e55053e563844482873d5409fca770059045657181158e9e0f5a089c38f0227130c54e40fb93820f12077c25b01df0964077cad501df0684077c38901df2324077c0e301df2e9456840eb83d2045206fcae501bf04a406fcba91331030e00080c39bfe030e42980c38052030e56c80c390f6030e3ef80c39a76030e02280c39b2e030e33d80c38ce6030e0c580c395c6030e19d80c39cfe030e72980c395c2030e01680c39eaa030e06e80c398be030e57780c38b9a030e23a80c38b7e030e06180df95ae037e6cf80df80da037e54280df8cca037e49a80df8982037e4b580df87e2037e33c80df904e037e41580df905e037e77a80df8a46037e28280df831e037e3e080df8476037e34080df8e5a037e67a80df988e037e69880df81d2037e3a880df83fe037e1e180df99fa037e30680df8b1e037e3a980df8e1e037e51980df9b26037e69680df9196037e79b80df8cc2037e58c80df9c7a037e33b80df9b1e037e72580df9642037e32e80df9cc2037e72380df8cea037e73b80df9cba037e58880df8d16037e73980df93e2037e72180df8d12037e2fa869a81872b64061c18b01870c94061c29501870c14061c1f701870fc454240af95b202be17880af831202be5ea833681431f7c050c27501431ad4050c0cf01432fb4050c1990143089c050c527171d027e074809f8986027e32c809f86de027e1c7809f85fa027e32f809f8626027e59a809f9cea027e1d7809f913a027e00d8158813b20c40d840998b3a0266078809995de026656c809995d2026614c80998a7a0266516809983820266188843c80fb2124395407595b201d6577807586c601d641480758ce21492034c32700d3041c034cad700d31eac034cae712f500b606e802d800200b601680698c5601a62f480698a1e01a64f78069813201a656b806980d201d603a807d8ad201f6269807d889e01f62ad807d849201f6283807d82c201f606f807d818601f6572807d81c601f6083807d883e01f6245812c80eb026403acad700eb01a403ac00100eb00b403acad500eb27bc03ac50f00eb1cb403ac32700eb17a403ac62b00eb01f403acad900eb147403ac94700eb2bbc03aca5d00eb061c03ac09f00eb093c03ac09300eb028403ac0af00eb03ac03ac09d00eb156c03ac07501df1804077c08301df2b44077c22701df1aac1b240eb8a6203aa04ec4dd013b2b8404ec0fb013b040404ec09d01df021c077c0890c2502be57780af8a5e02be057855e8143028425540eb83c6099204ec0fb013b040404ec4dd013b2b8404ec17f0c0101f656b807d864e01f6124807d84a201f6075807d843201f6106807d842601f6496807d94f201f63fc807d80ea01f65f6807d816201f204cc001013300b404cc9ef0133143c04cc72d01330c9c04cc5e9013318ac04cc9df01332d9404cc7ab01332b6404ccaef0133187404cc507013302742cf4069800201a6016806995aa01a64f780698a1e01a63968069864e01a6315806980d20266113809995a202660e68099961602660da8099813203be56c80ef8a3a03be4a380ef95de03be52e81868133000404cc02d013327bc04cc50f01331cb404cc32701330efc04cc5e9013318ac04cc1bd0133093404cc54f01332b0404ccaef013303bc04cc4c90133086404cc20d01332d9404ccae501332fb404ccad701330ed404cc3c7013304fc03ec6010f2d01a60008069805a01a656a806993de01a628780698c5601a6034807d89a601f60e6807d8ab601f6568807d832a01f624b807d8c5e2b8a034cad500d31d1c034c5cf00d3176c034c43900d30004034c02d00d327bc034c50f00d31cb4034c32700d30efc034c5e900d318ac034c06900fb2b6403ec51d00fb251c03ecaef00fb))) (q (ReplayFast.packedGroup 6 0x2b8c158c8fd056323ec19b41a395da068e00081a39ece068e0a181a3852a068e43381a38772068e56581a3877e068e16781a395ca068e52081a381ba068e57781a3908e068e43181a395c2068e4f081a38792068e56881a3827e068e51e81a38c72068e46c81a38ede068e25981a38c8e068e0d182b18c4a0ac609382b185620afe21082bf902a0a92158cd0b05632bb4158c00105632b94158c46d05632b84158c9e1056305b4158c14305633d9c158ca3d05630ef4158c7b505630a24158caf305631874158c21d05630a54158c86705630ee4158cacb0533248c51d429592f20a561b08295958e0ee2145c41d05172184145c979077108766e3821d82da087677a821d95c208766ff821d9b0a087646c821d8a7208764f0821d834608760d5821d98be08763cc821d8ca208760d4821d942a08763f5821d90c20876360821d8e5608760ee81d6835311bc0d4c769035313040d4c9af0353394c0d4cae1035300a40d4cad7035336840d4c8f903531d040d4c0e9035319cc0d4c2d30353344c0d4cd3303532e640d4c38d035336640d4cd93035319940d4c661035319e40d4c67703531a040d4cb2103531d440d4c99103530bf40d4c1a5035319d40d4cb11035339240d4c691035339e40d4c7350353265c0d4c05703531ed415241a588de06963b481a58982069616981a59a26069632e81a59b1e06960c181a58986069612281a5963e069620481a59a760f8a0b6c26702db2194395416b95ca110a0b4c3bd02d31c24516407b82d6045a035c26500d70004035cdff00d708c4035cc5f00d72b94035c2cf00d7099c035c18900d72b54035cd8500d70fbc035c36500d728f4035ca3f00d7089c035c3bd00d70974035c5db00d70694035cf3700d7143c035c19500d7110c035c43700d71104035cae300d739fc035c4cd00d722c4035c31900d70cdc035c17900d7214c035c16900d70d84035c32700d71a64035c84900d72b64035c87b00d71874035c58d00d710f4035c5eb00d7250c035c30900d701a4035caef00d71ab4035c80100d71e54035ca0f00d72b5c035c16d00d71aa4035c1a900d701ec035c6a100d708e4035407b9b0a01ee62f807b916201ee32b807b898201ee074807b85a601ee04b807b95f601ee6cb807b8cca01ee33c807b8d0201ee698807b805201ee3a0807b8ce601ee56a807b8e8601ee77a807b95ca01ee685807b879201ee3cc807b9a2601ee570807b9caa01ee031807b8c8601ee20d807b878201ee3a8807b824e01ee418807b822e01ee13f807b85ea01ee261807b917201ee58b807b89aa01ee1b5807b870a01ee03d862883532bbc0d4cae5035313340d4c50f03533bd40d4c4e5035327840d4c819035321c40d4ca69035315940d4c26f0353243c0d4c7b70353342c0d4c50d0353045c0d4c24703531f0c4ca416d844e05b60c4816d9e5e05b6796816d956605b630d816d8f6e0b9a0b4c36502d306540b4cad502d3089c0b4cae502d3110c0b4cae302d30c640b4c33702d3214c0b4c17902d310dc0b4c44102d322c40b4ce7f02d306940b4c50f02d33cdc0b4cf6702d30fbc0b4ca3f02d328f40b4c26502d33d540b4c00102d337fc0b4c23102d30b3c0b4c26702d306240b4c27502d31f7c0b4c88502d31f6c0b4c81902d334ec0b4c16902db2b840b6c41b02db1a840b6c3c102db24f40b6c83902db28bc0b6c11702db13540b6c16d03530ee40d4c16b0353182c0d4c2b1153d05b672a816d9b0a05b6014816d846205b662f816d8cae05b6260816d9a1605b64d7816d95ba05b66cb816d8cf605b6339816d91fe05b6698816d8c1a05b66c9816d8cda05b633c816d8d0205b63a8816d95ca05b6266816d86ca05b677a816d82da06a60b881a98a1a06a62ca817391722b5a0b8cda102e320b46cf416d9b0a05b6118816d98be05b632b816d898205b6685816d935e05b656e816d9b2e05b6698816d8c1a05b66c9816d8cda05b633c816d8d0205b6572816d899a05b656a816d8e8605b677a816d859e05b6133816d99ea05b63ce816d8a3205b6321816d963205b6418816d9b1e05b6331816d8cee05b6590816d836205b62e1816d9b4205b6588816d890605b633a816d95b205b6247816d8b1a03a20b5cf3702d70ee40b5c7d902d7182c5b34169888605a65718169863205a621b81698e8605a61138169947a05a60c481698c9a05a625d8169914e05a63188169835205a6580816982e205a610e816982d605a60b4816d82da05ce3ce81738d4205ce11c817382e60a2e5358722843b110c10ecae3043b229c10ec195043b2bcc10ec367043b247c10ec623043b0fcc10ec449043b0cf450641a5800206964bc81a5864e06963f381a595aa06961b281a58bb606961f781a584ba06963a181a5844e069651f81a595ca069611881a5831206960ca81a58886069621b81a58882069657181a58632069619b81a59092069656c81a5887a069603481a5860a069618481a587a606962df81a58f2a069640081a5843a06960d2828b8af60a2e094828b89ce0a0e1ed87b6834b2bbc0d2c9db034b1f9c0d2cad5034b089c0d2c3ef034b28fc0d2ca3d034b0d940d2cae5034b0b3c0d2c267034b06240d2c975034b27740d2c1a50507220c141c64305072b84141c4bd0507106c141c3c10507045c141c9b1050715cc141c27d0507) (q (ReplayFast.packedGroup 6 0x13541c2c4bb070b2aec1c243cb9ece0f2e6ff83cb8cae0f2e26083cb935e0f2e56e83cb9b2e0f2e01483cb8cca0f2e1d583cb8ce60f2e79b83cb809a0f2e02583cb80a60f2e03283cb86e60f2e15383cb80ce0f2e3bc83cb8e860f2e67a83cb95a20f2e00883cb92120f2e67e83cb8a320f2e26183cb81aa0f2e07383cb962e0f2e68983cb91fe0f2e69983cb85720f2e1f183cb87020f2e55e83cb9b260f2e58883cb8cc20f2e18983cb87520f2e3f183cb8d020f2e59083cb9c960f2e4c883cb8d220f2e3a483cb85fa0f2e73b83cb87960f5e4fb83d792320f5e23b83d795b20f5e35483d78c3a2dca1e5c41515dd0f0e37b83c38e320f0e3c783c3974e13b21d7c00115d90d9e56b836780ce0d9e0298367809a0d9e025836783b20d9e17083678bb60d9e2e783678f220d9e576836780020efa19ec28d067b05a410d42fb95da0bee2218ae4815302a456a42e780b60b9e47a82e7922e04a2166c501032d0afe0d58aec852b2b2c498425d83f2097640c8ae484b72bb422142578086095e576825793fe095e22182578356095e56882579b0a095e56a825780ae095e3b7817083570974251417195da05c622181719b0a05c656c817188de05c621b8171888205c6000817195c605c614a8171916205c662f817181d205c602b81719b8e05c63b48171898205c61698171812e05c668581719a2605c66998171871a05c65cc81719b3205c66c981718cda05c633c8171805205c633d817188da05c677a817182da05c66ff81719cfe05c64f0817184b605c62a2817191b205c63cc8171853205c60d581718c8e05c67298171857e05c610e8171906205c6423817182e2095e48d82578e9e095e5e482578cc2095e07182579a76095e09782578d66095e214825780360bd202bcd0b00af11b402bcaed00af000402bcef500af2b6402bcae300af0a5402bcc5f00af05b402bcdc700af37fc02bce7f00af1d1402bc7c500af1d0c02bcd3b00af0a6402bcae100af394c02bc9e100af151402bc05704af095c166c7af059b2c7c166c00b059b16bc166c50914b1015e23780578ed2015e260805785a6015e04b80579a16015e68980579a66015e1c680579732015e6cc80579b26015e33680578cf2015e34080578052015e33d80578ce6015e3a880578e8a015e73f805795c6015e464805791ca015e02b82cd85620b3626182cd9c960b360c182cd9cc20b366c782cd85fa0b3633182cd8cee0b3659082cd9c8e0b3672e82cd9cf20b3639a82cd8d160b3658882cd8c2a0b3633a82cd9df20b3624782cd8d4e0b3669182cd8d120b363d882cd906239ca0f1c76703c725740f1c12703c7107c0f142bf9a160afe57682bf80020afe56a82bf8e360afe1de82bf947a0afe0d182bf97d2087214ccaed0533000414ccad105332b5414cc41b05332d7414cc06105330f0414cc29505330a6415fc189057f15e415fc0d5024d0a6656a829995da0a66000829996ba0a6614a82998e560a664308299909a0a661b1829885631dac158c6470f350a66568829980c20a66071829997260a6656b89fe852b08c414ac355052b1cac14ac84d06c50a36399828d80022bb2140c3610503219c140caef0503213c140c84705030efc140c2cf05030624140c77505032e04140c0dd05030a04146c71b051b1d14146c361051b211c146c0dd051b2e04146c775051b0efc146c189051b0b3c146c84f051b219c146caef051b0a04146c471051b2b44146cae5051b2bf4146c16d051b37fc146c731051b2b94146c867051b2bbc146c46d051b213c146cdc7051b2b5c146c2cf051b3bd4146cc5f051b2bb4146c435051b17bc146cd0b051b06a46c2428195ca0a0623682819b8e0a0656b82819dea0a060b682819bfe0a0662f8281947a0a066c2828186ca0a06256828185022b42144c1a305132bb4144c00105132b94144cef5051305b4144cdff051328f4144cd8505132b2c144c97905130374144c3bf05131c5c144ca4105131dd4144c8670513213c144cc5f05130b3c144c06b05132b5c144caef051306f4144cdc705132b44144c46d050308e4140cd0b05030874140c7310351068e57681a395c2068e4f081a39ca6068e00081a395ca068e0b681a39bfe068e0a181a39ece068e51e81a39b0a068e23781a38ed2068e26081a38516068e14a81a395ae068e6d081a3864e068e43181a390ce068e42681a3908e068e42781a391f2068e57781a38b9a068e1dc81a386ca068e0de81a39b8e068e3ae81a39596068e56881a381ba068e1df81a39482068e62f81a3859e068e11c81a381d2068e68581a383460a061698281834a0a064d7828190220a0639882818e760a0668982818cea0a0669d82819a660a065cc828196220a0656e82819b320a066c982818cca0a06330828185020a2633c82898cee0a2667a82898f360a264ae82898d020a2659082898c8e0a264c882898d220a2673c828985120a36464828d80ae0a36721828d9cb20a3673a828d876e0a36161828d872e0a3632f828d871e0a361b7828d87320a3600d828d88520a36093828d8be20a36349828d8a92045a144c28d05131ed4144c28905330a64579428195ca0a0657082818c4a0a063bd828185020ac615282b185120ac651d82b1924a0ac6571844285032b84140c28105632a2c158c6bf05631bb4158ca3b0563) (ReplayFast.packedGroup 6 0x6fe6cf81bf90c206fe3f581bf928206fe20381bf96de034a0d6c05b035b049c0d6c113025102b60008aec80ff016c03fcad500ff01bc03fc15100ff13ac03fc8f500ff0fac03fc1ad00ff2b5c03fc0ad00ff2bbc03fc4e300ff09bc03fc20900ff01fc0dfc1bf04f1053643d814d95b2053602d814d95da0536000814d829a082e0c4820b82a2082e14a820b857e082e287820b83e6082e4fb8aee83e72b940f9c3c103e721ec0f9cad903e72d440f9cd2303e734940f9c29903e709d40f9c8f111a90536691814d9a4a053643d814d95b205363d9814d8ada053656a814d824e0536275814d81c6053656b814d92360536430814d8fd6053650e82a4804f3bd401340ad95ae02b656380ad95da02b600080ad96ca02b603580ad95a202b605684fc804f00e4013c027029b032c0a6c05b0299063e3f3818f93b6063e576818f8002063e016818f8436063e0b48732829b04a40a6c12702272b94089c3c107ed032e0a880cb9596032e56380cb95da032e7b380cb8772032e1728f5480732b5401cc0cb007300e4089c15102272b1c089cae5022711b457740cb9dce032e77280cb88ba2b9201cc4eb00732b5c01cc8f50073016c01cc2e7007313f401cc2b300732b4401cc743007313e4018c18f00631fa4577402798be009e1c280278cae009e260802780b6009e56a802785f6009e73f802795c6009e0898027829a009e01880279a76009e01c802782a2009e27580278252009e47a802795ae009e6cf8027804e032e27e80cb95a2032e1b580cb8712032e0ad80cb947a137a01cc031007334ec01cc113007331dc01ccc79007311bc01ccad90073052401cc14d0073317c01cc3850073195c01cc4c100732b5401cc2fb007339fc01ccae30073019c01cc0530073012c01cc06500732b1c01cc2bf00732bb401ccae500732bbc01cc0110073056c01cc441007310f401cc29f00730c4401cc10300730dd401cc91b007310c401ccad70073367c26f4031822600c6237803195b200c663c803198ee00c60f98031841600c60a68031805200c662f8031870a00c632b8031898200c64d7803195f600c66cb80318cf600c633980319a6200c656a803185f600c673f803195c600c60268031809600c6029803180ca00c61b980318fbe00c639d8031875e00c60808031806200e6081803995ae00e66cf803999e600e624880398cca00e628c80398cf200e61c080398d0200e66c980399c9600e633080398e9200e633b8039964200e601c80cb81960f0e0ad83c389860f0e59c83c39b1e0f0e32e83c38cea0f0e58883c38b860f0e34883c39cd60f0e73483c38e6a0f0e46f83c39caa0f0e2a283c38b320f0e03788d88197019c065c0530197012c065c0650197004415f4039875e00e608180398072032e02d80cb95aa032e17d80cb95c6032e0a880cb824e032e27e80cb81960f0e25d8386822700a4089cc5f02270e14089c65702271304089c9af02272bec089cd97022719ec089c673022734c4089cad502270bec089ce7f02272b8c089c04d0227012c089c05302270194089c3730227019c089c0e902270b4c089cd13022734b4089c3810227364c089c66d022719e4089c6810227392c089c7490227044c1e1cd3b07871f7c1e1c73b07870ebc1e1c101078700c41e1cad70787367c1e1ccf3078719841e1c4c3078719dc1e1c65907872c841e1c379078726441e1ce470787363c1e1c65d078719d41e1cb110787170c1e1cb3507871a441e1c8e90787197c1e1c73507870e3c1e1ce5507870dc41e1c0110787089c1e1c64d078706641e1c71d078728f436a43af85f60ebe57183af86360ebe02d83af82560ebe09483af81c60ebe0c483af835e0652089cc5f02270e14089c65702271304089c9af02272bec089cd97022734c4089c0e902270b4c089cd13022734b4089c3810227364c089c66d022719e4089c681022700a4089c67b022719cc089c04d0227012c089c05302270194089c3730227392c089c74902272b54089c2fb02272b8c089c0670227169c089c3e302270ecc089c01102270e9c089c67502272c84089cb1102272644089ce4702272cd4089c6910227197c089c73502273954089c4bb0227044c1d7c4e9075f054415f41138202044e01881139b3e044e6798112870b31141c2c105188d0d9e62f83679cfe0d9e5718367897e0d9e22a85a685cb2b94172cacb05cb143c172cac705cb2bbc172c19b05cb0624172c4dd05cb24fc172c27505cb210c172c72b05cb0b941b3c5b901ed0b962d182e5928e09e20cdc00115d905460a8819b805a2bb20a8c34302a306240a8c1510337066c172c00115d9066e02d819b95aa066e4ef819b95b2066e3ee819b95de066e396819b95da066e30e819b8a1e066e172819b818a066e071819b8256066e034819b96862b920a8cf5502a32b540a8c1e902a306240a8cc5f02a3016c0a8c2fb02a339fc0a8cae302a30a9c0a8c06702a301340a8c04b02a301940a8cad702a336840a8c8f902a318040a8c12b02a3038c0a8c36302a336140a8c91b02a30d9c0a8cd0b02a30ebc0a8c3bf02a30a540a8c69502a31cb40a8c7db02a31f940a8cd3b02a3066c0a8c83102a32bb40a8c3c302a30ef40a8c3cb02a3055c0a8c5db02a321240a8c151070b0b841c2c911070b01041c2c1e5070b0a8c1c2cb17070b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29340b4c71f02d32b940b4c56102d311040b4c05b02d312ec0b4c7b702d30154166410195da1afa065caed14f901661c48059890601665768059877a016656c80598002016603580598c3a01663ee8aee802b032c00ac059002b040400acad7002b00540b4c00f02d32b8409ecacb027b1f9c09ec28d027b218409ec0dd027b276409ecaed027b000409ec33d027b086c09ec295027b038c09ec5ab027b06240fb4059819601665658059801e0166570805993b2016602c813d8fce04f6146813d864e04f60b4813d827a06b656a81ad81c606b60d681db8dce076e54381db877a076e40581db9022076e1ed81db95da076e0df81db91b2076e00081db95ae076e0f781db852a076e16b81db83ba076e0cb81db8fce076e57281db895a076e21481db8526076e56c81db8512076e39481db87a6076e4fc847a837f086c57641ad882e06b65208ae482d301640b4c00f02d32b840b4c05502d32b440b4c9dd15a904f6565813d8fce04f609e8169877e05a60008aec827b003c09ec0cb027b2b8409ec9d9027b04f40afcacb02bf1f9c0afc28d02bf2bb40afc169043505462c98bbe829b222c0a6cdff029b03740a6cc5f029b195c0a6c4c1029b26bc0a6c15b029b0b4c0a6cd13029b34cc0a6c38d029b365c0a6c665029b14640a6c381029b364c0a6c661029b0ea40a6c681029b1f8c0a6cb21029b26440a6cb19029b363c0a6c65d029b14840a6cb11029b1a440a6ce79029b130c0a6cef5029b3d540a6caef029b1ab40a6cb69029b219c0a6c75d029b14140a6cad9029b37240a6cb3d029b21ec0a6c5a7029b0c4c0a6c159029b0ba43ac413d827a2b5a0a4ce7f02932b8c0a4c88b029337fc0a4cef502930b3c0a4c26702932bbc0a4c6ad0293219c0a4c87302931d740a4cb3d029320c4270413d95ca04f60c4813d80b204f6007813d95c204f656a813d93ba04f6568813d959604f606e813d8a8204f6576843680b32b2c02cc0dd00b3016409ec13d0293038c0a4cb9315c904f60a4813d827a0536572814d83120536065814d80b20536007814d95c20536565814d95da053606e814d82620536094814d88420536202814d939205360ca814d8886053621b814d95c60536280814d95a2053638e814d8fe20e8a0a4c13d029306240a4c0cb02932b2c0a4c0dd029301640a4c00f02932b840a4c9d902932b5c0a4c1db029304a40a4c42102932a1c0a4c3db02930b640a4c32702931f9c146413d95da04f6000829482270f6c16d40cb81962b2a052caed014b2b64052caef0149032e0168aec813315a404cc56b01330ef404cc50f0133000404ccad9013316fc04cc1950133125c04cc0a101332b4404cc5a5013320a404cc59d013306d404c40a597ce029658a80a5842616da03fc7df1229016e08189168077143c01dc83b00772f0449e402795ca009e518812e801f2b54007c07f001f009c007c0dd001f0d54007c231001f2b94007cac7001f2b2c007c2bf001f2bb4007c001001f143c007c00f0077135401dc05b00772a8401dc441007710dc01dc161007700ec052c93b014b09d4052c843014b1cac052c13d079900ee26a803b81ba00ee576803b8a1e00ee568803b958e00ee577803b959600ee1e0803b8a3e00ee2ec803b8a8600ee226803b849e00ee01d80a5965202961bf80a58242029608980a5885e140202dc00f00b701fc02dc02700b7037402dcaed00b72b1c02dcacb00b7135402dc50f00b72b4402dcaef00b72b9402dc3c100b72b5402dc07f00b7009c02dc35500b708c402dc05b014b2a84052c441014b0584052c0a5019724ec065c8430197032c0a4c47f029317c40a4cb450a99032e56880cb822e032e4a680cb8242032e0da8b52814b1354052c50f014b2b44052caef014b2b94052c3c1014b012c052c065014b1764052c543014b1814052c603014b093c052c117014b0484052400f85f6003e571800f95aa003e03f800f804e003e06e800f95da003e287800f95ca003e1e0800f9596003e563800f95de003e155800f95a2003e118800f86aa003e1b1800f80b6003e59f800f8a3e003e2ec800f8196003e43f800f82be003e090800f807e003e01a800f801e0d6a065c0dd01972bb4065c001019708c4065cae501972b2c065c50f019724f4065c27501971cac065c84301972b1c065caef01970f04065cb3f0197147c065c35501970594065c0ad019728b4065cbe901972c5c065c44101972b64065c70505a102b657680ad95de02b62ed80ad909202b656c80ad8b7e02b618280ad878a02b622080ad8292153203fc41b15c900e61de861c804f317c013c385004f195c013c4c1004f016c013cad5004f0bec013ce7f004f2b8c013c04d004f012c013c053004f0194013c373004f019c013c039004f0534013c07f004f342c013c9af004f2bec013cd31004f187c013cd85004f365c013c0ad004f37fc013c02701973724065cdc7019711bc065c0e901970b4c065cd1301972e64065cd93019719b4065c3ab019719cc065c1ad01970624065c1510197032c0dfc9f7037f2bb40dfc2bf037f2bbc0dfcae5037f3bd40dfcbe9037f2b440dfc011037f2d0c0dfc3bd037f0bd40dfc183037f363c0dfc663037f0ea40dfc681037f392c0dfc749037f06fc104c60104130c94104c12b041303dc104c5930a0106fe6c281bf95ae) (q (ReplayFast.packedGroup 6 0xd420b5c16b15d9047e32688ee82232b64088c183022323dc088410395de040e57681038c3a03da065c3bd0197283c065c61d0d59030e25880c396b2217a05dc06b15d9009606e8025801e009657080258196009605d8025817e00960818025804a030e43780c395aa030e57680c38002030e35f80c38e5a030e57180c38312030e0e280b989d212ea012cad5004b067c012c00f004b2b84012caef004b2bb4012c21b004b2b94012c015004b032c012c0b9004b02fc012c11f004b122c012c3dd004b1084012c25f004b2e0c012cd85004b143c012c0dd004b040c012c2b5004b29ac012c20b004b0094061c12f0187038c061c6f701871c64061c8ab01871d1c061c82701870a34061c2750187030c04d419f833e06b600781ad95c206b657781ad819606b615a81ad835a24d208fcae5023f153408fc50f023f000408fc425023f065408fc189023f0d0c08fc72d023f277c08fc5e9023f156c08fc5b1023f1eac08fcad9023f02a408fc11f0bd5097e57284428437067c10dc00f04372b8410dc9d30437032c10dc2b50359082e210820b88a62b92104c65704131304104ccfd0413344c104cd3304130e34104c51904130e04104cd990413364c104c66d04132c64104cd8f0413198c104c3a904131a04104ce4b04133984104c2fd041307dc104c65d04132c84104c5210c6507de32b81f7898207de67e81f78a3207de68981f79a6607de3f181f787022a9a0cfc02d15d905a671e816986fa38ea065c0cb02d300b457641019322040673b810188ea040679b810186e204061c78101857a040634881019c9204067398101876e040648681018cb6040615d8ade81970054065c00f01972b54065cd8501970404065c0cb02d305a40cfca53033f29340cfca55033f07dc0cfcaef033f08240cfc861033f22ac0cfca15033f2e540cfc7eb033f28fc0cfca3d033f18740cfc2f1033f1cbc0cfca59033f067c152420995c208265728209949a0826577820994aa0826576820980020826287820995b2082630e8209877a08265168209904e082614682099692082613a820984a2082604d8209842608260fa820987ba08264f080c282d32bb40b4c00f02d32b840b4cae502d3143c0b4c00102d304040b4cad502d305a4104c20b04131074104c86f041309d4104c2090437158410dc4410437026c10dc29f04372d5c10dc00304370fc410dc9e1150d082657682098002082610582098e3e082656a8209801e08265708209926a082651f8209877a0826572820982d20826104821b93c22a1a105cad50417003c105cae1041724d4105ca3f04170ef4105cae5041705a4105caed04170004105caef04171874105cad90417277c105c2090417278454342098c3a082656c8209895a08265768209801e08265708209884208264b1820985e2082612f8209888208263278ad082d3003c0b4cae102d3089c0b4cad102d301540b4c0e302d32bb40b4c00102d308240b4caef02d31c7c0b4c18902d306f40b4420995da0826007820995c2082649a8209877a0826113820995a2082602a820981c6082600082098c3a0826256820995b208264ef8209831205a6220816980b605a620b816883ef36140fbc0dd03ef317c0fbc38503ef195c0fbc4c103ef148c0fbc06703ef014c0fbc06503ef012c0fbcad503ef089c0fbc01103ef056c0fbc2d303ef163c0fbcd3303ef0e340fbcd9703ef2b440fbc05503ef0c440fbc22b03ef00c40fbc0e303ef39fc0fbcae303ef2bb40fbc00103ef37fc0fbcf6703ef3d540fbc01503ef003c0fbce5303ef2b840fbc04d03ef0f6c0fbca4d03ef29540fbc3b903ef14140fbc34f03ef0bd40fbc00503ef1f040fbcae503ef3bd40fbc02703ef342c0fbc1f7041334ec104c1db0413367c104c601172507de3ef81f7898e07de39d89e6804f3bd4013cae5004f0374013cc5f004f3d9c013cf55004f1734013c75d004f2bbc013cd85004f195c013c4c1004f148c013c15b004f0b4c013c58f004f34cc013c38d004f365c013caed004f0004013cdff004f00a4013cad5004f09bc013c02703ef0a340fbcb4903ef1cb40fbcd3b03ef06240fbc23903ef367c0fbc60d03ef19940fbcd9303ef0eac0fbc5af03ef1e440fbc66103ef19cc0fbc3a503ef0ea40fbc7e303ef2c640fbc68103ef2c840fbcd8f03ef1d440fbc90d03ef19740fbcb1103ef19d40fbcdc903ef371c0fbc40703ef0ef430e41db8052076e31081db8702076e6c981db8cda076e1d581db9632076e6c781db8cc61362013cae5004f2bb4013caef004f143c013c327004f2184013c7ab004f0c7c013cad9004f1874013c441004f03dc013c47b004f1224013c069004d05a64f08a8682030054080cf5502033d9c080c16902032bbc080c3b902032bb4080c001020337fc080c00f02032b84080c10103b72b8c0edc74703b736140edcad503b703740edc38503b7317c0edc06703b7014c0edc04b03b701940edc9e103b701640edc4bb03b70ccc0edc01103b706ec0edcd0b03b706b40edc9d303b7160c0edc40703b718d40edc8d103b73bd40edc96b03b705040edcad903b737240edc03103b734ec0edc87b0b4d06b657681ad8a1e06b61de81ad947e06b645281ad8aee06b630e81ad8f5612e20b4caed02d300040b4c00f02d32b840b4c10102d32b8c0b4cad502d3) (ReplayFast.packedGroup 6 0xd669280359a4600d643d803596a200d656c803582e200d62038035811e00d613a80358e8e00d62ad803591aa00d6091803482572b54095c3550257317c095c22b02570c44095cd8502570dc4095c68502570e9c095cb2102572734095cb11025719d4095c39f02573724095c59b023f250469d40a180ce028602980a180ca028602580a195aa028657680a184b2028600880a18722028626080a1935e028622180a19cfe028657180a1888202860ca80a188da02861c280a1800202866ff80a19dea02866c280a18052028600a80a1801e028672980a195ae02866d080a18142047e5e2811f90f6047e30e811f8b7e047e192811f8072047e67e811f9a62047e57d811f9a26047e6cb811f9556047e696811f8cca047e6c9811f8756047e330811f8ce6047e1d4811f8d02047e3a8811f8082047e62f811f82b6047e261811f9672047e6c7811f8cba047e1d3811f9642047e08f812b862204ae115812b8b1a04ae4e6812b86e22ef208fcd85023f26bc08fcafb023f365c08fcd31023f110c08fce7f023f2b8c08fc46d023f2b5408fce53023f068408fc363023f1fdc08fc91b023f28b408fcd3b023f214c08fc1db023f23a4483404195c201064f0804195aa01061aa804190360106351804186c6010628980418bb6010621e830480572b54015caed00570964015cad100570154015c43700571104015c05b00571734015c0150057143c015c41f00570f84015c02b0083342c020c11f00832b5c020c04102570d54095c16102570484095c03f02571d1c095c1b502572e6c12641218be2048609081168083003c020ce5300832bb4020c001008337fc020c0670083014c020c0650083012c020cad500830964020c01100830e44020c4c1008326bc020c015008310dc020c4410083016c020cad100830154020c41f008304ac020c46f008300f4020c2d30083344c020cd3300830e34020cb9900833664020cd85008300a4020cd93008319b4020c3ab008319cc020cda100831984020c3a900831a04020c75100832b5c020cbc5008311b4020c38500833d9c020cef500830134020cc5f00831ae4020c0e300831404020c7f7008305a4020c403008334ec020c04102a708240a9ca5f02a71d740a9c5db02a7050c38c411f802a047e00f811f95da047e21b811f8882047e02d811f95aa047e12c811f95a2047e02a811f883e047e08f812b95aa04ae03a812b81c604ae1aa812a823f2b5408fca77023f2e5c08fcbcb1725028600780a19ca6028657680a1800202866ff80a19b8e028600f80a19b0a028601480a195b2028623780a18ed2028626080a1935e028603380a180a6028603280a18096028615f80a18022028601e80a185a6028668980a19a6602861c680a1973202866cc80a18cf6028633980a19b26028633680a18cf2028634080a18ea2028673f80a195c6028623680a19dea028656a80a1802a028657080a195ae02866d080a1978a028633080a18986028633b80a18306028659080a19b1e02864c880a19c9a028632e80a185fa028633a80a19622028620080a18b8602865e380a18636028673580a191d2028669d80a191e6028646480a18ffa181a03ac50f00eb2b6403ac44100eb000403acad500eb2f9c03ac5bf00eb0ef403ac56900eb28b403ac19500eb110c03ac0a100eb176c03acae300eb169403a411395c6044e48a81138e76044e18d890080570034015c02b0227100c14f407f9a1601fe4d7807f9a6601fe6c2807f95aa01fe26f807f84fe01fe69d807f91d201fa075c195019d00965c3824e803f2b5400fcaed003f009400fc04d003f019400fc04b003f019c00fc0dd003f2b5c00fc601003f007c075c0eb02271d0c089cad102270154089c113023f0b6408fc1e9023f04a408fc52b023f2b9408fc4290379044e0128113809a044e03281138096044e033811381ba044e56b81138c02044e07581138e86044e568811380aa044e39d8113801e044e016811395c2044e4f081138232044e1ed8113926a044e54381139022044e21081138252044e0c481138686054a075c00f01d72b84075c01f01d70134075c06501d7012c075c06701d70094075cad701d71804075c0eb02270154089cad102272bb4089c001022701ac089c36502271cb4089c5db171103ae4f080eb95da03ae06e80eb800203ae01680eb81d6044e3968113864e044e16c811385c2044e1ed81138bb6044e543811382ae044e210892a81d70374075c18901d704a4075c13101d72b94075c7b701d7044c259401f804a007e56b801f809a007e032801f8096007e033801f8c02007e007801f95c2007e029801f803e03ae0ec80eb83ca03ae0f680eb83de03ae4f080eb823e03ae075819f95a2067e08c819f95ca067e56b819f82d6067e06e819f9726067e0cf81ad976a06b62a081ad95da10da0cfc275033f1cec0cfc885033f038c0a9416b81ba05ae520816b8a8205ae576843681d72784075c11f01d71e7c075cad101d72b5c075c0dd01d705ac075cae301d72b94075cb9301d7038c075c4b301d71bdc075c5db01d728fc075caed01d7067c075c0eb035b1504256419f805a067e06e819f95ca067e5c9819f81c6067e3ef819f84ea067e4f0819f87b6067e165819f8f6e067e543819f8252067e4b1819f8312067e1fa819f8866067e049819f9222))) (q (ReplayFast.packedGroup 6 0x12c026cd9f009b1b0c026c109009b299c026ca3d009b1704026c3ed009b2c7c026ca59009b01fc026c1dd009b1dfc50a404b8056012e241804b95a2012e02d804b880a012e04e804b801a012e033804b80ca012e025804d80aa0136118804d8312013602680a18c0204c204ec5010959016e006805b8056016e032805b8096016e241805b95a2016e02a805b8462016e0c4805b809a016e06f805b801e016e570805b802a016e00f805b95da016e006805b8056016e020805b80a6016e563805b9ece016e02d809d9eaa02761dc809d870a02762d7809d890602766e3809d84b6027673f809d95c60276236809d9ca60276000809d9bfe0276118809d98be027632b809d89820276291809d99fa0276237809d81d202762c7809d9a6602761c6809d973202766cc809d9b0a0276014809d9b260276336809d87560276339809d8cf20276340809d8ea20276568809d80aa0276261809d95aa02763f5809d9112027677a809d9b3e0276361809d82120276533809d947a02762e0809d8bc6027658f809d820a027603f809d832e02763bf84b280b7007c02dc00d00b700ac02dc06700b7019402dc04b00b7120c02dc04100b72b4402dc05500b72b5402dc7eb00b7222402dc23100b7013402dca7700b72e5c02dc10900b71ae450e4053803e014e5778ac68083007c020c04100a72bbc563404195da0106006804184620106015804189060106568804180aa01060c480418c3a01065a18041888201061de804180b601065cb813080570e14015c00d005708c4015cc5f0057195c015c4c1005716bc015ccfd0057148c015c01f00570624015caed00573d9c015c001005737fc015cd85005700a4015c00f0057394c015c0670057014c015c04b00570194015cad900573724015c87b005734c4015cafb0057365c015c67b005719cc015c02b00833d54020cac700830afc020cbe90083116c020c5cd00832b44020c01100831104020c3bd0083016c020c75d00830154020c15b0083163c020caab008334b4020cd93008319b4020c67900831a04020c751008304c4020c00d008308c4020cc5f00830e14020c0670083014c020c0650083012c020c01f00830afc020c0110083056c020cac700832bbc020c46d00832b44020caed00830004020cdff00833bd4020cd8500830054020c00f0083394c020c0e300831404020c68d008305a4020cd3b0083392c020cb1900830ecc020ce610083363c020c67700830bf4020cb21008327c4020cb11008319d4020c043075900ae576802b801a00ae118802b831200ae56a802b801e00ae570802b883e00ae35f802b888200ae4dd802b95c600ae02d80b8801b007c006c00d00572bbc563400d803e0036563800d95aa0036007800d95c20036015800d87760036571800d8976003602a800d801a010656b8041813a0106006804195ae0106015804187760106571804195da010600780418142010656c80418c3a01062df8041864a01060ca8041888201061de804081432b54050c355014300ac050c3bb01432b8c050c00f01432b84050c9e10a2502765a1809d89161502006cad5001b003c006cae1001b00ac006c3bb001b2b8c006c4bb001b0154006caed001b10dc006c441001b121c006c48b001b016c006c00d006b038c01ac355025d003656a800d95da003612c800d80560036245800d88fa0036243800d8882003621b800d832a003600680358a1e00d64558035819e00d656c8035908600d62df866680571734015c46d00570e14015c01f00572bb4015cf6700570004015cdff00570054015c50f00573bd4015cd85005700a4015cad50057003c015ce5300572b84015c2a70057019c015c0530057012c015c06500570654015c443005710dc015c44100570964015cae3005739fc015c05b00572b44015c01100571514015c05500570e44015c4c1005700ac01acf55006b01bc01ac3b9006b1d7401acd0b006b26bc01ac0a1006b16bc01accfd006b344c01acd33006b0e3401acd97006b00d404ec7f7013b34ec04ec60d013b364c04ec66d013b0eac04ec673013b003404ec8ab013b033c04ec719013b2b6404ecdc9013b09d404ec843013b16fc04ec679013b1cac04ec041013b1a0404ec86d013b21ac04ec699013b317c04ec751013900360b0800d95a2003602a800d95aa003651f800d8072003656c800d893a003650a800d856a00363a3800d853e0036280800d801a00fa01acd85006b0e4401ac4c1006b342c01ac9af006b33f401acd13006b34cc01ac38d006b365c01ac46d006b37fc01ac029006b2b5401ace53006b0d5401ac311006b08ac01acc5f006b146401ac15b006b0e0401ac4c3006b364c01ac66d006b0eac01ac673006b00d4091c03902472b64091cdc7024711bc091c18302472184091c67902470e64091cd8f02471cac091c6810247198c091c7df02471d44091c677024734ec091cb2102470dbc091cb13139900d66c28035872200d626080359a1600d64d7803599fa00d668980359a6600d61c680359b2e00d6014803595aa00d61aa803598be00d628c8035870200d66c980358cda00d61d580358ce600d61158035862200d6071803595c200d64f0803595a200d623680359ca600d65e180358a0a00d61cc803586f200d66c780358cc600d61d480358d0200d63a880358256) (q (ReplayFast.packedGroup 6 0x34ec00acadb002b2bb400ac02d002b2b5400ac067002b02e400ac01500ef0f6c03bc57f00ef15f403bc58100ef2b5c03bc07700f315ac03cc56900f3168403cc29f00f301e404acadb012b09d404ac843012b1cac04ac947012b1eac04acbcf15b101e60c48079846201e6444807981f201e656c80798b7e01e61e78079812a01e62ed8079860201e603c80e0812b025451640f995ae03e65ca80f98fd602565ea809581f2178a03bc58100ef2b5c03bc57d00ef2b6c03bcaed00ef00b403bc06700ef09d403bc09500ef2b9403bc41f00ef099403bca8100ef29dc03bcbe900ef01dc082cad1020b2574082cad9014b1d9c084409595b6025613a8095908602562d280958e5602564a38095814a2b9200acadb002b2bb400ac02d002b361400ac029002b2b5400acf67002b019c00acdff002b09d400ac015012b062404ac267012b0b3c04ac231012b222404acae5012b3bd404acc5f012b107c04ac46d012b16e404ac56b012b15a404acacb012b075404aca81012b29c404acac7012b099404ac8b1012b3cdc04acd0b012b173404acad1012b195c04ac50f012b09dc04ac269012b11d404ac6bf012b13a404ac335012b130404acb37012b2b8c04ace7f012b041c04ac745012b26bc04acd9f012b012c04ac8ff012b2b7404ac1f7012b146404acd31012b365c04acb21012b2c6404ac60d012b199404acd8f012b364c04ac3ab012b198c04ac65d012b19cc04ac3a9012b148404ac681012b2c4404ac991012b393404ac691012b392404ac749012b39e404ac68b012b041404ac1b1012b261c04ac65b012b0b1404ac687012b0ae404ac011012b02544d4410595ae041673581058f820416198810585aa1c8a00acadb002b2bb400ac02d002b2b9400acacb002b2b6c00ac275002b2b5400ac72b002b169400ac843002b2bb400ac02d002b019c00ac015020b143c082c41f020b16e4082c56b020b15a4082ca81020b0afc082cad1020b096c082cae3020b0264082c861020b2b5c082c2d1020b041c082c693020b1214082c133020b11cc082c81f12b902e605c8ae481bf2b6c06fc27501bf210c06fc0df0e5501de5768077831201de118807780ee110205cc5a901732b6c05ccaed017300b405cc0b9158d037e57680df8f56037e43080df8272029205ccd3b0173041405cc0df0173119c05cc461017311ac05cc0b902470814091cd0b02472b6c091cad502471394091caed0247019c091c00d024737fc091c2750247143c091c277024709a4091c55702471324091c55302471374091c6bf02471874091caf102470294091cae102472b8c091c0a10247087c091c44102470f24091c4bb0247348c091c97f0247006c091c5010247020c091c12302571cac095c649025716ec095cb870495048e45881239b8e048e77a812395aa048e20f812388da048e01681239b0a048e7b381238462048e444812398be048e46381238b4e048e56b81238772048e3f581238286048e50e8108820b037c082caed020b17fc082c50f0bd5037e05c80df883e037e2a9811681732bb405ccadb017309d405cc18901731a7405cc5a501731cac05cc47f0173150c42a40a198f2028663b80a188de02860a58ad8813b2b5404eca130e35019e0338aec80ff2b9403fcaef00ff153403fc3c500ff0a0c333406795ca10da032ccf500cb33cc032c1e70a29016e418827e80ab169402ac1890845014e0ee872a809b0ef4157404b8b5e05ca015c9e100572b84015c9d500571e0c015c77d00571e1c015c78b00572b94015caed0057143c015c02b00972064025c04b009b110c026c437009b1104026cae3009b2bd4026ca01009b2b5c026c9b3009b041c026c71b009b173c026c365009b29cc026c0e3009b2b44026ca410ec5012e1ec804b847a012e120804b84c6012e3e7804b8812012e312804b8c4e012e14e804b8536012e56c804b832a012e20d804b95aa012e1e0804b89ca012e025804d835e013637b804d8312013651f804d94e60136534804d8072013608b804d888201365a58aee8097038c025c22700972b44025c353009701841ae404182b601060748041920a0042015c77d0057143c015c81900572694015ca730a6500360068ae4802b2864577400f90c6003e3ed872a801b003c006caed001b0054006c00d005708c4015cad700570624015cad500572b84015cb430057110c015cae3005712ec015c0550a81007e729801f8cae007e260801f95f2007e67e801f88de007e074801f8986007e68a801f9a66007e1c6801f9732007e6cc801f8052007e332801f8756007e339801f9b26007e330801f8752007e340801f8ea2007e0c1801f9b1e007e32e801f874e007e590801f9322007e17e801f874a007e33a801f916a007e588801f86e2007e7248654802b0e1400ac00d002b08c400acc5f002b195c00ac4c1002b007c00ac889002b2bb400acf67002b000400acdff002b3bd400acd85002b00a400acad5002b0054015c00f0057394c015cae1005716bc015c523005733f4015c02b008311bc020c7eb008303a4020c58f0083130c020cd3300832e64020c38d00833664020cd93008319b4020c3ab008319cc020c0410097371c025c67900971a04025c7510097014c025c46d00972b1c025c25b00972b8c025ce7f0097016c025c41f00973d54025c3b90097) (ReplayFast.packedGroup 6 0x371c059cad9016711bc059c76901671304059c9af0167043c059c0e901670b4c059cd13016734cc059c38d01672e64059cd9901671994059c67901671a04059c02901671d04059c6730167364c059c661016719dc059cb2101673934059c74901672b44059c10701672b94059c46d01673bd4059c3e30167169c059c67501671a7c059c4790167006c059cb110167005c059c29f016710a4059c5c3016710c4059ce69016723a4059c0b3020b241c082cb8d020b0f042bc405b809a016e7aa805b9ece016e1dc805b812a016e56b805b80ce016e087805b95b2016e237805b81d2016e00c805b9a76016e07c805b95c6016e6ff805b9b8e016e6d0805b8ed2016e260805b95b6016e137805b9a16016e4d7805b85a6016e689805b9a66016e1c6805b9732016e6cc805b8cca016e33c805b8d02016e6c2805b8052016e3a0805b8ce6016e6c9805b8cc2016e33b805b9642016e726805b8e92016e568805b81c2016e2dd805b8a1e016e56a805b95ca016e236805b9dea016e1aa805b80b604161e08105962e0416155810580ca04160f981058546041600e836681f32884572405b812a016e56b805b80ce016e087805b95b2016e237805b81d2016e00c805b9a76016e6ff805b9b8e016e6d0805b8ed2016e260805b84de016e685805b935e016e169805b9a26016e699805b871a016e5cc805b9b32016e332805b8cf2016e340805b9b0a016e014805b8e82016e339805b9b26016e330805b8cee016e590805b9c9a016e3a4805b84ea016e026805b9eaa016e7b3805b8772016e2e6805b8eba016e570805b95aa016e188805b8456016e56c805b88de016e3b4805b8982016e6e3805b95b6016e572805b88da016e77a805b9b0a016e6ff805b9442016e73f805b939a016e588805b8cea016e1f1805b9a4a016e12b8280803337fc00ccdc70033025400ccda100332b6400cc46f00331da400cc4c100332b6c00cc26f0033342c00cc9af00330b4c00ccd13003334cc00cc38d00332e6400ccd990033199400cc67900331a0400ccd85003300a400cc741003319cc00ccd930033198400cc67700332c8400cce4d00331d2400ccad10033019c00ccad7003309d400cc04d00333d5400ccf6700330ee400cc1070033038400cc5bb00332b5400cc16d00332b9400cc46d00333bd400cc241003308f400cc7ad003313ec00cc73b003326dc00cca210033285c00ccae3003339fc00cc6bd003303e400cc0e300330c4400cc03f0033006402dcae100b7394c02dc8d900b71d3c02dc54500b7278402dc32300b7239402dc5f900b7130c02dc16700b5006620d80198782006658b8019832e006615580198546006624d80198032114207ccad501f31cec07cc6bd01f3065407cc7ad01f311bc07cc76901f3130407ccd0b01f326bc07cc2d301f3344c07ccd3301f30e3407ccb9901f3366407cc66501f319e407cc68101f3361407cc02901f31d0407cc67301f3364c07cc66101f319dc07ccb2101f3393407cc74901f311b407cc49501f3246c07cc33901f3175c07cc7f701f30cdc07cc3e701f30a9407cc8e501f328fc07cc7f501f3062407cc2cf01f3074c07cc79f01f31dac07cc76101f3130c07cc2a101f320c407cc2b501f309fc07cc50101f31d8c72940e18a1e17aa06fcb17009502e656a80b98176096204ac275012b2b6c04ac04d012b2b9404acf55012b019c04ac41d012b2bbc04acf67012b01e404acacb012b2fa404ac3b9012b2b6404ac50f012b09bc04ac46f012b218404ac72b012b08c404acc5f012b01dc04ac0e9012b17ac04acadb012b2b5404acae5012b107404acaef012b096c04acd85012b057404ac057171501e6216827880ab2b6c02acad500ab2f9c02ac0790bd5013656d804d95da01360268055805a01565778ac6809b2b6c026c015009b090c026c04d00ab17ac02acaed00ab2b5402ac27500ab2cc402ac055012b2b5c03cc15d00f31f143c94055802a0156576805595b601561218055809a015656a8055805a0156598805595b20156572805595420156220805580ce01562c08055820e01563228055821a0156085805594ee015656380559086015606f80558e760156276871a809b0054026c22f009b2bb4026c067009b09d4026c3bd009b15ac026c199009b2b44026c055009b2b5c026c079009b2bbc026c581009b013404acad9012b16fc04ac325012b295c572407995b601e62d28079831201e6118807995ca01e60838079883e13a2026c055009b2b5c026c015009b2bb4026c067009b09d4026cadb009b2b54026c3bd009b0664026cad1009b15ac026c73b009b013403ccacf00f3041c03cc35900f31a742794055877a0156576805595b6015602a807995de01e603c809587a602562df866a80f32b6c03cc01500f309bc03ccad500f30ef403cc19900f32b4403cc22f00f309d403cc73b00f3013403ccb9100f3250403ccacf00f3038c03cca1300f31a7403cc84300f32b9403cc41f00f30cd403cc5d500f300ac3d0405595b6015600a805595aa01561de805583320156568805595da015613a80558b4a0156118805584de015635f805595c6015639d805597220156071805585be015602a807995c201e646c8079822601e6015836880ef2bb403bc8b10881005656d8015802a01de577807795da01de0168ac6802b)))) (q (q (ReplayFast.packedGroup 6 0x4c65888131862604c679b81318d2204c672481319cea04c6492813185de04c673c8131876e04c651d8131829204c615887f082572b6c095cad5025709d4095c01902572bbc095c5a502570134095c05b02572b44095c12302571dbc095c7450257019c095c09502572b5c095c189025708c4095cae5025708e4095c0f502572b84095c9e10257018c095c63b02571f64095c269025709dc095c0d102572b64095c50f02571104095c1950257250c095ca2102572b8c095cc5f025723e4095c65702571304095c87b02572b1c095c28d025721cc095cdc902570b3c095c26702573d54095cf6702571ab4095c75d02573684095cef502573614095cdff02570a7c095c4290257042c095c04102570414095c6a902573cdc095c55902572494095c2ef0257045c095ca3b02571194095c7f1025729242b9410b82162b92091cadb024709d4091c01902472bbc091c09502472b5c091cae502472b1c091c05b024705ac568410b876a042e22f8116820b342c082c9af020b2bec082cd97020b1994082c679020b1a04082c029020b1d04082c673020b394c082c751020b2b84082cd31020b39fc082cae3020b0b4c082cd13020b2aac082cd2d020b364c082c661020b19dc082cb21020b2d8c082cb11020b19d4082c65d020b0f8c082cd8f020b34ec082cb39020b13ec082c73b020b130c082c901020b2f6c67940f995ca03e611c80f995de03e656a80f9806a03e609380f9822e03e648d80f9953203e628080f988ca03e625e80f98ae603e651d80f994921fc207acdff01eb09d407acadb01eb013407acad501eb006407acaef01eb034407acdc901eb025407acda101eb361407acad901eb21ec07ac5a501eb08c407acc5f01eb2b5c07ac8f901eb195c07ac4c101eb019c07ac18901eb2b9407ac05b01eb2b4407ac23901eb342c07ac9af01eb2bec07acd9701eb199407ac67901eb1a0407acd3101eb288407ace7f01eb2b8c07ac02901eb1d0407ac67301eb2b1c07ac28d01eb21cc07ac2cf01eb099c07acf5501eb3d9c07ac6ad01eb1d7407acef501eb003407ac41b01eb018407ac12701eb038c07ac0e701eb140407ac0d501eb246c07ac37701eb227407ace4b01eb1d2407ac27701eb09a407ac96f01eb0f0407acb1701eb045c07ac06501eb246407ac45f01eb118c07ac51901eb010407ac01101eb2bc407ac38101eb130c07ac0a101eb364c07acb3901eb0dc407ac66101eb363c07ac68501eb0e3c07ac67701eb19d407ac65f01eb2c8407acb1101eb0c4c07ac39701eb264407ace4701eb1a4407ace7501eb2cd407ace7901eb0edc07ac6a901eb1d6407ac68701eb3cdc07ac39301eb23a407ac83101eb276c07ace5501eb2a6407ac2b10549006630e8019809a00667aa80199ece006613a801995b6006656a801995b2006606880198b9a00663ae801988de00663b48019898200666ff80199b0a00660148019812a00666d080199b8e00663a080198ce600660b6801995ca0066236801995ae006677a801980ce006613b801984de006613480199a1600664d7801980b600665688019803203d656580f5852a03d62ac80f58a9603d606e80f5868603d619f80f5970203d616780f58d2603d662f80f591f203d607480f585a603d668980f59a6603d65cc80f5871a03d66cc80f59b2603d633280f58cc203d633c80f58cee03d634080f5964203d64c880f59c9a03d63a480f581c203d64bf80f5820e03d600180f5803603d63b180f585ea03d657080f59ca603d60c180f59b1e03d632e80f58cea03d658880f58d2203d672480f59cf203d60ca80f5888603d657180f59cfe03d65b180f58d1603d607c80f58cbe03d61c780f581ea04161b88105810204166798105848e041612281059a76041628d810589f6041639d81058e9e04162f3810594362f6a07acadb01eb0d0c07ac0dd01eb09d407acae501eb019c07acd2501eb348c07ac1a301eb088407acafd01e903e673f80f995ca03e623680f99dea03e618980f985fe03e64e780f99cea03e626780f99cd603e673480f9858603e651f80f991da0e5a070cae50881034656380d190ce0a3200ccadb0033016c00ccae500330064220405b8176016e15f862a8033019c00cc09500332b5c00cc27500332b6c00cc1070033038400cc5bb00332b6400ccad500332b9400ccad10033006402dcc5f00b7037402dc23100b70d5402dc25b00b71cac02dcae300b70d8c02dc84900b7081c02dc81b00b729cc02dca3f00b7144c02dc43300b7106c02dc3c100b72c5c02dc2b500b70aac02dc12100b70a7c02dc0d1054500665688019809a006604a80199b42006656d801984de006668580199eaa00667b380198772006656b801980ce006608780198b9a00663ae801995b2006623780198ed200662608019935e006613480198a1e00666ff80199b0a006601480199b8e00663a080198ce6006656a801995ca006623680199dea0066006801981d2006616980199a2600666998019973200661c680199b3200666c980198cca006633080198cf2006633b80198d02006659080199322006672680198e92006617e80198032016e69d805b81f2016e571805b9cfe016e02d810589fe041648d81058166041669281059a46041647f8105963e04160d28105845204163ea81058cea04165888bc68167) (q (ReplayFast.packedGroup 6 0x214023c303008f0274023c29f008f011c064c7470191033656d80cd84ea033600c80cd877a033642180cd8e56033643080cd95da03365a080cd8f5603360ca80cd819a02fa053cadb014f09d4053c019014f0ef4053c0a701eb210c07ac72b01eb218407acaed01eb2d0407ac7ab01eb065407ac0bf019b2b64066cad5019b0864066ca13019b0c0c066c71b019b052c066c7a9038102fe56d80bf84d202fe13b80bf84ea02fe57280bf883a02fe57780bf818202fe00680bf938202fe30880bf8cce02fe2978b8c814f0064053cae5014f096c053cae3014f0314053c0a7017f2b6c05fc189017f09d405fc04d017f2b9405fc41d017f2bbc05fc019017f0ef405fc067017f153405fc97f017f21c405fca89017f0f6c05fc22d017f2bb405fc5bf1341029e03380a795b6029e45880a78312029e56880a784ea029e02680a79dea029e57280a7883a029e57780a78182029e00c80a7877a029e00680a79bfe029e00180a7817e029e00d80a781aa029e24880a7819a029e27280a793b6029e43880a793c2029e59f80a7822e029e57080a7814e03d62ec80f584ee03d64e080f581062bda066c5af019b0b8c066c231019b01b4066c4c1019b33f4066cd13019b34cc066c38d019b317c066c519019b0e04066cd99019b187c066c399019b0de4066cd95019b19b4066c3ab019b19cc066c7c7019b2bbc066c46d019b3d54066ca85019b2a24066cacb019b096c066ca55019b08b4066cad5019b3614066c85d019b3d9c066c3b9019b39fc066c87b019b363c066c371019b198c066c685019b0ea4066c3a7019b1a04066cb21019b3934066c749019b033407ac5c301eb2c4407ac67501eb0e7c07acdc901eb047c20640cd867603363e080cd91d2033615080cd869e033636282a481830064060c3bd01830134060cf550183019c060cadb018337fc060c27501831084060c0c1019b2b54066cd85019b00a4066c0f5019b2b94066cef5019b2b2c066cac7019b3d9c066c3b9019b2bbc066c26f019b11b4066cd0b019b016c066c133019b16bc066c7c7019b0b8c066c157019b21ec066c771019b2bec066cd31019b0654066cae3019b39fc066cd97019b056c066cd9f019b1994066c3ab019b0334089c2310227317c089c06d022722c4089c41b02271014089c42902271464089c4c102272b84089ce5302271244089c0030227006c089c381022733f4089c9e102272f0c089c12b02270bd4089cd930227344c089c2a102271984089c7c102270ea4089c6b3022734ec089c74f0225033656d80cd80ce033602680cd803203361de80cd8182033607a80cd84ea033657280cd9596033613780cd9a16033602d80cd8266033657680cd884203363e380cd82ae03360ad80cd9b3e033656380cd95de03362df80cd8ee2033673f80cd95c6033623d80cd90f6033623680cd9eaa03367b380cd8772033677a80cd9b0a03366ff80cd9086033639580cd819a0576183815d90c2057614f815d89220576544815d9b920576042815d803605763b4815d93aa0576487815d807a057626084de82b710840adc13902b70f6c0adca8902b727840adc41b15c1055e56d815795b2055e2c28bb082672b6c099cad502672b94099cef502673614099c0c102670ef4099cdff021f2b5c087c10f02673684099cf5502673d9c099cac702671734099c75d02672bbc099c46d02672b2c099c02902671084099c25b0267106c099c405026710a4099cae3026739fc099cae10267394c099c4910267000c099c01b02672784099c769026700f4099ca8902671304099c2d302670f6c099c9af0267344c099cd3302670e34099cd9702671994099c3ab026719cc099c12b026704e4099cad90267371c099cb99026719e4099cd9302671a04099c66102671d44099c67702672c84099c9cd02672c44099c13302af317c0a9c3550a2504e65768139958e04e657781398b7e04e61928b1a82670bd4099c76902671304099c03d02670b4c099cd130267060c099cd8f02671974099cabd02670e7c099cd3b02670e3c099c7ad02671cec099c74f02670c6c099c6bd026723941b841318cee04c61d381319b9204c632e81318306363a095c3490475048e68581239bfe048e3cc81238f36048e2fc812384fa048e69d81239192048e47481da81eb2bf4572401980322bb204ac76f024d020603080818a02049a00ccadb003309d400ccad500332b9400cc01901032bbc040cac701030a34040c0f501032b84040c9e101031104040c081012b3b9c04ac4cd012b2ad404ac96b174502066ff808184ea020656d8081809a020656a808180320206577808181a202066e48081812a02066d080819b0a020656c808190f602062d280818462020662f808195ae020647c80818cae0206260808180ce02060c4808195ca020602d808195a2020611c80819a1602064d7808195f602066cb80818cca020633c80818d0202066988081824602065eb80819a76020630680819b26020633080818cee02065908081932202063b780818e8a020607a808195c202064f0808180c6020631d80818fb202062208081944202065718081958e020614680819eaa02067b380818d5a02063ae80819dea02060958081817e020600d8081892202060ad8081810204c617a81318b4e04c61f18131873e04c632f81318d52) (ReplayFast.packedGroup 6 0x256563809595aa02561de809586aa025640d80958bb602560c4809595de02560ca8095818a02562ee809581ee02561a080958b2602564248524810b2b6c042c04f010b2b1c042caef010b2b54042c275010b2b94042c047010b2b5c042c019010b0ef4042c6bf010b2b8c042c085012b08c404ac355012b206c04ac72b012b0d8c04ac5db012b212404ac0ad012b2b6404ac593012b16fc04ac0c50a49021656d808584ea02160268085809e02165658085818202167aa80859ece021656380858b9a02163ae808595ca0216577808584d2021613b80858772021602d8085803202166858085808e02166d0808595ae021603380859bfe021602880858a8e01fe2ee8a6480a30ef4028c0ef00a3317c028c6bf00a339fc028cae300a32b44028cad500a33614028cae500a30034028c11700a30384028c9ff00a32704028c5f100a304bc028c08300a31dbc028cbd700a31d1c028c74500a334ec028c57500a30864028c22100a33494059404f84d2013e00c804f8bba013e56d804f80b6013e568804f84ee013e042804f8106013e19f804f84ea013e56a804f8032013e1de804f809e0146068805195b2014610c805183c201465af80518e8e014639d8574809f2b6c027c277009f0064027c0c5009f09d4027c04d009f2b94027c443009f2b8c027ce7f009f0374027c047009f2b5c027c9ff009f0ef4027c067009f0304027c05b009f2b44027c343009f01b4027ca8d009f0f6c027cf67009f342c027c8f9009f317c027c657009f1304027c9af009f0214027c0a1009f0144027c04f00ff004403fc2c700ff344c03fcd3300ff0e3403fc2f500ff188403fc38100ff366403fc33f00ff2b5403fcd8500ff3bd403fcda100ff3d5403fcaef00ff01fc04ac3cd012b0f1404ac46d012b118404ac0d5012b152c04ac081012b04bc04ac3b9012b394c04ac0630245021656d8085803202161de8085809a021603380858182021613a808580b60216568808581ba02161a1808580da0216546808587b60216146808595ca02160068085810a0256068809595de02564e080958bba0c7a042c019010b1774042cadb010b09d4042c067010b0134042c0c1010b016c042cad1010b0374042c343010b01b4042c3bf010b0a34042c33f010b0064042c3bd010b2a34042c1f9010b2b54042cae5010b1dc4042cae3010b0254042c195010b021404eca13013b031404ec07f013b28b404ec71b013b2ac404ecab5013b292404ec1dd013b0d3c04ec985119102560338095809a02560608095808e025656b809595b6025613a809580b60256568809581ba02561a1809580da02561df809584ce02561468095867e025600c8095877a0256546809583f202560d9809595b20256572809587b602563b8809595c6025673f80959ece025679780959bfe02566e480959b4202566c280959a16025647c809598be025632b8095898202564d7809590f6025657d80959b2e025633280958cf202563408095805202563a080958ce602566988095801a02565bf8095859e025656a80959dea02567aa8095921e025630680959b26025633080958cee025659080959c9a02563a48095832a02560628095813a0256074809587c6025633a80959622025604a80bf863e02fe08b80bf90e602fe55b80bf878202fe2ac80bf8d5a02fe5b180bf9e6e21f204acad9012b01b404aca8d012b2a1404acae5012b11a404ac9c1012b2bbc04acab1012b292404ac0a7012b140404ac29f012b020404ac095017f000c05fc293017f2b8405fc8c9017f0fc405fc5251309029e57280a7821618b2036cae500db1394036c87100db2784036c11700db0e2c036cae100db035c040404784de011e685804795b6011e06680478176011e576804795a2011e56d8047819a011e11880478312011e13a804795ca011e00c8047877a011e023806d95b201b62c2806d972e01b64e581e2808f16bc023c2e3008f2b6c023c0cd008f08c4023c06d008f1304023ccfd008f344c023cd33008f0e34023c019008f3614023cd97008f2b54023c0a7008f2b44023c61f008f317c023c2cf008f099c023c189008f09d4023c04d008f2b94023c41d008f2bbc023c46d008f3bd4023c0c1008f0ef4023cf55008f019c023c00d008f37fc023c87b008f2aac023c5bf008f34b4023cd93008f19b4023c3ab008f19cc023c047017f1ccc05fc979017f29fc05fc25b017f3d9c05fcae3017f39fc05fc0c5017f09dc05fc26f017f09a405fc3b9017f22c405fc09d017f03a405fc4c3017f2ce405fcd8f017f198c05fc0bf0193013c064c0510193020c064c21901930044064c37101931a14064c0c901eb372407ac40701eb250458740c98cf2032634080c98cee032659080c99c9a03263a480c98b4e032669d80c98cea032639d80c9962203263cf80c9893203262e180c98eca20c205fcadb017f09a405fc277017f062405fc275017f2b9405fc41d017f2bbc05fc0c1017f003405fc9c1017f02fc064c11701930cac4e3409d98f2027663b809d81420276248809d828a02760858af0808f09d4023c41d008f2bbc023c5bf008f2b6c023c861008f0c9c023cad1008f0334023c189008f09d4023cae5008f1074023caef008f0304023c019008f0ef4023c067008f02fc023c667008f020c023c219008f1184023c5f1008f))) (q (ReplayFast.packedGroup 6 0x1fd4012c727004b0cec012c7b9004b05bc012c337004b16c4012c0930049009e20f802795b6009e0648027898e009e69d8027851a009e3ed80278842009e05f8027950e009e1ed8027950a009e4bc8027818a009e06080278822009e20d802795c2009e0958027899a009e03e80279dea009e05d802795a2009e167802784ce009e20280278922009e7298027965e009e62f80279236009e6c280279ece009e6ff80279eaa009e57780278772009e01c802788ae009e56c80279b8e009e0e280279162009e280802789fe009e00180278036009e44f8027819a009e68580279676009e0dd802780be009e11c80279cfe009e0138ad6819b169c066cd25019b2c7c066c3b10351032621080c9883e032605f80c995b6032657680c9818a032606080c98822032620d80c995c2032609580c9899a032603e80c99dea032605d80c995a2032620280c98922032659780c998be032648d80c99b0a03267b380c99bfe03267aa80c99112032619380c9910a032654280c9950e03262d580c987b6032606480cd819a038657780e1877203860b280e18072038603c80e1838a038645880e195b203866e380e195ae038600d80e189fe038614080e18472038669280e19a1603862d380e19a76038639d80e18636038640a80e18d7a0a92066c0c9019b3cdc066c41f019b02fc066c07d019b2b6c066c889019b1084066ca87019b2a14066c885019b0314066c0c1019b1044066c41b019b2b84066c12b019b1334066cef5019b02ec066cad1019b0b3c066c267019b1014066c491019b1da4066c4c1019b2cbc066cc5f019b246c066cd85019b37fc066c419019b0344066c873019b2acc066cad7019b3684066cad9019b3724066cf2f019b23e4066c87b019b032c066ca1f019b03a4066c195019b1584066c6a9019b08e4066ca990209032620f80c9817e032603e80c995b6032644480c98842032654380c9910a032606280c98176032656880c98182032620d80c995c2032659780c982be032649280c995ae032606480cd8fa2033655980cd947603363f880cd8ac2033611c8a98819302fc064cadb0193107c064c42101932bb4064c15f01932b5c064c0c501930304064c41b01932b84064c925019301f4064c88901932a1c064c3db01932a14064c88501930c9c064c12b019302ec064cad101932cbc064caef01930594064c03901930714064c23901932b64064c00301932a64064c0c9019b28ec066c7f1019b083c066c271019b0bc4066c33b019b1bd4066c8fd066d032620f80c98182032621080c995b6032605f80c995da032648d80c980fa032644280c982be032656b80c98176032656880c9965e032644480c9950e03261ed80c9864e03260b280c98472032654c80c9895e0326307847a818b2bb4062cae3088501f603e80c5943e2b8a03ec07d018b2b6c062caed018b0a54062c013018b106c062cae1018b143c062c4bb018b2294062c487018b16c4048400f801e2b6a03ec0bf00fb107c03ec42100fb2b6c03ecaed00fb004c03ec41b00fb2b8403ec50f00fb2a1403eca8900fb1bdc03ec71900fb0f6c03ec25b00fb2b8c03ec36300fb062c03ec0c500fb2f0c03ec20300fb2b5c03ec6ef00fb04e403ec78d00fb01f456c40c58676033a060cadb018302fc060c42101832bb4060c0dd018308c4060cac70183004c060caef0183143c060c41b01832b84060c65301831b1c060c25b01832b8c060c6ef0183144c060c36301830894060cad9018305ec060c33b018300e406740bf93c202fe20d8ae081672bb4059c273016700041a240ad81c602b61aa8126810b09d4042c7df0689019e0a2830480b7198402dc66300b7367c02dcd8f00b723e402dc51916310146195867c809f1d24027c751009f12dc725404d95c20136577804d88da01361dc804d8a1a01363de8d0a808f09cc00c403f8d6e00fe47c8ad6806f0c6c296401384de004a00cc26f00272bb4009cadb002709d4009c04d00273bd4009cae50027342c009c04700273684009cad700270304009c01900273d54009c067002737fc009cd850027016c009cad10027013c009cacb00272b1c009cf6700272bbc009c5cd00270ee4009c277002709a4009c46d00271d74009c013006f1a7401bc843006f0c9401bc32f006f1afc01bc267006f0b3c01bc231006f2b6401bcdc7006f2b8c01bce7f006f317c01bc051006f23e401bc3b5006f0f0401bc011006f007c01bc2c919e5004e0428013809a004e7aa801395b6004e02780139ece004e56380138b9a004e3ae80139596004e134801384ee004e1dc801395de004e02d801395a2004e56a801384ea004e5728013808e004e6d0801395ae004e00c801380ce004e00680139bfe004e0c480138e56004e04a801398be004e0c08013818a004e2ee801381ee004e23f80138b22004e2c980138c22004e2808013853e004e29780138bb2004e5c680138106004e0098037807e00de01b80ad8ede02b65eb80ad826a02b635780a191f2028656c80a188de028607480a1877a02864b680a19b8e028657280a1958e028657780a184b6028673f80a195c6028623680a19596028656a80a19b0a028677a80a19a16028600680a18e7602863a280a180ae028669d80a19a4a028605980a18b4e02862b880a1803a02864978010813b28b404ec84906c5) (q (ReplayFast.packedGroup 6 0x2bb4029c02700a70d54029c41b00a72b84029c50f00a71014029c41100a71244029ce5300a72cbc029c22b00a70c44029c03100a7089c029cad100a7317c029caef00a70fec029cac700a728f4029c80b00a72044029ca8700a72da4029ca4d00a70d3c029cad700a70014029c8f900a70a7c029c23900a7006c029c05300fb219c03ec2f100fb2a4c03ec0130185014e6ff805395de014e210805395b6014e5638053950e014e52680539b42014e6c280538ed2014e26080539a16014e4d7805395ba014e6cb80538cca014e074805385a6014e68980539a66014e17a80538c42014e1c080539b26014e33080538752014e34080538262014e59080539322014e58c80539b1e014e32e8053957a014e58880538d22014e73c80538052014e1d580538ce6014e02780539eaa014e7b380538d5a014e3ae805395b2014e6e48053967a014e43d80538626014e73a8053876e014e029807d8fce01f679b807d943e01f6571807d9cfe01f677a807d8d6201f65dd807d848e01f60ac829680a737fc029caef00a72934029cda100a72b6c029caed00a73614029c76900a71304029cd0b00a726bc029cadd00a7365c029c66500a703a4029c2d300a7344c029cd3300a70bd4029c62100a70e04029cd9300a71984029c3a900a71a04029c13100a72c84029c99100a72c64029cd8f00a71974029cabd00a72c44029c69100a739e4029cb3d00a70c4c029ce7500a70edc029cad900a721ec029cdc900a73924029cad700a72b1c029cb6900a73d9c029cf5500a71694029c53f00a70a34029c79900a70f94029cef500a706cc029c64700a7169c029cf2f00a70524221401f804e007e1aa801f8836007e570801f965e007e208801f880a007e113801f95a2007e56d801f817e007e20f801f8842007e39d801f8fbe007e00f805395de014e20e80538b4a014e1fd805381a2014e563805395ae014e187805383ba014e16f8053947a014e56c8053950e014e146805396d2014e1f2805387b6014e55a80539562014e1a78053800a014e3858053853e014e08380538472014e149805385ae014e1908053853a014e14387ce803f107c00fcadb003f1f7c00fcef5003f02fc00fc421003f2bb400fc027003f106c00fcae1003f143c00fc411003f089c00fcd85003f37fc00fc01f00a72b64029c5bf00a72f9c029cb4300a72294029c77100a716ac029c11500a701bc029cd0b021d007e05f801f95b6007e3ef801f803e014e029807d821a01f656b807d80de01e2029c0430b55007e56d801f8fbe007e39d801f8836007e570801f883e007e210801f803e014e1de805384b6014e404805395c6014e3a780538636014e35e898a803f2b6c00fc7df003f1cec00fc027003f106c00fcae1003f007c029c07900a70fe4029c8db00a72184029cbe900a7014c52c401f95b6007e3ef801f883e007e068801f817e007e210801f95da007e39d801f804e007e56b801f803e01f62f4807d950a01f640b807d851a01f640a807d973a01f60ee807d901601f6204807d80fa03061e980c18b7e1ca203ec47b063d007e6d0801f9bfe007e56d801f817e007e20f801f9b0a007e3d6801f804e007e1aa801f880a007e208801f8922007e3b4801f8982007e685801f935e007e57d801f9b2e007e014801f9a62007e20d801f95c2007e22b801f9162007e62f801f844e007e14f801f8036007e163801f9a26007e5cc801f85ea007e0c1801f9b2a007e336801f8756007e339801f9b1e007e331801f8752007e340801f809e007e3ef801f8bf2007e328801f82da007e068801f9dea007e729801f8456007e188801f8062007e7b3801f9eaa007e565801f84b6007e5f4801f821e007e1dc801f95c6007e73f801f9b8e007e51e801f84fe007e5ee801e804f2b6c013c41f004f1084013caed004f3614013cf67004f37fc013cf55004f246c013c0c1004f317c013c41b004f1044013cae1004f143c013c07d004f099c013c2cf004f02ec013cad1004f3bd4013c0c5004f04ac013c4cd004f004c013c0c9004f25e4013c02701df2b1c077c88f01df0ee4077c25b01df39fc077c0ef01eb2b6407acdc701eb03d407bcd3b01ef1cec07bc31b01ef285407bc45701ef1af407bcda101ef116407bc1c501ef22c407bc8e501ef342c07bc01b003d03d656d80f5804e03d656380f595de03d602180f5895a03d668580f595b603d620f80f5884203d657680f5818203d620d80f595c203d628780f580fa03d605d80f595a203d606280f5802603d606480f592f203d601380f581de03d66e380f595b203d656380f595de03d612d80f59eaa03d67b380f5877203d644780f5882203d609580f5899a03d677a80f5880a03d624880f598be03d648d80f59b0a03d66ff80f5838a03d645880f5803603d607480f58b4e03d669280f580ae0872077cac701df2bbc077c61d01df2e44070c54f01c3121c066c21303e9009e20f80278192009e4bc80278842009e05f802795b6009e5768027818a009e00980278836009e57080278256009e03e80278176009e56880278a1e009e48d8027950a009e5438027898e009e1ed8027804e03363e880cd96d2033652680cd95ae033601280cd914a03362a780cd93fe033617580cd85e60b72012cad9004b13fc012c2f1004b0a94012c1d7004b0024012ca91004b) (ReplayFast.packedGroup 6 0x1cec02ac0bb00ab009c02ac81900ab2b4402ac33500ab2f5c02ac05502e903be1a580ef831203be57680ef95ca03be11880ef81c203be03c80ef895a03be57080ef883603be3ab80ef80d62b42070cad501c32b94070c19901c32b44070cbd701c3150421a40c9837203260db80c995aa03261a7871881870bf413040799b0a01e61de8079828601e63ef8079800201e656a80799bfe01e651e807995ca01e677a80799ece01e603c80c39596030e53980c3958e030e5f480c395de030e1dc80c395b2030e6e380c38a1e030e0b680c38186032602a8458818711bc061c76901871304061c7ad01872b1c061caef018711b4061c7df018700a4061cd0b018728a4061c5f901871cec061c9af0187317c061c6510187191c061c8d901872bec061cd310187096c061cd9701872b8c061ce7f018719ec061c31b01872544061c6bd018719cc061cad701873684061c8e501870c8c061c8f901871994061c519018733f4061c831018703a4061c67901870e04061cd130187130c061c6810187364c061c1830187013c45d4079800201e63ef807995ca01e656a8079947e01e651e8079827e01e61de807981ba01e614680798bd201e61938079831201e62878079818601e62aa80798e7601e6013807993c201e656880798ede01e646c80798d7e01e65718079863601e603c80c981a203264c980c996d2032656c80c995ae032609380c9832a03262f580c993fe032607180c98966032648080c9866e03260bc80c99532032629b80c98642032615080c9854a032616b80c984660326135836c80f32b5403cc02700f3062403cc0dd00f3000403cc7df00f32bbc03cc079019312b4064c53b15ad030e28780c38002030e3ef80c395ca030e56a80c38192030e57780c380f2030e0618ad681930004064c5e901930624064c0dd01932b94064cad50193264c064cad70193287c064c56101932b8c064c2390975031611c8ad081870434061cbe715b100ae3d0802b805617e205fc02b0f4101f66898d32804f007c013c273004f007c013c02700fb064c37e406f95ae01be3f5806f83ae2472029c35506c5009e0008aec803f107c00fc421003f2b6c00fcaed003f009c00fc227003f2b4400fc41b003f2b8400fc50f003f007c029c05300df004c037c06f00fb2b6403ec5bf00fb2f9c03ec54f00fb229403ec48700fb084c03ec6e703e901be029806f803e01be69d806f804e01be1aa806f880a01be208806f892201be3b4806f898201be56d806f883e01be05f806f95da01be20d806f95c201be287806f965e01be115806f862201be018806f844e01be568806f98be01be6c2806f805201be7b3806f9bfe01be7aa806f80fa01be02f806f80de030e1de80c3947a030e40580c388ae030e5f380c3853e030e45880c38472030e6e380c38036030e07480c395ae030e6cf80c38e82030e16380c38b5e030e29180c390c2030e09e80c38ce6030e2c780c395ba030e50e80c39a66030e5cc80c3874a030e6cb80c39dea030e58f80c39b26030e58c80c38cca030e1d080c38cc2030e6c780c38cf2030e1b780c38cee030e32e80c38d02030e1c780c39642030e33a80c3809e030e32f80c39322030e58880c39c92030e59a80c38516030e1dc80c38f0a230a037cadb00df1084037c06f150901f605f807d883e01f6210807d95b601f6576807d80a601f6009807d803e01f669d807d804e01f620d807d95c201f6287807d882201f6202807d844e01f6568807d9ece01f66ff807d80fa030e37380c387f6030e54480c384b6030e57180c39cfe030e06180c59b8e0316070861c81873d54061c5cd01871d74061cef5018725b4061cd8501871244061c76901871304061cd0b018726bc061cadd0187365c061c22b01870c44061c03101870d54061cc5f018700a4061c67b018719cc061c0c3018b001c062c745018b101c062cad7018b3684062c8f9018b1994062c0e9018b19e4062c2d3018b1a04062cd13018b013c062cd33018b2e64062c4c5018b364c062cb19018b1984062cd8f018b19dc062c65d018b2c84062c675149d030e57080c39dea030e7aa80c38772030e24880c38ed2030e26080c39ca6030e11580c38622030e01880c386aa030e62f80c3844e030e44f80c38186031600280c5869e031601f80c59786031607480c59b421742061c49101870a7c061c8b10187006c060407d9a1601f656d807d883e01f6576807d804e01f61aa807d883601f6287807d80a601f61de807d97ce01f66e3807d844e01f6202807d882201f622b807d853e01f600d807d916201f6405807d947a01f6009807d803e01f669d807d892201f662f807d862201f6115807d9b0a01f67b3807d9bfe01f67aa807d8aee01f650f807d8bd601f6243807d95c601f673f807d9dea01f603e80c38182030e14a80c38fce030e14480c383ba1ca2060c5cd01831d74060c76901831304060c9af01830b1c060cd13018334cc060cb990183364c060c2f50183060c060cd8f0183198c060c67701832c84060cadd0183365c060c029018319b4060c3ab018319cc060c3a901831a04060c04f018300c4060c3b901832734060c5a701832c44060cb1f018319d4060c24501831a14060c39906dd01f62fe807d81a201f63f3855e80a7007c029cd3b00a72b6c029c41f00a702fc029c42100a7))))) (q (q (q (ReplayFast.packedGroup 6 0x48e03181238ede048e4ae812395c2048e72981238e8e048e4088123906e048e2878123926a048e12481239b42048e0918139804204e634f82f481f72b4407dcad501f72bb407dc00101f725e407dc32701f7008c07dcaef01f72b2c07dc01301f737fc07dc03701f7361407dc0bf01f7050407dc76901f7130407dc0dd01f7317c07dc8f901f703a407dc2d301f7025c07dcadd01f7365c07dc02901f703bc07dcd3301f7183407dcd9301f719b407dc3ab01f719cc07dc02d01f7003407dce7f01f71f0407dc1c901f706e407dc03101f7063c07dc91b01f7368407dc66101f71f8c07dc3a901f70b0407dc04f01f706c407dcb0501f733d407dccf301f7012c07dc2f501f707ac07dc51701f7073407dc47901f71a7c07dc8a501f7092407dc01701f713d407dc08901f504d60998135800a04d65768135959604d606e80c48267008c099c90b15dd04c60dc813183861202011c02302632264572412f838604be0e4812f867604be0e9810e8047008c097caed025f3614097c0bf025f39fc097c7c1025f0504097c769025f1304097c005025f0004097cac9025f0374097cc5f025f23e4097c0e9025f0b4c097c0ef025f04bc062c001018b0a54062c189018b01ac062c0c515c904be6ff812f828204be3b4812f898204be169812f812e04be56e812f9b2e04be014812f9a6604be306812f9b2604be336812f875604be339812f839204be0dc812f806204be4fd812f90ce04be437812f9dea04be56c812f9b9204be6d0812f90f604be33c812f8cc204be3f1812f81ea04be3408b1c82272bfc07a4023806e008e576802395aa008e05f80238386008e0e480238676008e57280238046044e24b811395a2044e089812f95b204be6e4812f8a1e04be6c2812f828204be3b4812f898204be013812f808e04be2a7812f825e04c6099813198be04c6098813591f204d6074813585a6025a099c04702670d54099c1af0267024c099c50b026716c45bb413190f604c66988131808e04c601d81319ca604c60a081318ed204c62608131839204c60dc8131806204c662f813191f204c644c8131832604c607481319bfe04c6169813181de04c6563813196ca04c66d081319dea2c8a097ca75025f2b1c097c0dd023f13a44ff4115892e045656881158a1e04561b18115838204560498115913204560068115800204560138115802604562a781158a1604561068115843204562d88115878e04561da8115971a04563008bd482272264089c00113ed008e576802395aa008e0e180238392008e19d80238312008e53a80238002008e11880238046044e43d811395b2044e0e98113821e044e5688113803e044e27489fe80472bb4011c03700470624011ca7500470004011cdff00472b54011cd85004702fc011c14100471da4011c4c1004708c4011cc5f004723e4011c0e900470b4c011c09700472b74011cd97004700a4011c0ef004734cc011c60d0047364c011c66d00470eac011c67300473bd4011c0130047143c011ce7f00471f04011c1c300470724011c33b004706e4011c03100470014011cd2d00472c64011cd8f0047198c011c3a900471a04011c04f00470434011c3a700472c84011c5c300472c44011c67500470e7c011cdc90047074c011c1130047342c011c59b0047043c011cad100471a7c011c5410047008c08ac0210491043e18c810e822708e4089c07102272b44087c227066d04360a0810d8ed20436260810d98be043647c810d81d20436002810d81ea0436350810d8472043625d8ae080a708c4029410595aa041625481058dd6269201bc037020b0434082cadb020b041456a410d806e04360e9810d95b20436186810d862e2b9201bc03715c903d668583e281df344c077cd1501df342c077c1df098500de56a8037863600de0e18037839200de19d8037800a00de0e08037866e00de0c4803781c600de1aa8037844e00de5688037847200de0138037824e00de0318037805600de0778037806e2b62015c73b00571f7c01540bf838602fe0e480bf867602fe00280bf9a7602fe18d80bf95aa02fe07a80bf8fbe02fe25480bf820a02fe0e080bf866e02fe0c480bf81c602fe11380bf95ca02fe56880bf847202fe39d80bf804e02fe09380bf80c602fe05f8976820b2b9407bc1d301ef06e407bc1c301ef158c07bcaed01ef000407bc01301ef2b6407bc10501ef1f7c07bc10d01ef109c07bcaef01ef169407bc1dd01ed0436182810d860604362ed810d846e0436452810d8e761c6a082c7df020b0c94082c3e5020b2bbc56340f78e7603de57680f795b203de3ef80f7863603de29b80f7868e03de18480f780f203de4da80f795c203de503803a81eb34ec07ac03701eb2b64077cadb01df1294077c19315c900de0e18037839200de0dc8037806e03be0c48a7480ab2bb402ac05501df0d2c077c19d01df03d4077c7df01df1cac077c0ef01ef2b4407bc86101ef2b5c07bcad501ef1f7c07bcae501ef285c07bc50f01ef206407bc7f701ef27fc07bc977042d03d639d8ad481df2b54077c31501df1d34077c22701df073c2e74055869601563ef8055831201561a6805580aa03be3ba80ef81de2b5a02ac34b00ab2bb402ac18900ab0d3402ac18900ab2b5402acae500ab08c402ac7df00ab2b1c02ac45b00ab2bbc02ac50f00ab) (q (ReplayFast.packedGroup 6 0x3ee4a784a0816f143c05bcad5016f2b6405bc099166102d656a80b5838602d60e480b5867602d605d8496815f014c057cad5015f007c057c05b015f143c057c053015f2b6c057cad5015f011c057c54f015f02d4057cad9015f074c057c02d015f0044057c1c3015f0724057c33b015f06e4057c0b7015f0adc057c5b1015f0f1c057c3b5015f03ec057c51d015f219c057ca93015f1c9c057c211015f1ee4057c221015f1804057c91b015f0c3c05740fb9eaa03ee7b383b8816f016c05bc50f016f014c05bcadb016f011c05bc819016f153c05bc0b5016f00b405bcf55016f004405bc0b701f73d9c1dc40b795b202de0e980b7805a02de56a80b7837202de0e480b790ce02de54980b7896202de09d80b78e4e02de40580b7844602de5c3809a816b014c05acadb016b037405acad5016b02d405bc189016f007c08f40b580b602d602980b595b602d656a80b5808e02d628780b58a9e02d606e80b5838602d60e480b5867602d600280b5822a02d611f80b5846602d64ff80b5816a02de00f84e8816b2b6c05ac72d016b083405ac219016b011c05ac50f016b003405acb2f016b2e3405acbab016b0ed405acaef016b157c05acb65016b14d405ac0b5016f02dc07dc57301f70f6c07dc56f01f70ffc07dc441053d016e029805b95b6016e02d8294817f035405fc0e7017f062405fc5f1017f054405fc97f017f152405fc693017f186405fc0d10729016e029805b95b6016e118805b8312016e56a805b800a016e05d805b95a2016e2a0805b9606016e00f805b825a27fa029c03715d901262818382806f000401bc193006f09cc37e402389522b52008caed00232b94008c44300232b54008c1c300230724008c33b0023014c008c18900230044011c49715a1004601b801180a600460c4801195ca004657680118046004657780118326004656d8011802600460068011852a004628780119756004600880498a9e00c6106803184322e32008c05300230624008cad50023070c008c1c900230cec008c03700232b94008c19300232b6c008c2950023008c008caef0023004c008caed0023143c008cbab002337fc008c19100230604008cb2f002303ec008cc5f002323e4008cd85002302fc008ce7f00231f04008c1b900232b64008cdc7002304bc008c08f002304c4008c0110063277c018cda1006300c4024cef5024500c60718031837600c625a8031849e00c6055804880230504008c76900231304008c8f90023317c008c0e900230b4c008c09700232b74008cd97002300a4008c0ef002334cc008c60d0023364c008c66d00230eac008cdc7002319e4008c68300231a04008c04f00232b64008c1d300230724008c1b9002300c4008c04300233bd4008cd0b0023048c008cda1002316bc008c7eb00232184008c5190023016c008c72f00232c64008c6770023363c008cb210023170c008cb11002319d4008c685002303d4008c36f0023348c008c5670023084400840fb838603ee0e480fb867603ee1aa80fb81f604ce0988ad881f70d5407dc5bf01f703ec099c50f0267229406740fb84e6004a029cae500a72bb4029c13300a72b54029c0fb00a7074c029c12f00a7014c09c410d826a2bba07dcaed01f72b5407dc02301f704cc07dc0fb021b3bd4086c001021b2bbc086c013021b143c086cdff021b3614086c029021b02fc086ce7f021b1f04086c1c3021b0724086c33b021b0504086c769021b1304086c1b9021b00c4086c005021b2b64086cdc9021b21ec086c039021b0114086c105021b128c086cd97021b317c086cad1021b19ec086c8f9021b043409ec239027b19cc09ec0e9027b19d409ecd0b027b0b4c09ec0ef027b2c4409ec9af027b34cc09ecaab027b364c09ec66d027b0ecc09ec679027b19dc09ec681027b2c84502413995a204e6013811e826b0f1409ac54d0881048e01481238282048e3b481238982048e6858123935e048e56e81239b2e048e33d81238ce6048e074812385a6048e07781239a66048e5cc81239b26048e33681238cf2048e3408123809e048e0e481238372048e01881238cc2048e3f181239642048e0d881238b86048e67a812399e6048e12281239622048e0f881238cea048e07a81239a4a048e13d8d2281f7070c07dc1c901f70cec07dcad501f704cc07dcaed01f7000407dcacb01f7037407dcae501f727bc07dc13501f701ac07dcad101f7342c07dcef501f7008c07dcaef01f7004c07dcdff01f7361407dc0bf01f7050407dc76901f7130407dcc5f01f723e407dc0e901f70b4c07dc09701f72b7407dcd9701f700a407dc0ef01f734cc07dc60d01f7364c07dc66d01f70eac07dc67301f739fc07dc7c101f706e407dc03101f7048c07dc18f01f7246c07dc0fb0273368409cc5bf0273143c09cc66102731f8c09ccad902730ea409cc2c10273074c09cc04f02730cdc09cc1b10273122409cc1cd0095048e0e4812395aa048e099812395da048e00081239596048e06e812395ca048e4f78123826a048e035812395a2048e013812392f2048e3f3812393b6048e77a81238026048e01b81239b0a048e05f81238282048e3b481238982048e62f812391f2048e074812385a6048e04b812395ba048e6cb812381de048e6998123805a048e73f81238372048e018812381c6048e093812380c2) (ReplayFast.packedGroup 6 0x1f61e9807d8b7e19a203ac50f00eb094c03ac25100eb083403acaf100eb270403ac3b500eb02a403ac529022d01ce563807395de01ce565807397d201ce1e88073891601ce07681f480a726bc029cadd00a7365c029c66500a719b4029cda100a7364c029c5af00a71834029ccfd00f9011e1e38047811202f2004c00915c9005656b80159496005600282a080132bb4004c0470013103c004c0530013143c004cad50013011c004c8190013002400ac02d002b04fc00ac001002b099400aca71002b2b2c00acac7002b2b4400ac93f002b1afc00acaef002b2b8c00ac435002b012c00acad9002b0054039c1530d95005656c801595aa005656b8015802a01ce05285c08097143c025c5bf00970124025c54f0097141c025c213030d00262878009831200260c9800995b600260168009827e0026538800995960026563800995de002612d800995c60026004804b802a012e56c804b816e012e2d18be6802b2b5c00acad5002b2b6c00ac5c1002b101c00ac861002b1de4395400980e600260c9800995b600260ea800980a600262878009802a002601680099596002649f800995c20026563800995de002612d800995c600262a280099506002656a80098256002673f80099756002623680098b9a002677a80099a160026540800984ca00267b38009827e00260c880098302002662f8009831200266c280098052002604980099a76002600280098b02002647c8009822a002605b8009873600262378009801e00264d7800981d2002656e800985a600260778009898a00266cb80099a6600265cc8009963200266c980099b1e002633680098cc600261d580098752002633980098d020026027800980ea00261a780098bf6002604380098dde002645e8009916e00260fe8009873a00261128009811600263a380098e8a002646480098096002647f8009801202be47480af81ea02be0c380af874e02be07880af803a02be59080af87a202be2cd80af9b8e02be52c80af873e02be6d0810081172b54045c00d01171c6c045c79901171e74045c88701170ab4045caf301170aa4045caf1011707ac045c32d06bd021e029808780e6021e0c9808795b6021e0c48087805a021e563808795de021e565808784b6021e57180878b02021e05b80878a1e021e00a8087927e021e570808795aa021e09f80879502021e54180878256021e03a808781c6021e0318087972627fa03acadb00eb003c03acae100eb151403ac71900eb1bdc03ac36300eb10cc03ac84900eb0e7403ac72b00eb1e343774073832601ce56d8073805a01ce563807395de01ce56a807386aa01ce09f8073831201ce565807380ea01ce455807395ae01ce2c08073903601ce2ed8073823a01ce0c9807395b601ce0168073958e01ce577807395aa01ce1aa8073827e01ce0c48073959601ce03a8073915601ce56b80738b0201ce02980738a1e01ce0238073975601ce49f8073934a01ce3a38073950601ce5408073801a01ce0458073865a01ce0398087849e021e5c680878a1e021e10a8087843e021e49680878942021e2468b2680e72b84039c073010f021c057caf1015f2b8c057c17f015f020c057c9290c95014e0298ad48133001456b4085940e2b0a029caed00a7014c042c13f010b2b6c042c1930165014e02980858e7602160c98085883e02160cc80858dee02165688085815a0216042876e80a702bc029caed00a72b6c029c7df00a700b4029c01f00a70664029ca8100a72b1c029cad900a72b44029caef00a7287c029cbe900a7014c04ccae301332a8404cc5a30133026405ac73b016b062419a40af95da02be05780b595b602d6565802c815f064c057c41f015f16d434640a988ce234a049cdff01270004700405584e6004a029c02715a900de47c80378bbe2b5a00fc0a9003f2bbc00fc093003f2b6c00fc053003f010c00fc093003f2b6c00fcaed003f2b5400fcae5003f2a8400fc093003f2b6c00fcaed003f014c00fc1ab003f2b4400fcad5003f00dc00fc50f003f2b9400fc819003f1f7c00fc5f9003f018c00fc73b003f007c02ac055015f2f24057c435015f02bc05ac4b3024d02be56a80af8fd602be3fa80af95ae02be00280af824e02be07180af8a0202be34680af856a02be51f82a080ab024c02acadb00ab00dc02ac32700a9014e049805395b6014e3ef80538b5a014e27b8053877e014e56b80528153024c054c14f15b5024e5728093806e024e57680938002103a02dc0bf024d014e57280538fbe014e520805395da014e070805380f2014e22b805395c2014e20d80538eae014e05d8ad0806f09cc0094005800a00de571803795da1afa015cb51005700742d34005800a2b92008c4cb002313540544005800a00465768011806e2b6a002caed000b070c002c1c9000b0cec002c011000b0c6c002c023000b0014015c00100572b54015c0f70057043c015c1c100570cdc015cad100570624015c0e3005708e4015c01f00572d6c015401195da004602d801180a6004656d8011808e004628780118022024e0e180938392024e19d8093800a024e0dc8093816a024e5688093815e024e56380939ece024e57780938772024e7aa80938b02024e07d80938126047e011811f8d96047e0c4811f811e02da08ac4d3022b15a432240fb849203ee0e680fb836a))) (q (ReplayFast.packedGroup 6 0x15344fc404981c60126408804992ee049a018caed006300044f7401981fe05f200ac64115a9004e57680138002004e00c801395da004e56a801380260056572801581ba00560248015885600560168015806200565778015863a005600a806d910a01b60c4806d90ce01b656c806d90de01b656b806d800a01b6006806d894601b64ed806d95a201b6546806d83f201b6559806d869e01b6287806d867201b637b806d8a9e01b655f806d87aa01b6464806d841a01b610c806d95c601b6044806d93fa01b651d806d937601b61ee806d951601b608b806d95c201b605380808093004c024cef500932b94024c01500930624024caed009300c4024caef0093219c024cad9009321ec024c0dd009321bc024cad7009323e4024c00500933724024c6ad00932b54024c02d00933d54024cd850093024c024cc5f00933cdc024c1190093128c024c05500932794024c81900932b44024ca8d009307e4024cab300932ad4024c34f00933cbc024cee700930ce4024c71900933d9c024c9bb009334ec024c54f00931d74024c239009300ec024c6a90093342c024cae1009325ac024c3f100931414024c18d009311e42d3401395da004e00a80138062004e577801390de004e56b8013800a004e56a8013805a004e000801380260126024806d869e01b6287825c80932bb4024c6f700930004024c01300930464024c6eb088d00c600a8031809200c60c48031806201b6430806d95ae01b6002806d95da01b6572806d95aa01b6016806d81ba01b6013806d894601b621a806d95a201b60368075950a01d60fc8075869e01d604f8718809300c4024caed00932b94024c0010093004c024c01500932184024cad700930014024caed00932b54024c02d00930004024c11900932064024c9e5009307e4024c34f00931c64024c4db0093072c051403195ca00c656c8031809200c65768031800200c60c480318bd200c60098031801a00c6251803193de00c65688031823200c62a78031975600c2024caed00932b94024c01500932b54024c02d00930374024c04900eb1c6403ac22700eb2b4403ac02700eb10d403ac07500f72adc03dc06d151901d656c807595da01d656a8075809201d638d80758e8e01d638c8075844e01d65688075800201d600980758e7601d62df807580f601d6570807580c201d203dcaed00f72b5403dcae500f7009c03dc02d00f724d403dc50f00f70f6c03e407595aa01d65728075804e01d60248075815a1c62024cad900930054024c32700932bb4024cad5009316fc024ca1300930864024c20d00932b94024caed0093128c024cad100930004024c01300930054024c02d00930034024c1190093011c024c81900932704024ca8d00930f6c592401595da005656a8015805a0056000801581ba0056006801586c200565a480158e5a005613a801595ca00560c48015811a005608c8015804e0056251801593ca005640c801595a20056546801583f20056023801587b6005603d8015886a005603a80158bb6005604f801595b200562df8015809200562a78015841a005601d801584320056028801595c200564e08015860a00564b58015948600561e280158ac600565c38015802a0266115809a80eb2bb403ac02d00eb2b5403ac00100eb0d8403ac27500eb2b9403ac11900eb206403ac1f900eb1c6403ac71b00eb0d3c03ac0750131027e572809f8fd6027e3fa809f95ae027e002809f87e2027e570809f8782027e1bd808080f72bb403dcad500f7000403dc72d00f7062403dc08d00f7037403dc02d00f70d8403dc27500f72b9403dc4a300f72b4403dc04700f7009c03dc6bf00f739fc03dcae300f7046403dc81900f707e403dca8d00f72d2403dcd3b00f73bd403dcd8500f700a403dcf5500f7024c03dcc5f00f72bbc03dc6ad00f7293403dca4900f72b5c03dcda100f7001403dc8f900f70d3c03dc65700f7246c03dc1a100f71bdc03dc4c100f70a9403dc77900f71e4403dc8e900f733d403dcd0b00f70b8c03dccfd00f7146403dc1f700f7014c03dcd1300f72c6403dcb2100f719bc03dcd3300f7363c03dc67300f7183403dc65d00f7364c03dc52100f7198c03dcb1100f70ea403dce4900f71a4403dc68100f7013c03dc99100f739dc03dc68b00f702bc03dcad900f7371c03dc02500f711bc03dcb1f00f70acc03dc08b00f72b8403dce5500f73d9c03dca2f00f70f0403dc09f00f502be3a380af9e6e02be13a80af801a02be12980af8b6602be10680af96fe02be24980af9ece1d72046caed011b0004046c7e706c101f6572807d95de01f6006807d84a601f6124807d84a201f6044807d841a01f64e0807d878a01f608b807d8c2e01f6195807d8162257a03ac0af00eb2bb403ac02d00eb2b5403ac00100eb2b9403ac72d00eb077403ac18900eb2d2403ac36100eb1d1c03ac01300eb01f403ac22700eb2b4403ac00d00eb011c03ac08d00eb1e3c03ac8c900eb2a3403aca5900eb293403ac07501670cac059c46b060d02be57680af95aa02be11380af95a202be07180af805a02be00080af81ba02be57780af8bda02be3ee80af8bca02be21080af831202be57080af80c2049a054ca1115d902960e38184802b179400a408b92d604aa043cad9010f157c043c117010f25fc043c1f5010f18245e6407d8002) (q (ReplayFast.packedGroup 6 0x126433804985e201263fa8bea804b2b64012c049004b219c0124049805a012669d80498062012656c804995ca012657680498002012600a8049970201261ed804980b601260498049823201267aa8049805e012668580499cfe0126571804995de0126024805d864e0176432805d94ba0176577805d80aa01767b3805d8026017651e805d9b0a017606e805d88da017677a805880b70b3c02dc7e5077d01661dc80599a76016662f805995ae016647c80598cae0166260805980a601666e380598cf2016634080599b4201664d7805995b20166237805981d20166169805981de01666998059973201666c980598cc2016633b8059964201664c880599c9a016601480598cde01663398059809e01660888059801601662618059927a016626a8982809300b4024caed0093024c024c01300933614024c02f0093342c024cd3b00930054024c0dd0093317c024c03100932b5c024c8f90093195c024c4c10093014c024c0390093371c024c67900931a04024cda1009326bc024cad9009311bc024c0e900930b4c024c0ef009334cc024cb990093364c024c661009319dc024cb2100932644024ce4d009300a4024c66f009319cc024c04f00930004024cb8100930154024cf67009328f4024cf55009339fc024cae300930ef4024c28d00931cb4024c7e500932b94024cef50093099c024c0bb009311b4024cad100930094024c3b900930444024c00b0093037c2614025802a0096009802595da009600080258e5a009605d802595a2009657280259a760096018802595ae0096002802580aa009608c8025947e009651e802595c600965258025949200961a78024806300b4018caed0063024c018c01300633d9c018c015006328fc018ca3d00633d54018c02f0063342c018cd8500630374018cc5f00630164018ca4d0063294c018ca5500632bbc018c3b900631414018c03900632b64018cdc700632184018c7eb00632c7c018c2f100632b94018cef5006306f4018ca5900631cbc018c46d006301dc018c2a5006300c42d3402d805a2bb2019cad900673724019c87b0b9100c60d38478805f00bc018c02d15d900be571802f805e00c600a803184de00c6009803181ba00c657680318a1e00c656a8031806200ce437803395ae00ce002803380e200ce5728033804e00ce3508033903200ce2b08033832a00ce5708033897600ce5b480338bde05da018c01300632bb4018c09300633d54018c02f00630054018cd8500630374018cc5f00632bbc018c03900632b64018cdc7006311bc018c01f0063218c018c86500632184018c769006334ec018cad700633684018c4c1006323e4018c1df00632be4018ccfd006303a4018cadd006303bc018cd97006334cc018cb9900631994018cd93006319e4018c66100631a04018c7e300632c84018caed0063024c018cd85006300a4018c741006319cc018c04f00632bbc018cad50063143c018cf67006309bc018ce7f00632b8c018c0dd00630034018cae500631a84018c4ad00632eac018cae100631514018c4bb006328d4018c23900632c44018c67500631974018cd8f00632c64018cd2d00633494018cd2300630884018c0ab171900be576802f800200be396802f95ca00be56a802f804e00be06e802f817600be568802f80be00be009802f831200be287802f851a00be3c2802f877a00be4dd802f8bd600be220802f847200be3bb802f818e04a200ac015005f2b5c017c013005f0ef40df401595da005602d801595b20056009801595aa005651f8015947a005600080159ece00560048015806200560c4801595ca005602a80159b0a00561de801581ba0056006801591f20056017801580c600564ed80158fce0056013801592f200560358015802a00ce0df803395a200ce57080339ca600ce6d0803380be00ce4bb803380ba00ce5eb8033809200ce28780339a1600ce54c80338e8e00ce4ab8033957e00ce69d803384a600ce5f380338a9e00ce4118033804200ce571803395de00ce10680338d3e00ce492803387fa00ce5bf8033829a00ce51d803393fa2392017c031005f00bc019c0bb15a100be06e802f802600be1de802f806200be0c4802f80b600be56c802f8fce00be4ed802f95ca00be576802f95aa00be013802f824e00be073802f81aa00be036802f95de00be024802f87ca00be51e802f80aa00be510802f95c600be21b802f93fe00be062802f8a0200be54c802f821600be287802f808e00be2bb802f914a00be03a802f822e00be07c802f81ae00be492802f871600be1c3802f95c200be26a802f899600be01780338066095203ac00d00eb0f7403ac47d00eb021403ac54f00eb083403ac21900eb0bdc471406d95ca01b6256806d97ce01b62a8897e80b72bb402dcad500b7000402dc03100b7062402dcae500b7037402dc7e700b7009c02dc97900b701ac02dc0d100b71dd402dc32700b72b4402dcaef00b72b5c02dc4ad00b7016c036caed00db0004036c7e700db1dd4036cad700db0014036c00900db0344036caef00db00c4036c06b00db2b44036cae500db25e4036cad500db276c036c01300db28fc036c3bd00db018c036c64100db25dc036cae100db0a24036c80700db143c036ca8b00db2f9c036c5f300db000c036c1d100db1ca4036c3d300db1104036c15100db) (ReplayFast.packedGroup 6 0xb6001802d96f200b6004802d9eaa00b67b3802d958e00b61dc802d95da00b6287802d80aa00b65d5802d88da00b6012802d88f200b6568802d8d3e00b600b802d832a00b6447802d95aa00b6024802d86ae00b61a7802d819200b6455802d805a1bda024caed00930094024c01b00930ad4024c43512c100b66e3802d95b200b677a802d95da00b6287802d80aa00b640c802d95aa00b6013802d801a00b6402802d84b600b65c6802d95c600b673f802d822e00b61e0802c80632b64018c00300632bb4018c50f00630154018c81900630654018c8870063223c018cad500632b5c018c7eb006300c4024c1fb0093101c024c0c900930d5c024c4b900932a5c069403195b200c6001803195da00c6443803195aa00c65338031947a00c651f8031895a00c60378031888200c614f8031856a0bc2017c003005f224c017cdff005f3614017c029005f1f7c017cd3b005f11bc017c769005f1304017c0e9005f0b4c017c097005f2b74017cd97005f19ec017c673005f1d2c017cb79005f2b1c017caef005f2b5c017cda1005f010c017c0ef005f1994017cd0b005f34cc017cb99005f19e4017c209005f364c017c681005f33d4017ccf3005f0914017ce4b005f07c4017c27b005f3984017cd25018500b6001802d911e00b61b1802d840200b656a802d923600b6563802d95de00b63ed802d8fca00b6449802d9bfe00b63ef802d9b0a00b6289802d801600b60218d0a804b0afc001c003004b287c572401595da1afa001c00315a9004e26a844a800700b4001c01300070374001caed000728fc001c11900070004001c003002b015400ac025002b1cb400acb49002b2b9400ac189002b02ec00ac027002b206400acad1002b2a1c00ac02f002b2b6400ac01500632bbc018c4ad0063027c018c031009310fc024c2f100930ad4024c963009302045704031802600c608c8576802b00b400ac003002b009400ac01500632bb4018c00100632d24018c02f0063004c018c72d006302ec018cad100630464018c05500632b94018c819006328fc018ca3d00630ef4018c57700632294018c0a5006300c4024cae1009328bc024cb17009317f44a2403195b200c6543803196d200c61f8803185e200c6002806e805f2bb4017c001005f1cb4017c189005f0154017cae5005f004c017c0bb005f2b44017c047005f009c017c119005f28fc017c00d005f00e4017c577005f2294017c561005f153c017caef005f102c017c441005f0834017c219005f0bac017c2f7005f26c4017c117005f0ed4017caf1005f2dec0be4025805a009657680258126009600a802595c6009673f8025805e009668580259eaa009657280258006009608c802580aa009640c8025804a00c643380319b9200c643780319b4200c600980319b0a00c656c803190f600c606e803198be00c656b803191f200c632b8031898200c64d780319a6200c651f8031877a00c622080318b1a00c6074803185a600c60778031955600c66c980318cc200c633b8031964200c601480318e8200c6339803195f600c66cb80318cca00c633c80318d0200c60278031817200c65688031899a00c64528031815200c60658031807200c60028031804e00c651e80319e6e00c677a80318062012657080499ca6012603c804996d2012669d8049869e012626b80498066012607280499622012604880498d6201264428a988063004c018c57700630154018c01500630ef4018c03b006328bc018c3c100632c5c018c54f00630c2c018c7df006315cc018ca410ab9009602a802595da0096000802580b600960498025802600967b380258232009651e80259b0a009606e802595de00961dc802580720096236802595b200966e38025803e009643080259702009643280259dea009602c80258016009628f8a2e8007004c001ca6900070f6c001caed00070004001c01500070464001c02f00070ef4001c0550007000c012c7df004b007c012c079004b131c012c73b004b2b64012cae1004b0c9c012c79f004b2b94012c0a9004b20ec012ca37004b24f4012c835004b1104012c4d5004b2b5c012c069004b0a8c012c81f0521000e02a8003805a000e009800395da000e0498003802a000e08c8003947e000e01780039a16000e73f800395c6000e79b80039b0a000e014800381ba000e62f80039a76000e018800395ae000e6d08003800a000e47c80038cae000e2608003935e000e02980038cde000e3398003804a000e43d80038072000e06580039a62000e452800395de000e30680038b8e000e52580039b26000e28280038542000e330800381d2000e001804987520126169804981de01260e280498d0201263f18049809e0126590804980920176019805d9622017602e805f9566017e55a805f8bee017e797805f9dce017e354805f95ca017e009805f8072017e577805f90e6017e576805f8002017e02d805f8232017e05c805f95a2017e2a7805f8076017e77a8b6280bb2bb402ec01300bb046402ec8a500bb171c02ec05500bb000402ec00d00bb1cb402ecae500bb062402ec0bb00bb110402ec9ff00bb2b4402ec29f00bb153c02ec04700bb042c02ec20d00bb086402ec2f700bb0bac02ec0a711c501261a780498026012651f80498542012608c804995da01260ca8049914a01262bb804995ca)))) (q (q (ReplayFast.packedGroup 6 0x552017cad9005f2bb4017caef005f008c017cad5005f0c44017c73b005f0094017c3bd005f1c6c017c5db005f00b4017c30f005f0624017c027005f089c017cad1005f038c017c011005f0154017c00d005f08dc017c20d005f0864017c213005f08d4017c9b5005f281c017c1f5005f0144017c07f005f1134017c1370edd00b656c802d800200b6008802d804200b6395802d95de00b6193802d8b7e00b63b8802d860a00b6571802d863600b60ca802d838200b6220843c804b2b64012c00317d1008e00180239596008e01180258312009656c80258006009656a802580aa00960068025804e0096563802595da00960d5802597d2009624f802595de0096287802595a200965168025972200962ee802584a200961298025813600965d58025808e00962ed8025841a0096578802580a2019a011cad900472bb4011c02100472bbc011c0550047143c011c61d00470ef40754021802200862d2802180022bb200ec003003b2b9400ec46d003b2bbc563401195ca00460048011800600465bc801195da0046287801180aa0046010801195de00462368011803a004656a80119ece00460ca8011912600466ff80118fbe004669d8011911e00466c280119eaa00461dc80119dea0046008802395b2008e6e4802390f6008e01c80238882008e21b8023819e008e08280239162008e188802398be008e2c680238b4e008e0218d0a8023000c008cef500232de4008c02100233d9c008cf5500230ee4008caef002311b4008c01d00230e44008c4c100232b54008c02700232bb4008c50f00230654008c02500232b44008c893002337fc008c7df002334ec008c88f00233614008c02900230154008c46f002300f4008c2d30023025c008cadd0023365c008c02d002307cc008c3c1002324ec008c93d00231a84008cd310023004c008c51f00231764008c4d500230044011cd0b004703d4011c60d0047079c011cdc70047014c011c6750047364c011c4c3004719ec011c67900472c44011c3b300471964011c67300471a04011c67700470dbc011c04f00472c84011c99100473924011cb350047197c011c38f00473684011cd9f004726f4011c59b0047317c011c023005f04840b1402d95da00b6287802d80aa00b6012802d95a200b63ef802d8a9e00b6001802d95aa00b6010802d95de00b65bc802d84b600b6571802d95c200b6045802d9ca600b66c2802d8fbe00b669d802d803a00b61c8802d898200b6237802d807a00b6169802d812e00b656e802d9b2e00b673f802d9dea00b67b3802d9eaa00b61dc802d88da00b6576802d8a1e00b6012802d95a200b6449802d9bfe00b6447802d80aa00b6016802f839200be0e1802f800a00be3e0802f811e00be56b802f9b3e00be2d7802f8b1e00be261802f9a6600be0ed802f9a1600be0dd8248805b000c016cad5005b0084016caef005b2de4016c25b005b2b8c016cae1005b022c016ce7f005b2bb4016c50f005b0154016c819005b11b4016c01d005b0654016c88f005b0d5c016c03f005b258c016c02d005f342c017c02f0093371c024cbe9009300e4024c5bf0093084c024c1f5009311f4024c43b151100be570802f918200be0e3802f800600be5bc802f806200be62f802f95aa00be045802f9ca600be237802f9dea00be2e6802f9ece00be7aa802f8eba00be1dc802f95de00be449802f9bfe00be3ef802f9a7600be443802f9b0a00be01780498182012651e81fa8063054c56a402d8086000a010c003158d0076001801d803a00865778ac6803b009400ec479003b2b4400ec69f003b005c00ec01d0043006c010c00300432b54010cb790043009c010caed0043143c010c1950043223c010c7df00430154010c00d00432eac010cac7004300b4010cbe7004316fc010c039004307d4010c441004310dc010c48b0043153c010c0cf00430f1c010c47d00430a7c010c20d00430144010caf100432abc010c0fd0043142c010c021006900b6001802d96f200b6576802d8a1e00b602a802d804a00b623c802d803600b656a802d832a00b6443802d911e00b656c802d806200b61e9802d8b7a00b649b802d80b600b6002802d805a012651780498abe01265708049877601261f8804995c60126095804986ae012615a8049853e1102016c05b005b0124016caed005b00c4016c5bd005b0f4c016c025005b006c016c003005b2b54016c195005b221c016c88f005b14c4016c02d00bb28fc02ec0d900bb0ad402ec441053d016e012805b88f2016e001805b910e016e018805b87a6016e49b805b95b2016e56a805b95da016e287805b95a2016e3ef805b80aa016e56b805b8fd6016e5c5805b943a016e02d805d8a4e017613d854e80b72b6402dc00300b72b5402dcad700b7172c02dc1d300b72de402dcaed00b7143c02dc05500b7206402dc7db00b71f9402dc88700b728bc02dc55f00b72b8402dc3bb00b70fc402dcae300b7022c02dc4b900b726b402dc39d00b71e043774049804a01265768049803601262a6844080632bb4018c0250063006c018c031009315342204031804a00c600d8031801200c656c80318062012600280498092016e001805b958e016e4f9805b8a6200b2024c00300932bb4024c1950093223c024cad5009328fc024c4ad00931104024c45106ad00b6002802d95b2) (q (ReplayFast.packedGroup 6 0x2c003cb11000f130c003c007005b19d4016c11300c9004e02a80138782004e009893c80430064010cad50043008c010c46f00430044010cad700432184010c7eb00432bb4010c00100431cac010c4ad00431874010c23100430054010c0770043317c010c0e900430084016c143005b00b4017c5cb005f1c84017c1dd005f215c017cf67005f2b5c017c011005f000c017cd85005f2b54017c28b005f299c017c057005f1dfc2e0402d95da00b6010802d828600b6011802d95ae00b6430802d802200b6001802d800200b6395802d846200b662f802d804a00b656a802d803200b6256802d80ee00b630e802d9b8e00b600a802d8fd600b60ca802d9ece00b6287802d812600b62d7802d9b3e00b677a802d9b0a00b602a802d954600b6220802d947a00b600f802d943a00b6533802d9a7600b658f802d823600b6037802d809a00b6147802d850a00b60ff859680432bb4010c01900431874010c02300432b5c010cad500432184010c01100430004010c72b00431fac010c109143900665768019877a00660118019805a006656b80199156006643080198022006600080198e5600660ee8019804a006602a80198a1e00665d5801995aa00660798019880e00663a280198e8e00664a080198fd600660108019894600665688019808e00660138019801a006606880198fa6006652c801984a6006603e8019805e00661ed8019841a006617c801985da00662f180199382006600c8af0805b2bb4016c441005b008c016c021005b2b54016c027005b0ef4016caed005b10d4016c50f005b0154016c819005b128c016cad1005b041c016c02d00670f04019c061006715e4019c195006700d4019c0d50067065c067402d8d7e00b6571802d877a00b6251802d95a200b601884e880430624010c021005b1734016c011005b000c016c69d005b0ef4016cad5005b0094016c023005b066c016cbc9005b37fc016c861005b2b5c016c009005b23e4016cf55005b2bb4016c25b005b007c016c095005b010c016c50f005b3d9c016cae3005b39fc016cd3b005b317c016c75d005b0ee4016c09d005b0c44016c22b005b00cc016c71b005b00b421b4033804600ce43080339b4200ce6c28033805200ce23780338ed200ce2608033804a00ce685803380a600ce33780338ce600ce4d7803381d200ce169803395ae00ce07780339a6600ce5cc80339b2600ce3308033875200ce3408033809e00ce3f18033964200ce1de8033894600ce77a8033803a00ce02a8033909600ce42380339b8e00ce6928033805600ce07a803383ea00ce33a80338782293a016c023005b0044016c003005b2f24016c861005b2b5c016c005005b2b54016c189005b0ef4016c021005b0094016c009005b2bb4016c25b005b2b8c016c09d005b0d3c016cf55005b3d9c016c3b9005b1734016c75d005b0154016c50f005b2064016c69d005b0254016cc5f005b010c016c01f005b3684016c19b005b37fc016c191005b0604016c4a3005b1d1c016c033005b0f6c016c591005b2a24016c073005b258c016c02d014100ce001803395aa00ce01280338e8a00ce0c48033804200ce0118033802200ce5e4803390c200ce56b8033801200ce7aa80339ece00ce1dc80338b9a00ce3ae8033808600ce68580338d3a00ce1de803395da00ce04a803398be00ce12d80339cfe00ce57180338a1e00ce00f80339b4200ce0cd8033801e00ce0b680339bfe00ce0c88033830200ce25180339dea00ce00e80339b0a00ce02a803394ba00ce081803380b200ce05080338a8a00b62988b4c804b000c5654023804a008e011802d8c3a2b62012c003004b2bbc56340238006008e011802595de2b1a011c00300472b2c011c00300472b1c011cef500472b64011cdc90047008c012cad5004b0d54012c311004b089c012cad1004b0094016c3bd005b00b4019c03900670154019c04700673614019c029006721ec019cd3b00670114019cd97006719ec019c0270067317c019c22b00670074019c00d00671734019caed0067024c019c5bf0067143c019c6bf006700bc019c67300673d9c019c04b00672eac019cae3006739fc019c219006700ec019cf5500671104019c9c100670144019cae100672064019c75d00671634019c03700670f14019c76900670104019c3db00671304019c2d300672a24019c09700670fc4019cd3100670014019c60d00672b5c019cd9f0067364c019c58f00671994019c661006700cc01ec679007b19dc01ecb11007b1a0401ecb21007b013c4e64039841a00e6576802f80aa174a016c023005b0094016cad5005b089c016caed005b0624016c021005b2bbc016cad1005b2b64016c003005b0154016cacb005b1784016c48b005b03342a7402595da009635f802580060096563802595c6009656a80258e760096012802d877a00b638d802d8bb600b6576802d95b200b6577802d8b7e00b6017802d8d1e00b6509802d8a1e00b6576802d95b200b6577802d800600b6220802d865200b656a802d804600b6188802d8e7600b6012802d877a00b638d802d8bb600b60168039831200e60138039886a00e62df8039844e00e6568803981c600e602a8039801a00e6565803997ae00e60288039810e00e60cb8039810600e60a3803988fa00e64c08039826e00e614f803981b6) (ReplayFast.packedGroup 4 0xac002c013000b2b84002c08b000b03a4002c2d3000b03bc002cd33000b2e64002cd93000b394c002ce7f000b2224002c2cf000b0624002c055000b2064002c005000f0044003c0a5000f0fc4003c2a1000f0ad4003c8c1000f1404003ce4b000f049c003ce61000f018c003c76f000f2574003c2fd000f1bbc003c057000f22dc003cd25000f1c9c003c41304c1000601280018006000602a800195aa000657680018a1e000640c80018356000656880018046000600f80018032000601380018002001e62f800784b6001e1aa800795c6001e0188007945e001e1e08007962e001e28f80078bb2001e090800782c20492000c0030003371c000caed0003024c000cd85000300a4000c02300030004003c011000f1cac003c861000f3684003c741000f19cc003c46f000f1da4003c4c1000f0094003c01f000f34ec003c26d000f342c003c053000f19e4003c681000f013c003c9af000f003c003c021000f23e4003c055000f143c003c819000f05b4003c009000f3d54003cac7000f3d9c003c3b9000f06ac003cef5000f0074003c0e9000f00ac003c2d3000f03bc003cd33000f2e64003cd93000f1984003c677000f2c84003ce4d000f2644003c013000f2b84003c25b000f2b8c003ce7f000f1514003c031000f2d8c003c111000f))) (q (ReplayFast.packedGroup 3 0x1662f80059a160016074800580560016009800595c20016002800787a6001e220800784ae001e69280078b4e001e00d800788f2001e34f800782a2001e00b80079386001e596810c800b000c002cad5000b371c002caed000b024c002cd85000b008c002c46f000b1da4002c4c1000b0094002c01f000b34ec002c001000b08c4002c027000b0084002c1ab000b2b44002c4ad000b17bc002cd0b000b014c002c679000b1a04002c029000b26bc002cadd000b365c002c3ab000b19cc002c04f000b0054002cae3000b143c002c01d000b0024002cf55000b2b1c002cf67000b0ee4002c8f9000b3bd4002cc5f000b) (q (ReplayFast.packedGroup 2 0x656a8001804a000601380018046000623780019dea000600e8001802200066c2800180aa000600680019b8e00060048001958e000657680018356000600f80019eaa00067b38001895a000604980018a1e000656880019a7600061dc80019756000647c8001800200160c48005846200162f78005808e) (ReplayFast.packedGroup 1 0x572800180060006000840e800709cc001cadb00032b94000c00300030004002caef158d000600c80018c3a000601080018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1200000100000000110002000000000100020000200000001110200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1200000100000000110002000000000100020000200000001110200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1200000100000000110002000000000100020000200000001110200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 52, 56, 60, 93, 113, 128, 169, 184, 188, 224, 249, 252] 0x1200000100000000110002000000000100020000200000001110200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 46 ≠ false
    have hv : Q7.OrbitH7.ext p d 46 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)

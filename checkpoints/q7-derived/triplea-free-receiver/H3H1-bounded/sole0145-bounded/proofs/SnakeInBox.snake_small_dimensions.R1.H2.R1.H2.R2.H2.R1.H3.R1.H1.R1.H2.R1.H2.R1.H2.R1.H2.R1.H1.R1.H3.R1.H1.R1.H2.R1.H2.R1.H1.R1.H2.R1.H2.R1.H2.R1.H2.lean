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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x56e5e6815b979e056e5e2815b978e056e5db815b9746056e5ce815b960e2e7a00ac01502b7097c0adc26302b7008c0adc26102b709740adcc8f02b704440adcc6f02b732340adcc7902b731dc0adcbf702b730240adcc1902b730a40adcc3f02b731640adcc3902b730ec0adcc2f02b730c40adcc2702b7305c0adcc0702b72fd40adcbed02b72fbc0adc15b04cb1bac56941118046044612d811183e6044612f811184c6044612e811184c2044601481118222099612c8265987a09965e6826598ae09965f1826598e209965fb826598a6099660482659872099660c8c288047008c132c2611855008e011826584ba306a011c2630047008c605426384be098e1318bfa84bf097c132c1f317c9097e12d825f84be2f4a12dc1ef04b7096c5dc41ef976207be0f78bb284b3096462f4015802a0996130826584ba0996011826584c609960f9826584be0996639826598ea099662f82658052099662b82658222099661e82659856099660d8265981609965fd826597ca09965e88259978a09665898bc68223317c088cc2f02232c9c618402998be00a662280299656311a00ac029002b098c00ac023002b098400ac25d002b07cc00ac25b002b316c00acc5d002b311400acc47002b044400acbe5002b2fec00acc0b002b306c00acc2b002b30f400acc3f002b30bc00acc29002b306400acc09002b2fdc00acbe3002b005412ccbb904b32f3412cc117178900565d88015802a2eca088c25f0223096c088cbd102232f4c088cbc702232ee4088c111176500a612c802984c200a612e8029804600a6131802983e600a612f802984b600a612b8029988200a66218029985e00a66158029983600a6605802997f200a65fd802997da00a65f2802997a200a65e98029978a00a65dd8029805209965ce8ba284c707cc131c26317cd07ce5ed81f383e62f7212cc26104b309646164261983e09860018c2084b3097412cc25918390976607825d83ee304212cc02304b30964606402384ce008e131802397fa008e5ff802397da008e5f3802397b6008e0118bdc84b3096412ec2671801096612e825984b22faa12ec26104bb09745ec426184ca09861308bc284cb09ac132c265175d09ae7c3826b9f0a2e6a133c25904cf098c5f4425984ba096612c8bd684bb098412ec25d17810986132826184c22eb2132cf8504cb3e0c5cc426384b2098e12f8bd484b3097412cc259177d0976130825d84ba2eaa130cf8304c33e045cb425f84b2097e12d8bbc84b3097412cc259175109767c0825d9efe2e5212dc25904b7095c5d342599efe09667be8b9284af3df412bcf7b172109567a1825595ce3cfa005c00b1c49093e0058e22848f002c71042438016387a11fce1d00172b7470c40098012002e5b0800a8477002411dcb5f0015001e004800796ba002a002c005000f2d6c0034237800a08de5ac8006845b0014116cb57000d087e004821f966e002a001c00500072c9400340018002000e58f800284230004108cb1d0005081600082059636000a0fbc00103ef2c6400141f3800207ce58a800283df00040f7cb0f000507ae57481eb95be2bea0f4cae703d32b7457c41e595be07965748af683c72b740f1cae715e907864fc800a83b727dc00541d993ea002a0ebc9f3001507164f7800a837f27b400541bd93d6002a0d8c9e9001506b64f3800a835326fc00541a7937a002a0d2c9bb0015068e4dc800a834326c4005419f935e002a0cec9ab0015066e4d3800a8333002c0ccc99d0011063e005818f932e00220c6c989000d062e4c38006830f260c003418592fe001a0c1c97b000d05f64af800682f72574003417992b6001a0bbc959000d05d64a9800682e725440034171929a001a0b7c949000d05b64a3800682d7251400341699282001a0b3c93f000d059649d800682c7001c0b1c9330009057e003815f925e00120aec91500050556393800a829f1c94005414b8e46002a0a3c7210015051638d800a82871a3c00341418d1a001a09ec68b000d04e63438006826f1a0400341358cbe000a097c6410005048631d8002823318dc00141118c66000a086c4f500110416279800881df13bc00440ed89d60022070c4e900110376263800881b3130c00440d3897e0022067c4bd0011033625c8008819712dc00440c9895e0022063c4ab0011031600480c5894e002a061c0090187129400540c18012030624f800a817f002405fc49d001502ee2188004817310bc00240b7885a001205ac42b000902ce21480048163109c00240af87fa0012056c3fb000902ae1fc800481530fdc00240a787ea0012052c3f30009028e1f8800481430fbc002409f87c6001204ac005012b0f64003408b800a022e1eb8006810b0014042c3d5000d020e002808387a6001a040c3ad000101fe1d2800080fb098c000407b84be000203cc25d000101de0d4800880eb069c0044073834a002202bc1a30011014e0d0800880a3067c004404f833a0022026c19b0011012e0bd8000809305e4000404782ee0002022c0cf0009010e065800480830324002403d818e001201dc0c5000900ce0608004806302fc002402f816e0002015c0b50001009e0588000804b0004012c0ad0005008e03b8000803f01d4000401d80e6000200dc0510001005602780008027012c000400f80860002006c0410001) (q (ReplayFast.packedGroup 6 0xb7414ac7f7052b0a5456c440992e60fea203c129080f2c0c09642dd85ba2b5a201c86f0807219c201cad708072b64201c29505b90c161828ad8837706ec124440195de10065638401949a10064378ac087fb2b4c1fec70307fb2da438043fb93b22a121fcc51304910fde56983f78e060fde5b8870687eb0c441a642db85b62b5a1f9ca1f07e728840f543f18d920fc63698af287df2b4c1f7c3b707df07941f7c6cf0e050dce3ad837287db2bb41f6c56d0bd509fe13f83ed8fbe0d121f5cad107d719ac1f4c8a70c490f9e576843687cb2b5c1f2c33105b10f8e13983e38a1e156a1f0c3bf0ac50f7e13983df8a1e09221eec97307bb109457042d985b22b5a01cc03915a10f661ec8ec287b70f64762423b84763c4a1eccebd07b308dc75f423b9e1a08ee11d8f0e871f1eac1c743d795da10da0bacad702eb21840bac7eb02eb1b640bac3b702eb05d41ebc173107d0e761ce8ed687ab0e7476c43d39dca0f4e2368ee687a33cb41e8c5331e5d0f3e2ad83cf8abe0f3e06383be82df2b4c0b7c6fd02df1c040b7c16f079f04dc0f243cd886e2bb21e5caed086d0ea61b283a9949a0ea61d48aee878b001c25a43bf8a4e0efe28f81e88773216456c43b78d2e0ede35581e485c30b8456b43b393220ece57683b388a62b8a1d6c56d05690ea611b83a8872f2bbc1cbc60f072f0e5c1d6c52703d10a7e2cc829e829b1b6c0a6c14d15b10eae56d83ab8e26225a1d4c46107fd0e9e2b283a79676157a1c3c38715c10e9620a83a58812078a1d1c41b15c10e8620883a1880a078a1cfcadb073f2b1c1cfc86f11390a5e56c829795ae0a5e3fd829683cf1da40f3c1e715ad0e76768839d800a3b4a1a3c7b3068d0e6e18c834c87332b6c1ccc193068903860708399820a0942076c0ed0733043412843978c1e0e5e0778612872b26341cac98f03c90e4655f8aee871f1e9c0f5438d811e2b421c5ca8907172e24542438980620e261bd809e86fb001c1beca0306f9036606c81e8870719ac480437f92d60dfe4b181e480c7018c1bfc64f15a10df645989b286f704441bdc0a906f702c40f1437996a604421bac56306eb2d542ae417782ee07921b9c76703d50dbe4e5836f93aa07aa1b6c30d06db0c9c149436b8a1e0dae137855a86d318b4568436787922b921b2ca5706cb293c1b2cad706cb16545774197832e2b921b0c44706c3110c1b0cad306c319c4571435f80be0d66072812686af1cfc1abc72f03d5073e0e7824886a717041a9ca9515dd0d46128834f84260d3e10d81e88693185457743478f720d1e10b834783d60d1e11d81e8866f184c5774335912e2b6a197cf791f11097e12f8e9c865b097c74d432184be3a62108c2111ac10c761088d5e862f08446ae43158422356a187c2111ab1005600a8cf0822b045466e430b822a336a17fc11519b10bf608a8cd6840b081465b42fb840a32d217cc20519650bde1028cb08047008c65242f58046328a0adc15b190d0bc60ad8c8482b3056462842ef82b2313a074c0e918690b8e0748c3284c3098461242df84c2308a12ec25d18290b5e12e8c1282af055c6024097812e2fca16ac09717e107ce0f98be085a707cc5ef41ef83de2eda168c1ef1769095e12b8ba48597095c5d142c99ef62e3a15bcae914890aa657385cc85372b9c2cb429995ba0da214bcae705350a4e44e8ada807f00fc568429185be2b5a13ec3c104fb143c13ec2730ab509c63ae82718eda07aa135c52504d714b40f4425f9d26097e0008e948423354c108c2111aa904462488ae48047056c011cc8b0047008c088425b8212096e085825b95ae096e0f1825b8d6e096e11681e482b705640adc25b02b5008e12d8023804631620acc0e902b3056461b425b82b2096e12f8c3a81d330bc074cc3101c7038c074cad301d31aa4074c0e915a1056e62a815b98d6056e636815b8052313a0acc15902b70984613415982b2056e12e8c1682b3055c0acc25b180d055e04b815782b62fd204bcbed012f2fbc049c09701272b4c049c66d0127024c5684015822a005600a8cde822b334408ac21f19a5005600a81158046045612f8115999a045665d811584ce04560ab811598de045662b811598b2045662281159872045608a8c2e82af08140abc01502af056c0abc25b02af09740abc25f02af09840abcccd02af099c0abcccf02af32dc0abc26302af328c0abcc8902af05640abcbf502af301c0abc15704d7305c135cc271875099e65e82679976099e5988c5e84c732f4131ccbb04c73244131cb351925055e0ad815784b6055e12e815784c2055e65e81579976055e64481579916055e63b815798f2055e635815798aa055e0ac815797ea055e6038157982e055e6138157986e055e61781579862055e0ab82638dc62b4a0accc7902b331dc0acccbd02b332ec0accbed02b32fbc0acc15904c71b945694015840a005600a8cb8840b32ac102c2051959005600a826384be098e0118263994e098e65482639922098e649826384c6099e61c826798b2099e08882679912099663b8265966631e2088c11118dd098e64982639922098e6178263965230c2011c25f0047008c61f425f84be098e1308c2884bf097c131c25d1831097e12d825f84c6302200ac15b0029096e0ad825b84be2fda0adc15b04b707cc5f1415b84b6056e0f7815b84ae) (ReplayFast.packedGroup 6 0x2b4a2e5c6fd15a517263828ad28b8718ac5684035806a2b422e0c1f70cf916de4688ae08b6b235457045b3919e2b820d2c1d703490d1e11183468b630a1c2d8c7fb15ad053e56c814f8296053e0a7885a8b5f071c12445a7849a169e12485a78436169e10985a7819207a22d0c3bb0ab5167e07c859f81ae04b2278c90115c5104e072841380c2049a1a9c41306a70d4c56c44eb81ee13ae08381e2845b08b44a541a5834a13aa0c2c6fd030b10740c2c165030b0614278459995ca110a2cbc7ab0b2f28043e741ef83de2f2a26dc4db1ad1165626d8d6a8b1b36e46de45899b7236fa2c1cde11bc915ee6f08de686270c4c6fa4579862637da2b8c4db1ad915be26d8d6e8ad736e46e045699b72370a2b0cdb91b89155e6f08de88aa337846f5454f9bc237b22a5c3131bf115161898dfa89b3136475c454389b23aea225c44b1dc114fe2258ee289a3134478544cf899e3c6a263c4c71e4514ee26d8d708a730c4c6fe44c5898a3d92011c02319dd129e2538f4a895312a47a94015802a34220e1c1af0387070c0f440a1815e0286050812c8a6f2bb429bc5bf0a6f143c2f5406b80d201ae03588ce8a6b15dc29ac56d150914ce15a8533875a14ce2bb8a848a5b038c296c6a50a5b049c296c05f15a114ae3a1852b8e7614ae568852b811e073a292c74315a105c6577817182e214960b98abe8a3b1d5c28ec73903d510862108ae48a37276c28bc7e70f311456546851590562b5a283c2c115ad141607185058d36099e13382b48a032a34280ca4d15dd13de1b984f783d613de399879c89eb0c6457744f381d6078a278c14103c913be4ed84ef93ca156a0bfc17f09df04b4277c047069913b63cc84ed8f4213b64e584eb829607aa274ca790f3113960eb81ea89c32bbc242c5bf15b10df62fa837d95de0df612c848486370eb418dc051057107ce06b81f285eb1b3c17ac6d903c90b2e3a4837c84c70a241314267838e2b42131c1b30575096618d825990fa2b5a12bc74104af1cec15a42058b7a184a0f9c1b303e70a3c15f411b86e6210208ac2b5022b0aec08ac0d7022b0c0c08ac0e715dd025e1028c66802b0054011c1150047095c011c159004703a4011c26100470974011c1570047025c011c1f3004707bc011cbcb00472f14011c0230237332408dccbb02370bbc08dc11b1889095e12b825982b609660118259999209661338c6684af008c12bcccb04af0bec12bccc904af098c64f4205840a095e014825785de31a2102c259040b07bc102cbcb040b07cc102c097040b055c102c25d040b0984102c0e9040b00a462541ef83de081612b8205859208165c68205971608161658205973a08165808b9e80470814011c02305eb0bc417acc7905eb31dc17ac2f509c33244270cb331925136e6b184db84ea3592189c4db06272b64189c4e106272b6c189cdf106270c4c6f744db89b6139657784e59be2139643d8dee89c337c4270c42d1bdd136e6f884db863e37ba26cceb309b308b475a444b95ca112e26c844b95a6112e76e844a89b33b741d944d19e0a13460038f06899f3c5c267c4931e29131e78e84c780123c7a262c4c5098f2b64263caed098f3d84263c3531ebd13167b084c588263d7a253c4a715d9130e0f484c3877e130e266855c82f32a1c0bcc17911a513061df8348887b156c21ec251087b157c21ec0c9087b06cc21e44bf8176078a25ec365097b293419b44bb9c4e12ee4548e28897338ec25cce3d0973231c25cc8bb15e512de07d84b782022bc2259c30305b909fe13f84b2896b1cec3cc44b38fbe2b6a258c83f15ad12ae56c84ab90c212aa257c6e5095f1b9c23644ad9ee23dca255c7eb077112a67a684a986ca3d3a253cf45094f15dc7a344a58fd60772183c30715b1128e52a8ad689430ad4250c2bd094315d4250c28503c5127e137849f8372094224ec2730937143c12844998abe1266065855a84a7094c24ccb1704a1125e67984978ed233d224ac76515e510e621c825089271394249c9e315c112465718491920a12465c08902891f106c247c069024d12363128ad0890b0d94240448383e6025a240cac115dd11e67138479916a38a223bc8a715a111ce239846c848b2bb42234239848a08e611c855e88eb092c23acb4104a509d613a84758fd22b6a13cc27908eb143c126447395c611ce5b5890a88e31ee4238c21d15b111b64828ae288a72af4577442f95de10be23d842f8bba185a216c42f085911465768436889f1cf4227c64d0f3111162af84458ab61116077843d819607a221ccb0b04990c0e433830390de0c0e56c830385022b5a073c45901cf11840f140d58326035606a80e78742039e0738303820e04a209fc0d7057104ee09d813f827e078a0eecad703bb2184420404595b201161818045808a0c1a0eac1dd03ab07540f440e7880e039e09380e79642039a219c281057510c646e843191ce2bca217c327085f21a456c4331888e2b9218fc31f06630cc4217cadb085b21c456b40d581ee035606a8130885722dc215c8bf07e110a60a48429829a078a213c8671135109656884258c5e10965b3862683e307c40f4441d8e0e2b4a20bc653082f25c4363441581aa039e07381e28827104c20ac5cb15dd104e54a841395da104e2e48ad8881f276c207c365151910361b2840d8b022a3214acad7052b))) (q (ReplayFast.packedGroup 6 0x39433fc1c7057919f636e867d8da2079233dc05b15e119e63cf867996ca1e6a33bcad90cef0a2433bc213060d19d612a831486ab389c1aac3551c510876692821d843a348a339c9e10c4519b60728ad0892b1d7c24a41dd95ae077656c81dd830607763f581dd834a0772319ca870c67069c319cae10c6718cc336cb810bc919961df866584d61002331c7b90cc71ecc0f5466184e60d3232fc69b0b95100e5778403863e183a14ac2950807100c32ec31f15dd196e018865b815e078a32cc3430669195e569865785ea1072327cad30c9f0bd41fb44e389c6193e1e0836a871b1a741c6c6a1071b0e3456941f1878212620efce6b03bf39a40efc64503bf237c579411399ea044e0ef8cf2821f044c087c10f03c5079e0f381f08c97087c1f943c987820f22323c9e10c8f188c27746459cd619164758e6881bb0b7406ec0dd05c1013602681f08c872b94321c7130c872b4c2234177828e0da209cc13902ed18fe52684b087930f2431fc3bb0c7f18fc571415d82ba2bca320c05701b1165604985948c7f2b8431fc64b0c7b229c2d9463b94aa079231bc9c90c6d18e614182bc8c6f274c0f5463585060aea319cae10c672724319ca870c67069c2db4631947a18c64e98631914a174a317c4c90c5f134c0f4462d8bae2b5a315c9fd03d518a6797862987e63cb21f4c3e915a1189e0f586278fe6189e3d385f48c4b25c41fd462387822b821f4c64b07d117664ca85d88c4302bc170435b86b60f1230fc8c30c3f22e4579461d9392186e5298a8883072b640c1c3530307175c0c145d9932607922bccae50af32b4c223446f95b211be1a385f488d311a4237c46f15e115c672685719c9215c62b885799cc215e672e85799cee15e673985798aa215e62a785799d4e15e675285798af217662b085d99df208ea2ebc8610baf21bc270420b841607a2125c09304971f2c12545cf8b76173e2e2859d95de16764338ad88b2b1f2c124458d90e6163643184e083071fac2fa416589e205962eb816582ca060e0c181e4837b17a40dec1bd09e116267168e3e85ab38b4722424385aa090a11fc2d5047d120e6c5848287b7362c1ed415782ae35e22c1cd0f1a5115ee6878d2e85fb339c67c41ef99ce33fa0acc15905f903a60f780e885df07bc177409783de025a262c1ef09890cbe0f7832e84bb07bc12e453d94c6291a19ec33d0bb10dc619e859c853b0cf41b840718a7a01c20adc5cf0539054e2e78152812f025c0ad44c5812e3202177c2ef09890cbe1978c7c84bb097463e40e981d231f2262c0e919050c562628f6a84ab3ccc12a423b84763caa189c315062515e618a8eee84bf39f412f45579cfa155a2b8ce7b0aad15be7288e648a973944733400b801638da268c54b1c6d0c3e268830e8a77134429d44cf899e14ea2b5cd831b350f666c18d9c842334e410842fb9a720f6200ac0151a410be600a8d1e85e30bc417d415b82b60be2197c32f18c503a60748c6284bb03a412e45699ede3dca164cb9f05910c5e5cf831686270c4c778456186263baa074c0e91895025e0748096865f03a419744c59eb6131212acf3b04a908ee77e823a862b3aac18a425f9d22097a2abce8f04bd0cb6746832c8aa33a2c19643219d120c822a7ce870641002e70b800a8a973854005424f9c26093a2a2ce11049d091e70782468a87383412342439c16090a29fce09048508fe702823e861f377c187453b9bba0c3a171cddb05c514e66ec82e285bf375c16f44db9baa0b7a16bcdd305ad13666e882d685ab373416a44d19b6e1582267cdb50ac1131e6d98568895336c42b444a79b5a15aa241cdab0b11112e6d4858887b736942c642119a9e08421eccd5104210b4e6a682d287ab352c16942d19a920b421cecd4705a109866a1826082af34fc0ab430b998e0c2a17fccc505fd0bf666082fc85f7328417d42f9993e0bea17bcc9b05f1056664b82f6812f056404b42ef85de025a12ecc6504bb0974624432f84ba31320f7c1ef09050c767bb832e85932e2c1644317971a0b2212ac4a904ab0954253423b898e08ee267823b84760c5e78184d0862b0c5429f43138626112a18ac31507a90c4e189839c862b0c54767431386263b3218ac31507b50c4e18983d8862b3ac42a143139d5e1362187c54f0a710b8e2a8854485bf155c2a542d78af615e216ac58306250846108853a85a70c742b742d1862e15c2130c3150b29055e18784da81d3055c074425d84ba0b8a0abc15704c1097616882de82af055c12e42d185ae0b4660182d185aa0b465e482d285930b44164c2c91741186632986198caa186607181268c2f15dc57643d787ae2b92282c69d0a0914b634e852c8c2b111c5764427884e2b6a201c42d0805026604980988c27227456d4611886e2b92068c00301a113e600484f886130c2456c41ab843e06aa307c60f15dd183642e8ad88c0f226c56d4601913e2b6a2ffc85515b117f642b8ad8870b0e1457045fb95762bba2fbc70315a500de01b8ad08beb216c56c45ef90862b5a2f6c84115ad17ae37f8ad285370d9414d45e992122b8a2f3c90315c5096e07c825a8bcb234c57043ff846e0ffa2f1c61115dd0c061808ad88bb7185c57745d7920e2b8a2eac8d915c1174e00389b283ef189c56840bd83ee02f21a5c34b15b50d161a28ada8ba317ac57645cd8e02) (q (ReplayFast.packedGroup 6 0x118408847c3886212423e0c0e702211efe14287bf81ce0e5a3c2c0e30f0b072c3c2c81305691c3e4f0870f92e22a1237fc70115a1195656c85a990c216a643385a995ae16a62c08aee8a1314242d4c4d30ab515c60718571839615c640982bc89670fe4259c24d0967013c3944385872a173206cc05301b1065e0cb838595c20e16572838588360e161e0838582220e1621b838588820e161c284b380ce12ce02d84b38ae212ce2d484b3825a12ce06b84b383c612ce07384b3814e12ce2598aee8b5321bc2d4c5d70b5321842d4caef0b532b642d4c46b0b53119c2d4c0e70b5301142d4c20d0e1d15c65728571888215c621b857189d615c62b8837a870b065c1c2c3850b5302942d4c1e30b53035c0934571808615c601e857195ae15c62eb857190c20c12286c50d0b410cbe249832f8b522a1212dc0e304b714b412dc69d04b7049c12dc0630f3101b6036825a84231bfc108c7850ae1005600a821085f7005417d40e980da03a2177c06d05dd0c2e036832e84bb01b412e41ef8caa07ba04bc0970615131603684c486271e1418942fd8caa0bf211dc6ff047515863c285608f7b195467547bb8caa33b2011c0231a0d1d2e3a1874a8f731d0c28d47298e52156a3dacaed0f6b13ec3dac5cf0ba11ece07187b38d4a0ad21b6c31f06db2bbc1b6c86f06db219c1b6cad706db0db456c47b195da1ec622887b18882078a39bcae10e6f229c39b47af84921ebe12887af803e1ebe03c8af08f57018c3d5c05f0f351ea656987a985ea17da3d3c9250f4f24a42ad47a586ca1e9652683488f43238c3d0c8db15e519ee023867a8bf71f9c450410595de041652685fa81b3041406c47958ada0aea3c9c3bf0ed51e3e352878f8e8620822e9ca0b0ba51e363b5878d85f20efa3c5c0930f1719c4124435d8a4e0d762668562841f0d74107c8a915c1082e107820a8f0f39ac3c3c8e91cd10d6e576835b8b520d6e264835b86b617422d8caef0b63183c2d8c5e30b6303341adc5bb03d10be626a835a85e30d94544428d914608b2132c28d04cb16c456c40158046005617c80159a16005600a826599e6099659c8cf4812f01b404bc09704cb324c132cc9104cb099417847059cfe1c163828e808f0b3b1c3c2c4211d911bfe79386ff8a223c92011c0230cab338432ac1cb19c501b65e3806d80da195657086558caa2f12036cbc700db01b45e240159a0a0052178c4c505e10d561aa86ff8dfe2b82384c21d0e131c2456c4777850a1dda087cc45021f043c623478395da1e0e1a985d08a23144457647819c4e1e061ae8e288eef03dc16e45ab8b562a123bac1270eeb04c43bac0a30eeb010c0f144c189822bba31cc1b30c711bf624c86fd8dfa157a3b9c55f0ee7147c21e47718cc609423b7c4dd0edb0f042ad476b8abe1dae5a78562828317f40a0c1410be91d8e09e876382860ee23b0c21f077d1d762d8875d8fd60af23acc3dd024d1d46546875197062a2a377c79f0ddf1e64377c3730ddf018c377c6ef15ad0df61a9837c8e97072c15a474783660af23a0c61515c9096618f82588e6f19342d9473587ba0442399c13d06d113f62ae84fd8abe13f626484fc8e5b0724395c1b3077d04de2e58137826e1732394c4990e53157c394c4d30df91c9e04885ae8e4b2b4c392c6690e4b1a942e547239166174a31ac1b30c691c7e569871f8cd61c7a390c2550e433cbc390c64b1e591c7e34785ca8e3b0e24094464b8c9609aa38dc21b060d109620384248e3338f438ccb4b1c750d8e713836386c638a2387c21915e11c3606b870d857a1c36021812c8dbb039436ec1c7056919b6031866d8c9a19b6336812684b7131412dcc7904b731dc12dc6dd04b51c2e63c870b8db631da384cd250e130d1c691429f85ca0a7a084cc4502130424623425b98be096e177825b84b63112383c05b0e0f040c09447059cd61c165a88e6885972744165425b98be096e177825b898a096e623825b98ee096e0a6825a8e0705ac246470183820ad237fce270dff22b471446b183720ad20d1c1a308a5189e3138ad88347068c1c843779c7a0dde1bb8e3a84b71ac412d40cb81961bf608281e884e309c416d46fb83c61bee14582b88df30c4457746f781f2078a33dc0670cf51496031852580c2149629287988deb024c2e546ef89d604c2376c4eb02591bae27580dc8dd307240f446d78dba1b5a09fc285027d1b8613886e18012079a13dcadb04f709ec1a546df8e9a2b4236bc4290daf1b4436bc23703c91b565298a8c8d9b22ac11646cb8e7a1b2e33682568d7b064c57246b987fa2b4235ac10b03c513f627e81e88d672b4c359c0e30d670394359c5cb0d6719a456846ad87ba1ab620d86ad8d422a1a354c42906091a8e1b986a394a617b2350c9e115c1096612c8aee8bff1dc42ff417795a205de453817782ee0faa34cc3730cf11a463268ae08d1f1a54347c6a703c91a3605382dc86b319e41acc79b06b32b441acc06306b104e60c381388d173b94345cee70d171174345c46503c517fe3b781ea8673229c278429f80f20a7e039829f86660a7e14b829f853e0ce2143c2870bff0a042ff4689850e1a2614083b88d0f1a945684685825a1a16340868588122b82341c0930d0719ac341c3f915c514a656d852984e60d12290c5290a4314840f44681825a1a0658881308cff) (ReplayFast.packedGroup 6 0x205c0a5c8150297203c0a5c6e50297190c0a5cad9029716fc0a5caef0297052c0d2c391034b0694212c139084b061c212c963084b0f74212c4b1084b0794212c4eb084b04f4212414b9492052e526814b83d6052e56b814b8296138635b85bc834b28f40d2c817034b20540d2c80f034b185c0d2c63b034b12040d2c4e1034b069435bc0630d6f11dc3ce464384ea190e17a8643846e190e4b1864383c6190e3ef86438c76190e52a864394a2190e56b86438cc6190e0f586438b7a190e21c864380c605da31dc0d70c772a1c31dc41f0c7704b431dc59f0c7703dc25845ff8b7a17fe09885c78bfe2b5a2dec6150b7b03ac2dec0d70b7b13ac2dec3a10251033e2de80cf8b8e167202bc0cf00af015c0f44615824e1856098861581ee0e8223bc06308ef017c23bc477091917fe35b84b08a532bb4294c7130a532b94294cad3088d14660f1851989d6146608585d880d7017c035c47700d50fc649083f0832b065428cc5290a33065428cc8910a33222c28cc6430a3314642ffc0df0bff035c2ffc0e50bff2b442ffcae50bff17fc30acae3108d17fe40a85ff902e17fe57685ff95a617fe57285ff90a617fe40785ff8c2e17fe33585ff8a1e138656984e195da138651f84e18f6213862e884e1846e138620284e18766138609484e18bd6138608584e1820e138617a84e18bb2138228cc5190bff2b4c2ffc61515c9146630b851995da14663218519911614664488519912a14660ca8519947e146640b8519902a1466407851995ca146628c85ff8c7617fe28885ff8ba217fe30a85ff88a217fe42385ff876617fe57185ff8bd617fe2ff885580c621563508855905221561f588558f32212e41e8ae08bff11042ffc1270bff04c42ffc84b0bff0f742ffc41f0bff106c2ffc4eb0bff2bbc2ffcae10bff27842ffcad70bff16fc2ffca870bff29542ff463b90a618ee093863b826218ee051863b883618ee208863b95c218ee51f863b8c2a18ee228863b908e18ee3d8863b876618ee275863b800618ee07c863b8bd618ee248863b95ae18ee258863b831618ea429caed10a7018c429c27310a7143c429c84710a72b8c429c82910a7191c3cc451995da14660ca85198dca146642985198ba2146628c8855886e215657188558cd6215656888558d4221560e38855824e21560988855857e215602183a090a7024c429c35310a70ee4429c5bf10a7171c429caef10a7212c429c6a110a709cc429cad110a70d34429c66910a719ac429c2eb10a70934427c51915c5212e093884b8262212e208884b8742212e27587bb81f21762350c0610d431a843dd464395da190a423caed08851eee02f87bb80c61e623aacad30eab0ecc3d440238046347238bc0231a35025e04b87ba83a71d540e9cad103a5115622a8aec8313062438bcad30e2f1c5c423c19515b505e64b18178907f192441f47d7886e2b92284c6490fad13f628484fc830b0614569482980be20a240ec81d15a5206e40d8ad28cdb194c33646b381be1aca292c0690a491a0e3348682865f185c197427b84f62b6a125c1cb049516560e5859490732a1c41cc8390f3921163558845947e08b23c9c2730f27143c3c948438b16078a420cad1108319ac246483f92561f5a41ec493107b276c13e483b819e07a2315ca030c55162672c85899cb616262c48e54906f101c419c43710671104275482f90ce1ffa416cadb105b1f9c416cacb0c2520a6031882980d220a61f58ae082e705cc546482795a2209e35288258c9a0faa27cc5bb09f1208e2f18823968a176a40fcadb103f1f9c19a481d8d4a207633585ca89770d5425dc4bb15c5206e389881b8d3a172a40cc2f51033193c40cc5cd103326341db4811877e2046293881186a206ca402c67315c9200e56d880390c2181a400c9e115091ffe57787ff863e0cda3fecadb0ff721bc30347f99ae61fe61328d748147049c051c0a302611fb656b87ed85021fb22d2c3650b4b169454545899ca6162638c85888fef119c57845e58bca1fde5c085b68feb135c1e2432d86e61f4a190c32d064308ec190cea50643153c190c3210feb1c1473747f38b0216e20e0c1c10fe7074c3cf47f187820442346cb3d0f9d18fe1c8845d88ca11722ecc63f15ad117622e85d98bb21a3600181e28b6702a43464449889216ce22385b3888616ce56985b395c616ce33581bc87072b8c1c1c8a70705067e01e81e2828b067c0a2c14503d504662d98119823217521d2c4eb074b0e94094414d80c604a2087c4c5021f0bbc087c14d021d1fbe63c87ef98ee1fbe38587ef88522b620f6c1ed15e1053663c814d829a31da3decc450f7b03e462342ff85fe1ef23f6c4eb05b91fa603181268ac337242b0c8531b8d0c4e69283138f5a348a11dcea704770c4c11dc56104751f8e2038ad08fc30a2c15e47dd8c1204423e4c7dd0f932b943e4c43f0f930e843e447dd886a2b923ecc1a906ad1f5e57287d780c61f5e32687d795c21f5e20d87d58e3a049a3e9c79b0fa72dd43ce46df83262b9221fcae5087f078c21f45ff85ea2b621b1c28305210d561b1835586aa2b4206dc0db03c508ee77c823a89cb33d4272c5ff19e510c602f86de84f70c6413d41a3834610c6272845287a31d7c1e8c76507a310c41b942559e6e09561e882548fa32b5c3e8c7eb0bdd1f2e0f38cf28f93)))) (q (q (ReplayFast.packedGroup 6 0x19ee20d867b86f619ee3dc867b882619ee01e867b8bc219ee568867b8f1e19ee3f5867b95b219ee182867b867e19ee24c834e8a03272c36a449b8b3e1ad2198c07f0663067c198c5dd06630aac198c57506630acc198c577066304ec198cad30e810c9e13a83278fbe126a0a4cae5088d04ee389813b8d0204ee572813b878204ee20d813b822204ee209813b817604ee568813b860204ee3f5878e80ff067c03fc5dd00ff0aac03fc2b100ff0c9c03fc07f027704ec0a4c259029322840a4c7df093904ee183813b90c2219203fc32700ff067c03fc56d00ff0ac403fc2b300ff15dc03fc13b00ff01ec03fc14900ff09d403fc7df00ff0f7c03fc50f00ff198403fc09300ff007c03fc07f06631404198c3310cf70ecc40d45018cf6140620d8ae480ff01fc280c52f0a0313bc2804149914205261938149833e052612c814990ae0d3209dc3270277067c09dc5dd02770aac09dc57502770acc09dc7f30277228409dc259027721bc09dc86102770c1409dcaef02772b6409dcae502770d2409dc5e30277029c09dc0bb0277039c09dc13b02931a040a4c14910d72b4c435c69d10d717dc1d947f384ea1fce3f3865c8d7b0ecc35ec44710351976287876a864f1774193c2ab064f15cc193c607064f0cd4193c803064f09d4193cad9064f0c9c3f9419f8cba067e570819f8bba067e155819f8ae6067e0c4819f8682067e32c819f8d7a1fca05dc0bb033f02a40cf47f3903e1fce30387f390061fce43787f395b21fce18387f3869e1fce42c87f38a1e1fce069876a8cbb15b432ec3410cbb062432ec5730cbb15dc32ec9e10cbb1b7c32eca8d0cbb200c32ec3650cbb293442c46598312196613a865886831fcc1a0c3410cb91ee609387b988261ee603487b980c61ee63dc8ad090d325ac434c96305e9215e13a885690cb2284432c60710cb09d41a648638742218e28c812c8f772a2c3ddc36510b51bae3758ad68a3313ac28cc7bb0a3119ee340867b8cf6049a42ec24515c90c9e193885d863e217656b885d90fa2bba42dcad710b713ac16e485995b2216657788598b7e216633b84c090af0cd442bc66110af064c57248558e761a823b0c05f024d15e6249857993c215e64ed85798ce615e628785798c8e15e611785798af21d86563876195de1d863b083608af3065c2bc476193b61d86339876189261d862b287618c8e1d864f0876195c21d862b98761884e1d861df87618b2e1d8656c87618b7e1d861448761860e1d86304876190a61d860c4876188360442213c493084f0dbc213c7610ac9074e0e984278e760af21a0c341084f0624213cac7084f109c42ac7f310ab2b6442ac87d10ab0c9c56b4431888e10c6221843195a610c65718431908e10c62188828867f0cfc42ac27510ab0db41494853867e214e13a8853866a214e300885396fe1972423c6a5108f017c568480f8312203e1a086008fe706243f9c3410c0d065e1f18197866a065e14981978756065e1b681968f631f9c3d8c51b0f63276c3d8c7490f631b8433c46f794aa2a1a2f2c5e515c11ade20f87f28c870f74096463b877e18ee260863b814e178a2ffc27307f111562218aec87670ecc22ac45515a51386049816088ef218456b445d8bae17420b0c3b302c305842e5445b8766115e1b08425888e172a1f9ce5507e71c6472943918a4a2b8210fc44315d90656249819589be065626e81958f3206565708195883e19b2078c45b01e3115c578403180c600c60a68031832a00c6018812681b703c406d41bf8f3206fe13a81bf8fce0d120cac063032b05340cac127032b02bc27940ef81de2b920a5c069029711dc57041398bde04e63ce813980c604e605181398dee04c2077c61701df2bb4077c0ef0273143c2e840ef832a03be56d80ef8a5203be0c480ef95da03be40b80ef902a03be22380ef888603be22080ef886e03be56980ef95c603be07781398272052e444814b86da052e2eb814b95ae052e2de814b80c6052e350814b9052052e1f5814b8f32052e24981968273065409ccadb02732b8c09ccaed02730d4c09cc5290273062409cca3f0273205c09cc8150273203c09cc613027329cc09ccac70273299c09ccaef027316fc09ccad902730ee409cc2f5027308dc09cc1e30273035c09cc13902971e640a5c0630bfd04e641485fe81df0654077cadb01df1f9c077c27501df0654077cadb01df223c077c88501df2bb4077c44701df2b4c077c3b301df177c077c43701df1104077c44301df0d4c077c18901df28fc077ca3d01df04e4077cae101df1dac077c76d01df07c4077c41b01df0f04077c0ef029713540a5c111029707a40a5c5f90297087c0a5caef02970fcc0a5c45d08a504e640b8139832a04e656d813995a604e65718139834a04e62f58139911e04e6442813995da04e61a981398c2e04e62948139831204e651f8139902a04e640781398272052e2fa814b93c2052a09cc353027316fc09cc139037f16f40dfc281037f018c0dfc3eb037f071c0dfc0e5057d04e6577813995ae04e62ec8139949a04e609c83908297205c0a5cad302972b8c0a5c1a5029717ac0a5c14b037f06fc212c1e10921069613a81a58f16069633581a5838e2b420a5c19502972b6c0a5c88f029722140a5cad302972bb40a5c353029714a40a5c189029728fc0a5ca3d0297) (q (ReplayFast.packedGroup 6 0x1060938041808e01060f18041883601062178041890e010607a8041808207ee57081fb8a6207ee1df81fb8a5e07ee2ad81fb866207ee0fd82158356085611a8215842a0cfe05e8af086631e7c198c44f06631da4198c03f066308d40d541978a4a065a167cad7059f13ac167c2dd059f0c7c167c319059f1804167c189059f1a04167c615032f2b840cbc6a1104d04ee505863081e72b5c079c29101e70754079c1e70f3d00de5728037806e03ce2878646806f2b9401bc03701e72b4c22340378a1e00de4f0803795c200de000803795ca00de3398037892600de5658037958e00de5778037856200de15980378ae600de2b280378a6200de1df80378a5e00de0cb803787c600de221803781e600de5718037812600de335803788ea00de568803780ea00de01f8037960a00da079c27701e72b94079c3cd01e70aac079c57501e70acc079c57701e70ecc079c5dd01e7111c079c44301e71af4079cae301e7106c079c22701e713ac079cad701e70914079c18901e704ec079c37b01e70854079c0f3059f03d4578424584ea0916300824590a609164308676844f04ac113c681044f0184113c189044b2074568419795ca065e13a81978556065e159819783a6065e2bc819795c6110a000c56d000315dc000c001032f2a140cbc32f032f20040cbc225032f20140cbc9db032f143c0cbc197044f09d4277422595a608962238ae4833f06240cfc1930669052656981498e26052634e81498c9e05261fb813395b204ce36b83048003067c000c001026715b4099c2ab02670ac4099c2b3026715dc099c13302930b740a4c36502932a340a4c149044b1964112c07f10ad052657281498a1e191a099c3dd02670cfc099c341026704b4099c133029325c40a4cae102932b940a4c06102930524112cad1044b2b4c112c6830d79067e000819f95ae067e2ba819f89d6067e572843682731e2c57140bb95ca10da03fc6c50c850126301856480031774000c56d00030aac000c57500030acc000c5770003067c000c07f00032b84000c75100030d94000ca4d00030004024c6d500932004024c9710093108409640018ada00062bb800180fe00065708001800201262108800800315b4000c577000301fc000cae100031d44000c70f00032b94000ca4d00030d94000c2b30003067c000c12d00031774000c2ab000315d4000c0010093012405dc0bb066d01262ee804986da0126000804995b20126526804995de01261b28049867e012618880498c26012602481398c1203e62f080f988fa157a024caef00930ac4024c5730093176c024c52700931784024c7df06a100062b68001949a0006577800194aa00061b28001856600060cf8001825a00060938001801a000603f800195c200062ee80018556000615880018aea00062b980018aee00063f580018002012619b80498f4a01262608049809203e622c80f981ce03e623380f98a6203e627580f9808203e607c81398fa204e63b48139835604e609c822595a6111a09cc80102731e3c09cc96b02732b4409cc2f50273017409ccaf10273089c09cc2250c1900063f580018ada0006526800195de000652a800194a600061598001833e00060968001824e0006006800180fe00065708001856200062ba80018aee000619f8001808e00061678001848a00064f08001950a00064b580018c22000619880018b32000638a80018e22000617a800195c600061fd800195a200061af800180ba000620480018c1a000628e80018cc600063db80018f5a00063a280018c62000609c80018a22000624a800180021eba28ec3270a3b184c28ec85509391026176840986221026193861287f71a941fdc3fb08131a0c204c82108131d34204c4090a3b143c28ec3b90a3b217c28ecb3f04a110260d8840983b2102624883b2848b15b4122c07f048b2b84122c2b1048b15dc122c607048b2284122c801048b2954122c96b048b0cc4122c599048b2b8c122c7df048b0f7c122c2450813024c40c43fb8d4a0fee28e882086db01fc1b6cae106db067c1b6c5dd06db15b41b6c2ab06db15d41b6c2b306db15dc1b6c62506db27641b6c40906db0fec1b6c12d06db2a341b6c12706db25ac1b6c96306db0d941b6ca5306db29341b6caef06db0cc41b6c36d0cf719ec3a0cad10e831a943a0c6d50e83181c3a0c8650e830c443a0cad90e831fac3a0c2f50e8320843a0c3b90e8318343a0c1db0a391b5657786d590c21b5618f86d58ffe02ee05d83048cf71f9c33dc8a10cf720d43d5436d85660db62ba836d833e0db62bb836d8ada0db603f836d95c20db6204836d8c4a0db6096836d95ca0db64ec836d951a0db6526836d86620db61b2836d824e0db62ee836d85560db6158836d87660db6223836d88860db633d836d8ffe0db605d836c8cf72b8c33dc9d90cf72a3433dca4d0cf72bbc33dc6250cf70fec33dc9630cf725ac33dc4090cf719ec36ac2f50dab2b6436ac6d70dab0c1436ac311105919ee031867b8cf61b5628d86d5905a1b562b886d58e761b562f586d581260f7a33dc35f0cf7211c33dcad10cf719ac2f5436d910a0db6430836d86da0c12198cae506632b4c223407f866201fe03f867b833e19ee2ee867b855619ee2ba867b856619ee2b9867b8aee19ee0a4867b95a619ee389867b8d0219ee572867b8782) (ReplayFast.packedGroup 6 0x2b4c0b040a395ae028e57780a3814603ce18f80c586321802051c03f01e501d62ca821480432b94010c2ab004315d4010c8530043008403acad700eb0b7403ac3cd09d500fe577803f818a00fe2dd84c0806f175c36a402180020086563802190a600862b980218bba028a00cc019004315b4010c577004300dc010ca8900430d94010c50f0043008401fc001007f2b9401fcac7007f2bbc01fc2ab007f15d401fc2b3007f15cc01fc3b3007f177401fc447007f110c01fc437007f2b4c01fcae3007f00fc03ac07501f3214c051c4c1014709cc122407595ca01d65638075912a01d61b2807584ea01d6577807595a601d601f807594aa01d6529807580ea028e05180f9831203e638980f981f206ae56881ab8e8606ae0cb81ab904e06ae1d1812681f32b4c07cc71301f3062407cc27501f30d9407cc33f01f32b8407cc28d01f303e40d5c821035720ac0d5c26f0f3d03e656980f995de03e613b80f984d203e642c80f9865603e606880f9849603e618080f98dae17aa068caef01a3084c068c21901a30efc068c1d301a3176c068c0550fed028e56980a38fd6028e43080a39042028e3c780a38c02028e56880a38312028e38980a3867e028e57080a3851a028e17a80a38bd6028e176824a80eb2b6403ac7eb00eb218403ac82100eb1e3c03ac60100eb1cc403ac74500eb2b4403ac18900eb1c4c03ac1eb00eb0d0403acad900eb218403ac7eb00eb12ac020c1db0c1900fe13a803f807e01060c480418e26010616780418e8601063a2804186622b4201fc85310b500662b680198ae6006615980198562006615580198002006601b80198aee0066544801986ca00660108019902600664068019807e006613980198082006613a801984de00663cf801995ca00661e68019958e006657780198aea00662ee8019888e006622180198d7a0066569801995c600663c78019859e00660cb801995a2006641a80198ed200660e980198c0200661df8019831200660d5801984b6006600c83a080832b94020c093008311d41b0403f902600fe2b6803f8aee00fe01b803f951200fe1b2803f804200fe13a803f800200fe572803f958e00fe577803f855600fe2ba803f856600fe01f8041879a0106137804184e601063cf8041888e0106221804195a6010657180418d3a01063788041859e010641a8600807f203401fc813007f008401fc275007f15b401fc577007f00dc01fca89007f0d9401fc001007f2b9401fcac7007f2bbc01fc2b1007f0acc01fc573007f08ac01fc5dd007f111c01fc443007f1af401fcad3007f2b8c01fc78f007f065c01fc03f0083074c020c075077d00862b680218aee008601b80219512008600080218562008602080218a1e00861248021812600860518021911e00861a38021856200860008021959600862878021849200861c68021901a0086049802184a200865728021879a00861b28021958e00865778021855600862ba8021856600862b980218aee00861d980218bba008622380218b9a008656980218f1e0086355802195a2008601080d195b2034640880f880430d94010c6db00430bd4010c23700432954010c1e300432b5c010c0f700430344010c2db004300841b6c0d903a50d1e57283478766109211ac563046b014c41d42158a1e08562b882158a5608562e583b281470104051c2b1014715b4051c00101472b2c051c50f01470924051c09301470944051c577014700dc051ca8901470d94051cae501472b1c051caef01470aac051c57501470acc051c5730147028c10ac571042b202410ac743042b1d1410ac52b042b2b4410acad3042b085411ac235068f2b641a3c5bf068f204407cc0f90bb508d61b28235958e08d65778235846a0d1e2df82ed84260bb617684c0846b0d1c11ac091046b2b8c11acae5046b0f3411ac365046b08d41b6c18906db22241b6c60d06db1b9c1b6c33106db29541a0c2f506830a341a0cae1067f106c209433195ae0cc627583318c2a0cc616d83318dc21eaa11ac09302c1085657286bc81470104051c2b101472b94051c0a302db143c0b6c24902db024c35e40a38002028e56580a38a1e028e01b80a395ca028e051816d8a4a05b6350816d80c605b6568816d8f3205b6103816d8a1a05b62ad816d95c605b61b3873681470104051c2b1014715b4051c0010147143c051c25101472b94051c3cd014715dc051c03701472a24051cac701470aac051c57501470acc051c573014705b4051c0a3042b2b8c221416d95a6111a051c36501472bbc051c2cf01472954051c0a302db0d4c0b6c5bf02db05b410ac4ab042b2b640fdc98f05e9028e57780a383a6028e05181fb8ffe04c20b6c35302db16fc0b6c4ab02db2b640b6c18302db21440b6c2f502db20840b6c16d1089074e05185da8263143c098c3bf02632044098c21702632b64098c7eb02632084098c5f502631834098c18d076d01062b680418aee010601b8041951201061b2804180020106572804195960106563804195de01061558041856201062ba8041856601062b980418fbe01060e98041879a01062ee804190ba0106569804187660106221804186c2010640d804195c601061678041832e01060518041897a01063ff8040814711fc051c47b024d01063ef8041901e0106287804195de010609880418146))) (q (q (ReplayFast.packedGroup 6 0x34d204bc0971a050fee0118d3687e71fe46bf43dd8ff2360217dc3531c65096e1a98e348477397411dce43047739e417d421181ae13ca0b0c25b02c339340b0ce4902c3398c0b0ce7702c315440b0c25f02c308ec0b0c21102c33a940b0c3f302c10f360dc835080ff062403f43bd8a7a28421d7c62105210d563e58cf48643390c17dce590237096c08dce750641044e08d8ad6802b008c00ac2fb002b044c00acad9002b00541aac3131a75044e0118113843a0bea011c0970047008c089cd0102270d54089cad702271c5c089c1131a150d5604b835580460d5624b8d0086a712ec1a9cae106a70d541a9c35315c50bee69a82fa87470ebc1d1c3bd15e10e36124838d849a0e3602786fc812f025c1b6ccbd06db062465d435388f20d4e3c08ad0868f08dc17a422d845a0d1e4588ad0868702442ff43418c2e174212ac25506290cc62898331877612ca18fc367063f0eec18fcae3063f19c423642ed95a20bb63a1882685c32b64170c7eb05c30bd41dc42cf9c9a0b3e73082cf9cc60b3e72982cf8e32391a159c57f066d0ac610f8ae285570d8435e41db81c6076a134caed04d303b4134c5030ba1096e750825b86ce3a7a125cac715dd09161a28245869a09163ef824584b2228211ac799046b1f643e9422b857e08ae00082bc844f0cfc56842158cda1e620fdc0e70bc5076e34e82b4836f06dc0f441d78a221e0a0e9c2890e8d07163f388a0835719ac427419795a6065e2e5819783f60fda0bac92502eb2b8c0bac44315c905b6072870082c3390c0b0c54f02c3397c73941498b7e1742098c1270263196c0944001829200060008130829300040a4cadb0293064c572413386a604ce2df83b882632b6c098c273068903e604980f98ce20f7a079c18901e71b04079c0630eb103660eb80d9838a17d2068cad901a31b5c18040a395a6028e2f580a3851a0bd203ac47d0bc500de1ca828c8043018c010c05f0043211c010cad100431d341f5401995ae00661708019968a0b6a000cae50003111c000c00100330064010c421004329bc010ca7f004315d4010c2b300432b4c010c021006f062401bc889006f1c4c01bc88f006f184401bc599006f049c01bc12d006f2b8c01bc197006f13ac01bc809006f126c25840218002008656380219596008657280218032008653f80218556008615880218aea008615980218ae600862bb8021804200de2ee803780ea00de287803680eb143c03acaef00eb10dc03acad300eb108403ac3b300eb110c03acae300eb028c03ac0d100eb1e2c03ac5cd00eb01d406cc31f01b3181406ccb4501b3158c06cc17501b3033406ccad901b303e41a8407595a601d634e807580ea036657080d9844e036627580d9815e03660ba80d9807a078a068c69d01a309d4068c85301a3096c068c19701a30d0c068c12b01a31804068c4eb01a302bc068cad701a3078c068c861007b00f418240a38886028e57180a38766028e56980a39042028e22d80a38bee028e2e580a38126028e0d280a38f16028e1ef80a390a6028e30080a39092028a01bc001006f2b1c01bcae5006f10dc01bcad3006f006401bc421006f0aac01bc2b1006f15d401bc2b3006f15cc01bc571006f1cec01bc03701a309d4068c85301a309cc068c60101a31774068c3b301a3110c068c5f701a32b8c068c07501a32b84068c0a301a32184068cad701a3034406cc4eb044d03464b380d192de0522051caef01472b64051c67701470c14051c63b085101d64b5807592c601d617a8132806f2b4c01bc249006f16540b0402195a600861558021856200862878021804200de01b80758ae201d639d8075849201d62ca8160806f15dc01bc573006f0acc01bc575006f0ac401bc2ab006f000401bcac7006f2bbc01bcacb006f2b9401bc019006f143c01bc021006f01d401bcad3006f108401bca7f006f028c01bc0d9006f00dc068cae101a325ac068c96301a303cc068c0f901a30924068c25101a3024c068c13101a3157c068c3c701a30eec068cae301a32064068c82701a32b64068c85901a316fc068c20d01a30cac06840f9884203e63ef80f98c0203e636f80f984b6116a079c5d701e71ffc079c6d501e711fc09640378a1e00de000803795ca00de563803795de00de5658037803200de210803794fe00de1558037856200de2ba8037856600de2b980378aee00de1e0803783e200de1e7803781e600de3ef80378a4a00de0938037825600de0c98037806e1802079c25101e70d44079c21701e72b64079c7eb01e72184079c82101e705d430640a3814605b206cc00101b32b1c06ccaef01b32b9406cc50f01b310dc06ccad301b3006406cc42101b329fc06cc2b101b315d406cc2b301b315cc06cc57701b313ac06cc3b301b3177406cc44301b32b8c06cc78b01b31af406cc12b01b304b406cc22701b3065c06cc47f01b32b8406cc88701b30c9c06cc7df01b3176c06cc9630261028e56980a38d3a116a03acae500eb108403aca7f00eb2b1c03acaef00eb2b2c03acad700eb01d4051c0a301b30c9c06cc7df01b3092406cc3cd01b303cc06cc03f01b30a4406cc0d9046903ce04980f395a603ce19280f395b203ce07980f982d203e635280f98d3a03e656880f9812203e627580f995c603e609580f9903203e603080f992c62b82079c09301e7) (ReplayFast.packedGroup 6 0x2184300439781260e5e33882fa86130e5c184468395a21a0e34185ca8d4719ac568468195ae1a0657786818cbe0b7233dc72d0ac919d63368ae08cdf049c337c0550f5d199e3548ad8897f064c1a64305885a0c16073830595de0c16437830586060c1643383058b660c1625f83048cbf0a0c3df46518a621946396865195e219461248651803e0942247cad1091f2b4c247c68f091f0794247c7330bd506465728191891e0646034871c830306440c0c18115e117de56985f78cd6197a2e0c1e90b8313fc1e7420b95c2082e215820a81eb03d4096458995ca1626281858995e216261e385898fba157a2a1c7e50a8719442a1c9270a87199c2e04503876a140e297855e87472b941d1c111074711ac1d143079c9a150a022cad9008b0c1c022c0450b1107ee56c81fb95de07ee1a781fb8cee07ee02281fb877e07ea233caed08cf140c233c5c507d90e8e1d1846795e2119e233811083b71c4c0edc1db0bed015e02b82dc894b2b5c252c38f094b294c252465b876a12da1b7c42106df107c1b7c41b06dd196603186598d86049a322c37f00d5190e3f5863d81de208231dc8311b3d031621680c489cb00dc17a41d1885a07461888600839b07340e8448389662b9217ec4ab15ad060e2df818284bb112c12ec48304bb368412ec15704bb125c12e40498092044211fc023047f365c11fc4a9047f14e411fc1ef047f34c411fc35b047f364c11fc4a7047f136c11fc24f047f005411fc4cf047f002c11fc49b047f393411fc54b047f056411fcd13047f34b411fc261047f363c11fc44b047f136411fc479047f392411fc161047f398c11fc11b047f1e1c11fc23f05fb139417e450b8492142e28582fa836b06d431dc1cd03d118c623c811a8a3b018c2de44a5894a2b5a105c51d15c101ee24f807b84de01ee03d820b8ac6082e266820b89ae082a0d3c9c9034d0ce657183398cde0ce2312c8610c0118864ee85168c3713fc317461583c217d2190c6750ad10b3e57082cf859e0c8612f83219ca60c86724832182c20c8672e83218c8a0c8673c832089f715042ed44ad958e12b2261c3bf09870e9c261c4fb0985182657786098b1e182623085da8c071d4c39145ff877e153a2e1cacb0b87276c29a431d85e6094212ac255063915a62b4831c84631594118cb410ab908a6118822984521bf22dbc4d70df9089e1138ae08b432bbc2d0c0e70499001e003866286df200457042d39a620b4a04bccfd012d0d5e397835786ae0dbe1b7861a881316fc204c28908130a2c204458983c61626144856a83332b5c0ccc1990d4515e6500857994160dca2bbc5b303c515c6142884289a30284268c0a9066d10262b581e287f731141fdcc4707f71ef435a434981520d2605787fe81ef017c26840ed87762b92070c0ed01c303841a4401995ae006607b801887e71f7c19a425584aa2bba1cbcb4706010936577824d877e0936126839687bb0c441a643d58a4e0f563958350873b1dbc57242fb869e11d2169c3fb05a5008e011839c84b70fec1ce4097812e34620f7c0971a2d05660ac81ee8487090c204424f849e096a123c24705f50b4e16983dc873b0f541ee42d185a20fca1adc39d07e5057e269835a806f057c01b456b8c762bba2abc7d715d915162a28ada8aa3144450644b989722b5a17cc50b05f1153e4118aee856f185c15b437787421bb211dcae10477395411dc377047506c66c781b19a2606c22a2c7130c0d150e7308543859e395229fc2650a7f0c0c2ec42c383960b0e0dc879c82270994089c2c3022510062a2825a861721bc450425d862e160a014c30b005300a412e41af835e100614482bc84bf155c12fc25f08031c1473b40b782c202de05b8e68836334b4130413b9c9a04ee29f813b8a9604ea0d6c1ad036306c4200453d93aa14f60cd8a8c8347276c34c414f8bea053e0a781a2818303a4060452b839214ae2b982b485f3073417c412195c604862f481218b86048609087a088e70f4423942fd82b20bf217fc77715ad0bde17b82fe8a3b175428ecb670b6d13ce002868e89a32b44268c06909a3018c268c9db09a318f457044c19a5a13061308d8e8977171438d44b985b212e65a182da895b29343a840c182b212b201fc0c1007d00661428018889f113c11f44ad847e0bf617e844f889e0f6a1a9c70b01d10c5e0ac82fc85672bbc159c5bf05650b5669282d5842e348a09dc4090277392409d42c98ce6159209dce630235005e3a7813a80232b44008c31700230b24008c011002f005c578411b85aa046e72f811b86a6046e73c811b84be046a003c00703d106ee13781ba84ab095425644b38a26168224dc54305f5125669284958cc6348a190cae10643394c190c4b906433974190442588d61fda130c2610849069e0d385b488f314fc204424d968e176a0e8c34f03a309340e8c1b508e906de0e881b6849b0d3c126c1e9049b13fc126446d8af611b6130846d884a11b66c7846d889611b616f846d8a8611b617d846d82c211b6204846d8a7e0b5e26c82d785ae11b66e3846d87b611b610e844f8b06055a217c3730f450db6576836d95ca111a1a9c3530b110bfe1b682fe82b30db40ac400b86a6002a16ac35305a910a61a984d082af1fe40ab4015802a10a63fc856a87b31fe41ecc01507b110963fc8d7c88130d4c71840238046)) (q (ReplayFast.packedGroup 6 0x2b8400dc2850037057456b401795da005e563801795de005e223801795a6005e28780178002005e2e880178b7e005e56c80178f06005e2208017886e005e1d98017802e006e00d80a395ae028e05180c5838e031614380c58a52031640d80c583b60316062822781f2089e3008227909a089e11382ab81ca0afa143c0e5050f0afc143c28506ed028e57680a3888e028e56980a3886e028e1d980a3958e028e57780a39596028e56880a385da028e33580a395c2028e40d80a38b7a028e118852480372bb400dcac700372bbc00dc5bf00372b6400dc44700372b4c00dc3b3003712ac00dc7eb0037006c051cad101471e3c051c0ef1039006e576801b958e006e577801b8b7e006e56c801b888e006e569801b8db2006e367801b8bae006e1d9801b9596006e00d80a38e26028e07780a38dca028e37180a3867e028e11880a395c2028e0ae80a386fe028a00dc1c700372bb400dc44700372b4c00dc50f00370ecc00dc601003709cc00dc0f90037191c00dc81b0037172c00dc33f0037205c00dc3b700370574570401795da005e28780178002005e2e880178312005e00b801b95ae006e2eb801b8326180200bc3b3002f2bb400bc447002f062400bc81d002f2b4400bc1c7002f11fc00bc489002f143c00bc001002f174400bc783002f005c00dcac700372bbc00dc5bf00372b6400dc441003710dc00dc0c50037039400dc2bf00370a1400dc2270037078c00dc5930037183c00dc52f003714c400dc1930037164400dc8330037180400dc09300370ffc00dc861003711d400dc3e50037088400dc01b0301089e40e822795a2089e569822795de089e1438227850a089e36782278db2089e0f18227846e089e2c9822787de089e1db82278cbe089e51f822785f2089e1de8ae0802f2bb400bcac7002f2bbc00bc5bf002f2b6400bc447002f0ecc00bc2ab002f0d8400bc017044f0624113c489044f1644113c725044f1acc113c183044f2b44113cad7044f2154113c8330255005e576801786c2005e563801795de005e2df801795b2005e39d80178b2e005e15580179596005e11880178862005e56b80178bae005e0c1801795b2005e3e38017894a005e3138017802e089e51e82278c06089a252cad7094b063c252c767094910c61558431886e10c62de84318a3a10c621884b48b2306242c8c1930b2317342c8c84d0c01139656984e58e26139625d84e592ce13965288a88875f2b4c1d7c237075f12ec1d7c093075f19c41d7c0f9075f1e2c1d7c475075f13941d7c853075f01cc1d7c053075d12ee25d8ad28aa32bbc2a8c42d0aa321842a8cad70aa313ac2a8c6810aa316442a8c5930aa307a42a8c2110c7114f633f8ad082bb29540aec96315110466570811995a60466571811992d604664c78119914604662e681198bd2046608c815d8baa0576364815d8da605721dec37f0519061e2ad818789aa061e265835082df061c0b742b78a7a0ade2a882b7877a0ada118cae50463124c118c9e1046319cc118cae1046308c42f8c41b0be317e408840cd8782151203ac44100eb216403ac1fb00eb033403ac0d300e9113e56c844f9b92113e10e844e8b032b942c0c3bb0f9115f6572857d87421f022a9c76d0aa7143c57644e595a6139631284e5834a12ee27284bb95a612ee25d81968a8b149c2a2418d95b206364b3818d92e206364b7818d95c206360f2818d81a206361e0818d831a154e1098553869e154e3328545899608c21fcc1c707f302441fc44ef90ce1512185cac70615033657780cd95b203362df80cd90b203360fd80cd81a60336066823089cb1a7c0cb44bb8d260e161c28ad286372a1417ec80509dd097e56c825f958e097e576825f95de097e192825f8aea097e2b9825f958e097e577825f95ca097e2ee825f90b2097e2c881fa847712ec56c411b95da046e287811b888e046e220811b8766046e2b6811b8f06046e228811b8ba2046e10f811b95c6046e20f811b958e046e541811b94e2046e53b811b95de046e2df811b95b2046e08d823b836608ee0f9823b83c608ee073823b846e08ee2bf823b8b7208ee26e823b95c208ee11d825f81c6097e18d825f857e097e1db825f8506097e36c82fc84770a3411dc0a30477193c11dc78b0477062411dc5530221046e2df811b95b2046e2dd811b8882046e287811b883e046e2b6811b8c5e046e2dc811b8afa046e2bf811b8b02046e2f8811b8b52046e0f4811b8422046e0f1811b95ae046e118811b8ac6046e0e4811b8eba046e001811b8782046e245811b84ea046e139811b8962046e099811b95c2046e300811b8b3e046e357811b8dc61392060c2ef01830bdc060c1ef018334c4060c35b0183364c060c4a70183136c060c49b018333f4060cd13018334b4060c2610183363c060c44b01831364060c47901833924060c0230183365c060c4a9018314e4060c40101830054060c53b018310a4060ce4d0183152c060c3070183097c060c23b0183046c060c7ef01810fa60e583e9838e0fa61f48ad0863b0c742e8438585ea0e1228fc51f0bc50cb639f832c85671104159c43705672bbc159c0e705670acc0f1451793b6145a1f4c69b07d11b5e2b686d786060afa36acad30dab17ac361c6cd05e90b5e26c82d785ae1b0e6e486c386a60c5a360c733083915b62b68aec8d53) (ReplayFast.packedGroup 6 0x994004c28b00130a24004c2810013039c004c1e300130efc004c24d00132b5c004cd9f001315ac004c58f001302ac004c3650013125c004c4cf001310b4004c2e500130cac004c32900130b9c004c31100130e5c004c1e9001338ec004c5ed0013348c004cc77001337fc004c009002313e4008c77f00231df4008c77b00231314008c42900230dcc008cd0b00230cb4008c2f700230674008c1a100231d24008c1ef002334ec008c251002333f4008c5e700230b4c008cd31002309dc008c35b0023344c008c3930023365c008cd93002334b4008c011005312a4014c4a700530984014c029026f14e409bc4db026f363c09bc317026f100409bc49b026f112c09bc44f026f392c09bc307026f391c09bc4d9026f152c31841038396040e57181038036040e0288103802e040e5768103888e040e56981038882040e21b81038766040e563810395de040e0518103856a040e15e81038c2e040e2f081038ae6040e1328103844e040e1b381038ce6040e1da81038782040e1e38103890e040e245810388fa040e570810381f2040e38981039112040e38881038e2a040e38681038dda040e096810383c6040e56b810389a2040e0858103820604de0238137814204de25881378bde04de2ed813794de04de3af81378eca04de2a381378ca204de1ab81378f1604de2bc87c281f32b8407ccad301f32b1c07ccaef01f32b8c07cc0f9026f0efc09bc5e3026f176c09bc54f026f214c09bc365026f2b5c09bc78b026f2a2409bc15d026f04dc118c96b070903e656980f995c203e657180f98a8603e613280f995da03e614780f9850603e60f180f995ae03e611b80f9875e03e643080f9825a03e630080f9821603e607c82318bde08c609b8231870a08c63af8118844f005c113c1cb044f028c113c2bd044f2bb4113c2b5044f15cc113c5e1044f0144113c441044f10dc113cacb044f2b1c113caef044f07f4113c22704630a3c118c28304632b5c118c86104631804118c1930af9089e0e58227856a089e5778227879e089e13981da83fb2bb40fec2b503fb15cc0fec5e103fb185c0fec2bd03fb111c0fecad303fb11040fec43703fb2b2c0fecac703fb2bbc0fec18903fb1c4c0fec57d03fb0a3c0fec04303fb1c340fec3bf03fb01fc0fec47b03fb15940fec5db03fb124c17841db8c02076e42981db90c2076e56b81db8ad61282051caed0147111c051cad301471104051c43701470ecc051cac701472bbc051c0e30147028c0edc0cd03b7172c0edc66b03b7039456840cd8312033606b857c8147038c051cad301470d9c051c67301470f04051cae101470394051cad1014719ac051c737014721a42f5405195da0146223805195a601462208051886e01461d9805195960146563805195de01462df805195b2014602880a381c6028e07280a395a2028e33580a38b96028e2f580a38312028e06b80a383c6028e11880a38afa028e11b80a386ce028e1e080a385ea028e39b80a392d62b82028caed00a32b1c028caef00a31774028c5df00a3005c028cacb00a30ad4028c2b900a30144051c0a3019b07f4066c0cd03b7124c0edc6730cf503360e580cd8b7603363cc80cd839203360f480cd838e033656880cd8c9a03360668ae08147072c051c5df014716ec051c6470147028c0edc79903b7076c113c1c903d1076e24c81db83e2070e24381c3891619d2051c35d0385006e571801b802e006e576801b888e006e569801b8882006e21b801b8766006e565801b958e006e577801b84ea006e447801b8a1e006e0d2801b8b96006e071801b8a56006e00d80a38c72028e1df80a38abe028e24380a38916028e23e80a38dda028e2a780a38bba141200dcae30037005c00dc7df00372bb400dc4470037143c00dcad30037069400dc3b30037223c00dc5cb0037038c00dc52b0037173400dcacb003709d400dc64700371f6c00dc7e50037221c00dc441003710dc00dcac700372bbc00dcad70037006c051cad101471a9c051c5f70147028c0edc5bf03b717740edcad903b70ad40edc2b903b70bd40edc1b303b709940edc23703b729540edc44503b712c40edc1e303b7121c0edc48b0b3d028e57680a3888e028e57180a38766028e44780a38bee028e28780a395a6028e0d280a38b96028e07180a3826e028e2e680a39596028e13a80a38c8e028e00b80a3958e028e57780a38ba2028e05181db8366076e39681db879e076e32e81db86ce076e57081db8e6e076e45380c586fe03160c585e8814714ac051c27501471104051c43701472bbc051c32701470af4051c07301470f3c051c3bf0147121c051c48b014711f4051c5db01471c34051c0a103c5006e223801b8766006e2e5801b81c6006e295801b8b9a006e569801b95de006e0e3801b8872006e15a801b857a006e30b801b8bba006e039801b879e006e1df801b86ce006e1e0801b88fa006e2f1801b95c2006e172801b82ba006e56c801b82320bd200bcaed002f111c00bcad3002f110400bc437002f0ecc00bcacb002f2b1c00bcaef002f000400bc50f002f174400bc5bf002f2b6400bc017003709d400dc88f00371f7c00dc1a50037191c00dc81d0037172c00dc5cd00372b4400dc0e30037205c00dc6ab0037071c00dc43900370afc00dc2f5003701cc00dc23700371e3400dc1e30037))))) (q (q (q (ReplayFast.packedGroup 6 0x904022c0770b810066571801995da0066563801995de0066565801980120066014801986c2006600d801980a2006628780198ba200662b98019802e006600c80458466011611780458d1a011615e8045940201160398045877e01161e780458ac6011623e80458b6201162a780458bb60116216804595ae01161b2811280332b8c00ccaed00332b1c00ccaef0033002400cc02900330d8400cc01b0033014400cc50f0033174400cc5730033005c00cc04500331f3c00cca0100330064045c08b018719cc061c3c10187121c061c48b018711f4061cae1018719b4061c42f01872b5c061c6390bfd022e028808b95da022e565808b8a1e022e2e8808b958e022e577808b8116030e0d980c3847a0f3a045cacb01172b1c045caef01172bb4045c4470117143c045c05101171744045c5730117109c045c02901170d84045c6170117005c045c43701170af4045c1fd0117022c061c4bb018708dc061c96701871284061c4a31511022e220808b886e022e577808b8116030e23f80c38326030e30080c3885a030e28f855081171bbc045c7750117081c1b5404595c601165768045958e01165778045959601160048045805201161b08045803601160288045888e011628780458ba201162b980458c2e011600b80458882011621b804587660116022808b8116030e06181038b2e040e2c88103884e040e37781038372040e1b58103857a040e103877481872bb4061c5d1018715cc061cac701872bbc061cacb01872b64061c0750187074c061c1d101870f3c061c23d03f9022e576808b86c2022e223808b95a6022e563808b95de022e565808b8e26022e04580c395b2030e0e8807481172bb4045cacb0117143c045cac701172bbc045c59701170e3c045c42709c9011657180458036011600480458f8e01165768045958e01165778045805201161b0804580a20116223804595a6011628780458ba2011630b8045802e01161d9804586ce011633980458782011624380458916011618f804589e2011657080458cda01160f08045914e01162768045803201165688045871e0116272876080332bb400ccacb0033111c00ccad30033143c00cc5d1003315cc00cc441003310dc00ccac700332bbc00ccad90033011400cc42d00330c9400cc1d10033203c00ccad700331c4c00cc3730033022c00cc427003307f400cc0190187070456840198afa006628480198dde00662178019835e0066261801983ea0062045c6730117121c045c48b01171bbc045c127011706bc045c2070117080c1f04029888e00a65698029888200a621b802981c600a622d8029831200a60668029878200a6243802981ca00a657080298cda0faa004caed0013143c004caed00132b1c004cef500132b2c004cf5500133d9c004c25500132b8c004c0170013006c004c0510013040c004c00900532b64014c1cb0053111c014cad3005310dc014caef00531744014c5730053097c014c029011719ac045c39701172b44045c5270117182406d4029959600a6563802995da00a65718029803600a602880298ba200a62b98029820600a603a802995de00a604580298c0a00a601480ab89260b22045cacb01172b1c045caed01172b8c045c01b01170144045c5d1011715cc045c10301173bd4045cf5501173d9c045c2550117005c045c0090117022c055c07501570a9c055c6170157038c055cad90157072c055cd870157111c055c441015710dc055c3b301572bbc055c0ab01871724061c0d70187039c061c0c101870f542ed40c195ae030657780c195b2030607180c195a6030657180c181ce030612680c18186030610980c18612030606880c18da2030600880c1831a0306072822c802309bc008cd0b00232b5c008c4970023367c008cad900230c44008cdff00230874008cd3b0023038c008cdc900233244008cad300230f4c008cae30023317c008c3fb00230304008c011051902ae57780ab81ae02ae06680ab81ce02ae2ed80ab8a8e0f52045c73d01170394568402995da00a65718029803600a602880298ba200a62b980298c2e00a656380299dea00a656580299eaa00a67b3802984aa00a600b8029820600a6004802981c600a656c8029839600a6223802995a600a621b802995de00a61b28029951200a62108029842200a604580298b1e00a60578029815600a61a8802988b600a639e8029831200a2055caed015715cc055cac701572b8c055c01b01570144055c10301571104055c1fb01573114055c42101572b1c055caed01573bd4055cacb01573d54055cf6701570954055cae30157005c055c01b01570144055c10301570024055c2a7015715cc055c0e30157072c055cd870157111c055cad301571104055c43701572bbc055c42d01570044055c45b01571cf4055c80f00531c4c3f1401195b2004618880119bfe0046195801195ae004624b80119b3e00466e4801199220046569801187a6004669d801185f60046137801184ee004610e8011869e00466858011861200460728011803a004604c8011813600460a9801182a2004606880118da200460c6801192d6004662f80c080133724004cad90013072c004cd8700130054004c44700133244004cad300131104004c43700130ecc004caef00130f4c004cae300130ad4004c2bd00131784004c5730013) (q (ReplayFast.packedGroup 6 0xf32055c37f0415028e57080a38d9e028e36c80a386fe028e10580a38d1e1b0a045c2ef01170bdc045ccfd0117344c045cd2d011715ec045c21d01170c5c045c35315b101de26d807785be01de6e38077889601de10e84c080eb2a4c1dc406b885a01ae075806b842201ae067866680a32b4c028c0e300a30394341402195da0086000802180c6008602f802180d20086423802180320086568802195c2008641480218cd600864538021804201460e580518e7201461b48051843e01461d98051888e014621b80518bd6014609e805195da0146034805195c2014602f805180ca0146028806b84de01ae287806b893e01ae134806b8ba201ae3c1806b849201ae00f806b813201ae04e806b867a01ae154806b842601ae022806b86ce01ae2db87a6808b01a4022cae1008b017c022cad1008b229c022c1bd008b17a4022c637008b062c3224019876600665768019908e006602f801995a200663358019803201162f5844680332bb400cc001003301a400ccae10033008400cc019008b018c022c05f008b211c022cad1008b19ac022c8a7008b0da4022c829008b2054022c1cb008b04f4022c26f008b143c022c249008b111c022c6bd008b1384022c18900890146034805195c2014602f805195a201464538051924a014606280f6808b0f9c022caed008b14dc022cad9008b1104022c6d9008b0dfc022c6d5008b08dc022c211008b078c022c2bf008b010c022c285008b04b4022cad7008b107c022ca550ea10066034801995c20066010801980c6006602f8019908e006656880198cd60066453801986d200664148019902a006640480198eae00660e5801995960066576801980020066287801984de006600c8045823601162e880458f06011629b804584a201162eb80458306011609980458ec6011656c80458cc6011636c804586fe187201dc3190077064c330403789be1ada01acf6704a900a62208029886e0dda00cc85d00332bb400ccad300330064014c0930053143c014c029006b2b8c01ac671006b19ac01ac1bb15a1006657680198a1e006200dcad300371a7400dc6470035006601a801995ae006600c803795da00de2e880378b7e00de56c803795ca00de1e58037959600de0dc8037876600de2218037888200de5718037806e00ee419803b86d600ee569803b8d7a00ee221803b95c600ee1e0803b891600ee243803b95c200ee0a6803b8a5a00ee203803b87d600ee3a18ad0806f2b4c01bcae5006f0ad401bc2bb006f038c01bc03b006f172c01bc5eb006f078c01bc189006f1c4c01bc0cd006f1b6401bc6cf006f08dc01bc5bd006f0d9c01bc3c1006f079401bcae1006f25ac01bc037008b29cc035403584f62b5a019c4590409006600c803395b600ce136803395ae00ce00c803395b600ce18c834a80532b94014caed0885006e569801b95c2006e4b8801b8e26006e329801b87ee006e2f2801b8d8e006e367801b82f6006e569801b8c9e006e1ca801b947e0a3200cc4df00332b9400ccaed0033110c004401784ca0aea008c3c10023106c0c840099596002656380099eaa00267b3800984aa002677a800995de0026576800995c600261d98009888e002621b8009888200265698009802e00266c380098036002602880098012004628780118ba2004630b80118ae6004600c8011805200460718011855a00460518011854e004656c801180ea004612f8011806a004606680118072004657080118a8a00460c38011869e00461cb8011861200462e4801180660046068801181820046008804586ca0116302804592de01160558a888073038c01cc0e500732094568403581c600d61e08035890e00d6245803595c200d6336803581ca0faa014c01900532b8c014c01b00530024014caed00532b2c014c50f00530144014c01700532b1c014caef005300d4014c1b900531cb4014c0ab005300a401cc79900730f040e1403595c600d600d803595da00d60288035959600d628780358ba200d62b98035802e00d6563803595de00d601a8039892600e6339803987c600e62b2803983fa00e61df803983a600e631c803995b200e63548ad6806b2b8c01ac017006b0af401ac019006b006c01ac009006b2bb401ac051006b2b2c01ac447006b2b4c01ac50f006b174401ac573006b185c01ac441006b10dc01ac3b3006b2b1c01acaef006b00a401ac367006b0f0401ac487006b122c01ac47d006b2b8401ac66d006b1e6401ac26f006b127c01ac35d006b0f3401ac073006b2b6401ac3bf006b03e401ac563006b176c01ac713006b081c098402995da00a60148035836600d60e980358c7200d615e803583fa00d656c803595ae00d6039803590c200d624e860080532bb4014cacb0053143c014c5d1005315cc014cac700532bbc014c3bf00530f3c014c3a700531e64014c029006b071c01acad1006b142401ac189006b11fc01ac8530bc500a657680298ae600a65658029958e00a60fe802984e600a621b802983b600a6429807480332b8c00cc01b0033002400ccaed0033014400ccacb0033143c00cc5d1003315cc00cc6170033005c00ccac700332bbc00cc0290033006401ac9d5006b282c01ac603006b174c01acad1006b229401ac20f006b071c01acae1006b0af401ac3c1006b151401ac061006b00d401cc039008b) (ReplayFast.packedGroup 6 0x8bc037c41f00df08f4037c19300df0904037c2ff00df09ec037c2cd00df2b5c037c0e300df049c037c00d00df0284037c27300df05fc037c2f100df0f8c037c27d00df143c037c3c700df01f4037c60500df034c037c3b500df2bbc037c29b00df2bc4037c59b00df0dc4037c07100df0cec037c22700df0864037c23300df1274037c43900df07fc03742ff883e0b4217dcacb0bf50bc6287856285cf15b415f40bd811202f61e180bc84c715b413142df951a0b7e36f82df818a0b7e56b82df949a0b7e1fa8aee85a315b42dc424d84263242117cad304272bb4109c44715c907b6437834883632b8c0d8c76703631d6c0d8c62b03630b2c239418195b606063ef829282a31f7c42a412b80461c82062c30d050902de34580b7816e078a05ac051056902ae1178ada80570d6c015c2d1005734ec015c3131a590076367801d8db2007605582f4801f2bb4007c50f001f15b4007c001001f2174007c575001f15cc007c617001f191c007c02b001f0ab4007c1c7001f06cc007c2a3001f2b44007c0c5001f2b1c007c38b001f02cc007ca8d001f0d94007ca4d001f2b5c007c151001f07f4007c445001f157c007c38d001f10f4007c301001f1484007c093001f148c007c0b5001f0074007c3b3001f04ac007c833001f003c16d412b95a604ae4b7812b8d3606c2007c6ed001f04ac007c00f030105462b681518c2e05465638151816605461c58151838e0546568815183960546576815190ba05465698151878205461dd815182f60546570815195c60546326815187d605460a8848a818b15b4062caed018b143c062c647018b15cc062c617018b2bbc062c5bf018b0f3c062c133018b11f4062ca8d018b0d94126402b8a1e00ae128802b849200ae1a8802b842600ae106802b843200ae37e802b83e200ae01580c5877603161da80c595c2031600480c58ea203161b280c5818a07b60f682df949a16820f6cad703db0a040f6c4b703db0b740f6c2db03db0c8c0f642c995da0b2628782c988820b262e882c98b8a0b2610f82c995c60b2622882c98a6e0b2657782c984c60b2616482df83960b7e0e482df838e0b7e0f482df888a0b7e56882df83e20b7e24382df89160b7e33582df95c20b7e1f482df8c9a0b7e1f582df81c60b7e15c82df825a0b7e13282df86061462169c64d05a72b84169cae505a7064c169c3c10a110b2618e82ba8557084437d42a995960aa608d8ae48533345414cc497062d0a3e139865c851b04ec146c85d051b2b4c146c0e3051b1a6c37f408381060a3604a828d81ae1bb2144c2d90513190416e428795a60a1e1cc8287850a0a1e3898287885a0a1e40d8287834a2282142c273069905ce0b98a8484ff122c572422595c6089621c822587660892060c4d7018109ee13984be84070ecc22b40b38c2e080a04fc127013f174404fc09f016702cc0984277881609de2bf85b8836f19b43cc40db8bae036e56b80db8b0e036e2c580db8b52036e56c80db8b7e036e57780db8b9e036e06780db81b606de0db86d684d319b4310403d807a078a12fc00915c90976577825d8bc60976201825d8b7e1952120c0e3048304b411ec56d0a09080e21085aa837f018c0dfc203037d08ce13f830a83b3076430a40cd81d60332118c4ef15b508be3ef83aa845b2b6c116c8610c2508a635f8229884208a607187e8844f2bbc113cad7044f2b64113c877066501be031806e843b2b8c10ecad1043b22d414c40f9888603e206fc52f0ca101160228ae280a3037c02841bb874606ee5a98ae4811f023c0dd413786ea04da008c01115c9083e40c8ad2839b073428541c183822b92105c7fb15b5081620f86ac806700cc57741a788862bb20ccc1a715c1063e0c7819883fb013c11441fb86f22b920fbc3f315b507d60c4865883c3185c3c1414982922bb20edc4210b49074e24b809683a30d9417f40078446001a0e1c05b0387040409441598312056621081598d8a049a09dc69d02770db456940239b92008e56c8023843a008e011813b9b2e04ee262813b85ee04ee0f7813b9a6204ee1ad813b9b2604ee263813b8a7204ee200813b98be04ee1ec813b8a7604ee214813b95ae04ee6d0813b821204ee1aa813b894e04ee074813b89b604ee0ac813b862e04ee24d813b89b204ee227813a836303442e4415982b206c60d8825c838310643f84007842e001a020c041077106ee04981bb812206ee1c28ae2835f2b940d7cacb035f046c0d7c21f001106ae57681ab89c20f7a01ec0430079068656581a195da068657281a18886068622381a195a6068608d8008833b21740cecad3033b2b940cecaed08b5048e57781238622102208fc11f024506364c6818d95a206361ca818d8d1e1b020c3c0430d6905ee4b8817b8c462b920bccae5086d0576570815d82f2123a091cae5024703ac091c0d70247048c3e04155949605564b18a8682a706f40f5415181c6054630b81518aea054625681518ea2054656b81519496054627986ec826f157409bc563026f0d9c09bc511070504ce576813395ca04ce1f681338886002200dc3c100370eec00dc01b15c5044e0d581138126044e33482488207361c00040f995c603e656880f9876603e622480f989e203e60a280f98c5603e60aa81f681ef31e407bc67d18ed031606b87e0818725ac36640c1899a))) (q (q (ReplayFast.packedGroup 6 0x19c08bc73d0f5d042e117810b95ca042e221810b8cd6042e0b2810b8892042e503810b8216045e3ea81178252045e1d881178786045e02387ae8217045c085c06902170d64085c69904e103e611780f995a203e633580f995b203e640080f992d603e605083b2805f08bc017c0ad005f15d4017c895005f2b94017c617005f0dbc017c713005f0004017c189005f1c34017c1e3005f02bc017cad1005f222c017c715005f1c44017c273005f05fc017c127005f04b4017c2bd005f1bb4017c187005f0034017c37b005f02a4017c265005f2b5c017c5d9005f17bc017c367005f00bc07cc1fb01f32bbc07cc50f01f30ecc07cc5dd01f306c407cc5db01f309f407cc0df01f32b8407cc579067102be11780af912a02be57280af815a02be30b80af86de02be00080af8aea02be03880af95b202be0c480af850a02be01880af911602be44880af8e2602be13980af81ca02be20380af838e02be20980af8cfe02be0bf80af824e02be00680af8e1a02be57080af84ca02be35080af80ba02be1bd80af900202be28780af92c602be4b580af85ea02be1da80af8c1a02be3e287ae815b2b94056c895015b09cc056c21f015b2b8c056c0ad015f1084057c405015f0dbc057c205015f106c057c0ef015f29a4057cae1015f143c057c7a7015f1144057c737015f084413340ad845e02b657280ad806202b610f80ad95c602b603880ad95b202b60c480ad850a02b644580ad8e2602b613980ad80fa02b605780ad81f202b61af80ad837202b656880ad822602b63d980ad835202b635880ad857602b610880ad84ca02b60ff80ad844e02b641480ad807202b608580ad825202b645a80ad815a0e1a113c50f044f1e0c10c41ff949207fe27a818e821708bc085c35f021720a4085c48d021716f4085c12902171e24085c10b0bdd06a611781a995ca06a638981a9831206a601081a98e8606a62de81fe81f308bc07cc03101f301c407ccad901f302bc07cc18901f3225407ccae501f301f407cc88b01f3224407cc71301f309cc07cc50f01f3191c07cc78301f30d6407cc1a901f303e4113c0ef044f2a14113c2270453072c114c80904531cec114c74504531dc42fa4227845e089e57282278e26089e0c482278f32089e28e8227845207fe3218ad681f308bc07cc03101f301c407ccad901f302bc07cc89101f31c4c07cc18901f32b9407cc27301f3087c07ccae301f3143c07cc64701f30d6407cc1a901f30ecc07cc78301f301f407cc28501f3222c07cc71501f31c4407cc1ff01f3086407cc79901f3018c07cc1f501f3053407cc51d01f319b407cc0e301f3039407cc21101f302b407ccad701f32b8407ccad101f30e1c07cc27d01f319ac07cc8b501f303e40d8421995b208660e582198d96086615a821985760866128821981ca0866132821995a208662fa82198e92198a0ffc36703ff1e9c0ffc55b03ff04440ffc7d503ff2b840ffc04b03ff018c0ffc06103ff016c0ffc06703ff146c0ffcad103ff072c0ffc73d03ff1ebc0ffc0810acd02be11780af912a02be57280af80fa02be44880af8e2602be13980af8a1e02be11780af843e02be57180af831202be32380af815e07fe54681ff950e07fe1d981ff86be07fe0dc81ff81de07fe0b381ff95a207fe15a81ff82260282057c22f015f191c057ca8d015f2a1c057c3b3015f03bc057c167015f02bc0ffc0e503ff1a8c05040af83ea02be15a80af839613a2050c213014308bc050c0e301430844050c3470bd501c65728071831201c61428071806201c644a8071912201c6139807187ba01c6062807195de01c656b8071949a01c628780718c8e01c65468071950e01c630b807181de01c62e8807185d201c633f8071857601c65688071839601c60dc807185a613a2018c03100e32b94038c2ff00e3168c038c50f0ba100c61178031831200c65728031883e00c63898031912a00c617f803180fa00c6448803180e200c60508031815e00c61088031824e00c601881ff84e607fe13d81ff85d207fe1be81ff85ce07fe0e581ff83fe08660d982198392086628b821984d60bc2050c22f01432b94050c41f0143168c050c07d014309ec050c1290143101c050c12d01430844050c5850143029c050c111014307ec050c67301432b8c050c50f0143119c050c5d101430ba4050c0a101a70bb41c840a184c60286374879480fb2b9421b4071845e01c60c480718e2601c6572807185fe01c62d1807180e201f61b2807d883e01f6445807d95b201f603e80a181ca028620380a18142034a03ec22f00fb2b6403ec18900fb1c4c03ecae500fb0bfc03ec5a300fb01c403ec36500fb222c03ec07d043302bc069cae501a7107c069c3d701a70844069c0d30433078c22040d395ae034e2cf80d38086034e25880d38fd60ae203ec21300fb08bc03ecad100fb062403ec71300fb2b9403ec2ff00fb01c403ecad700fb107c03ec89100fb053403ec12900fb090403ec12d00fb035c03ec0eb00fb087c03ec3d700fb2b8c03ec1e300fb19ac03ec23700fb029c03ec11100fb0ecc03ec36700fb19cc03ec5eb00fb0bd403ec6cf00fb22c403ec36900fb123403ec1bd00fb051c03ec74900fb011434c407195ca01c620f807184f601c62c58071859a01c6096807187ae0842037c27b00df0964037c2fb00df) (ReplayFast.packedGroup 6 0x2b64005c70b001703a4005c299001734cc005c02b0017364c005c4a7001701dc005c24f00170054005c4cf0017002c020c3170083185c020ca8d00832934020c50100830f4c020cf6700831c54020c71100830094020cad100833d54020c0c700833bd4020cae3008339fc020c04100970954025c04b01b3342c06cc67901b3022c06cc75f01b31d9406cc26101b3077c06ccd8f01b3112c06cc4d901b3091c06cce4d01b3152c06cc16101b3090c06cc3db01b3055c06cc58301b3125406cc2d501b31d2406cc79301b31a443cc404b8402012e271804b857a012e07c8ae0808308bc020c001008309cc020c03b00832b94020c19300830e6c020cad700830fd4020c56d00830024020c4930083143c020c06f0083045c020c0b300832284020c55700831c54020c7130083185c020ca8500832a34020c02500832b44020c57500830b2c020c04100970804025c70d00970af4025c1e3009703e4025c04b15c10106117804195b2010633c8041834601063af80418eca0106415804181b201064fe8041808203ce1f88a3a81a72b94069c19301a7185c069c49301a70a8c069c2a701a71dd4069c25101a70924069c70d01a701fc069c0f301a705fc069c6ed01a7081c069c00d01a7009c069c07901a7007c069c37b01a70a7c069c79b01a72b5c069c58901a706ec069c36701a70ecc0d84025845e009600080258ada00962ba802580760096287802580120096249802584e600960e3802581a6009639380258b5e009621c802584be009600f8025811200964508025816600960c480258e2600962038025850a009608580258e1a009633f8025808e0096160802580f20096012811986f6046614f81198aaa1622069c00101a715b4069c57501a7185c069cae501a700ec069c50f01a70024069c49301a701bc069c67f01a70394069c11701a72284069ca8501a7034c08cc50700fd045e09985dc81a708bc069c67f01a70994069c0e501a72b94069c19301a7071c069c56d01a7185c069c27301a72284069ca8d01a72a14069c0b301a71c4c069ca4d01a701fc069c15901a703cc069c35f01a71c34069caef01a71a84069c23501a70dec069c0e701a70fd4069c7cd01a70764069c04101a70d9c069c1fb095d015e2e78057819e015e2eb805795ae015e275805780ae0b62018c635006318b4018406f83260a1201dc25900770a1401dc19315c900c631a803188ee19da017c0e5075900265728009842600261178009805e00261398009801200c60378031855200c625f803184b200c6450803185f600c628680318a1e00c65718031834a00c62e583b28013084c004c009006300ec018c0d300632b44018c1c7006300c408bc02f022f09cc08bc193022f039408bc285022f096408bc1c5022f0f8c08bc50d022f143c08bc17b022f2b8c08bc533022f0ecc14340d38062034e01780d38326034e14280d384b2034e0e280d387c6034e0bd83c8807708bc01dc2130077034c01dc009007700c401dc03b022f00bc08bc273022f064c08bc285022f091408bc259022f228408bc1c5022f0f8c08bc27d022f143408bc50f022f0d9c08bc3c7022f0ed408bcae1022f2b8c08bc0ad022f19b408bc1a5022f042c08bcad1022f229c08bc18d022f17a408bc3fd022f062c38f410b880e042e0e3810b81ca042e023866e81a7084c069c22f01a70024069c03101a700ec069c02f01a709cc069cad701a7064c069c0c501a7042c069c39b01a72b64069c25901a72bbc069c8a101a70bec069c7db01a71f94069c3e301a709f4069c50d01a7143c069c36701a72b84069cae301a70554069c1a501a712ec069c19701a70464069c0e301a7083c069c38501a704b4069c69501a70b0429e40af8dbe0a12056c9630ded00261398009815e002201dc0ad0077034c01dcad700772b9401dc03b0495034e01780d381a6045e3f381179142045e12c811795ca042e0c9828481a70f8c069cae5090d02be56580af8a1a2b92056c0ad015f2b2c057c3e3015f2b9424340ad95ca02b621080ad806202b628780ad815a02be0ed80af85fe2a12056c02f015b0d04056c5d7015b121c056c1c507c501c61178071906601c60948071880e034a018c9db00e100be018802f95ca00be44a802f815a00be30b802f8aae00be01780af8ea202be4258a8c805f08bc017c365005f2254017cae5005f02b4017c617005f0dbc017c713005f0004017c189005f02bc017c70d005f15d4017c573005f00c4017c273005f00bc085c1e302172b8c085c50d021707ec085c0a902170294085c68502170534085c1290217101c085c3a902170a9c085cad102172b5c085c2db021707e43d840af912a02be57280af815a02be30b80af86de02be44880af839602be15680af837202be0fa80af8f3202be28d80718ce60f8a017c22f005f02bc017cad1005f0d94017c895005f2b94017c0ad005f185c017c36f005f0004017c575005f01c4017c189005f0a14017c031005f2244017c713005f09cc017c70d005f078c017c02f02170a9c085c0f902172b84085c27d021720f4085c5c302170b2c085c50f009708bc025c707009708dc025c66b00970d94025cad900972b94025c3b300970284025c163009722c4025c10b00970d9c025c83f00970444025c7d500970644025c51b0097012c08bc45f022f)) (q (ReplayFast.packedGroup 6 0x1a94015cad100571aac015c697005704ec015c493005705cc015c3b700570104015c34f005501061178041892601065468041949a010656b8041950a0106210804182e6010624c80418dbe010616f8041815e01065728041880e010656c804180f201061e38041876a010617a80419526010625b8041844217f2015c22f00572b64015c17300572a34015c1e500570bd4015ca4900572a4c015c0070bf900960008025801600963f3802580120096012802b884200ae015804195c201065a78041851e01065728041832601063ee8284805708bc015c03b00570094015c50f005709cc015c6df0057258c015c96b00570e6c015c3f500572b5c015c78305c100961178025801600960048025892600962878025807600964498025804a00ae26e802b95c200ae3ef802b84e600ae2e8802b8b7600ae317802b95ca00ae221802b832600ae571802b873600ae176802b95ae00ae21c802b842e060a012c273004b2a14012c1e1004b28fc012c149004b0094015cad700570e6c015c19315c9009611780258dee0b8200ac22f002b0d3c00ac5a7002b10e400ac68709c1002e117800b8076002e0058015914206ba005c22f00170054005cad100171c4c005c18900170094005c00b0057049c072400b845e002e0c4800b850a002e00a800b95a2002e389800b804a002e203800b808e002e38a800b8e22002e005802b95ca00ae287802b801200ae249802b84e600ae030802b8d4200ae02e802b960600ae3d5802b80aa00ae570802b839600ae2ca802b84ae00ae0e7802b856a00ae3d7802b812200ae3a2802b95c600ae038802b876600ae56b802b87a200ae1b9802b892200ae4fe802b8a0606b2012c22f004b00ec012c189004b0a14012c015004b2b44012c895004b1c4c012c00b004b2b94012c50f004b0024012c493004b09cc012c421004b16b4012c41b004b0dbc012c205004b1044012c405004b0784012c5d1004b087c012c451004b2b8c012c415004b0094015c06300571a84015c7ab005718cc015c1cb0057095c015c14500570ad4015c439005711c4015c80700570bac2fa4025845e009606a80258eea009656b80258572009652a8025949a009651f80258df20b8200ac189002b002400ac015004b1934012cae1004b2d3c2844015845e005600a8025912a0096389802583120096005802595ca009601d80258a1e0096004802584e600961428025804a00ae20d802b80fa00ae020802b809600ae0e5802b8e9200ae128802b856a00ae15d802b8e1a00ae108802b81d600ae132802b85ca00ae01580d3969e0442025c22f00971c4c025c1890097124c025c0110f31010611780418312010624980418d4a01063a180418c7a010607780418a4a01063cc80418f4601062de804189ce1452012cae1004b2254012c00b004b2b94012c50f004b0024012c493004b09cc012c02500831084020c36f00831014020c0ef00831744020c21f00831144020c48700832b8c020c3a100830844020c737008307cc020c52b008324942224025845e00965708025807600960c48025850a009600a8025912a009638980258016009657280258a1e0096004802589260096139802580fa00960128041839601063a180418b2a01063a4804184a2010615a804185760106386804184220106075804184ca0106172804195b201062cc804195c601060158041822201061d9804186ce0106050804192d61cda015c493005702a4015c0e700571194015c1290057081c015c67900571e0c0a74025845e009624980258f320096100802586be00963d9802587d600962cc8ae2802b08bc00ac713002b062400ac009002b124c00ac73d002b0054012c799004b081c012c025005701f4015c7d5005704a4015c12700572d3c015cae100570844015c039005702a4015c1fb15c5009611780258012009624980258e7a00960058025802a00963cc8025840200963d98025912a00965728025883600961b7802595c2009610f802595c600961f5802582da03ba00ac22f002b1c4c00ac189002b2b9400ac063002b193400acae1002b106c00acb4f0fa9002e572800b8076002e287800b8012002e000800b804a002e568800b8326002e0058015822e005639e8015914200562ab8015802a00ae284802b8c9a00ae5a78ae0802b08bc00ac617002b124c00ac56d002b2a3400ac365002b1c4c00ac0b3002b15d400acae5002b1e6400ac201002b081c00ac70d002b1f5400ac5bd002b04a400ac1e3002b2b5c00ac0a9002b293400ac5dd09f5002e117800b9a76002e012800b95a2002e000800b8ada002e2ba800b8012002e063800b8c2e002e572800b8076002e287800b8926002e139800b8326002e037800b822e002e450800b951a002e542800b8166002e389800b8e22002e38a800b86ca002e2ab800b81a6002e005801595de0056526801595ae005627580158b7a005628e801585b6005610380158f3200563cd80158e921b82005cae50017069c005c24d001708bc005cae50017064c005c001001709cc005c03b00170fd4005cdc700170e6c005cd9f0017040c005c50f0017045c005c8a100171c4c005cc5f001715d4005c56d00170024005c4930017155c005c3fb00170bbc005c2f700172b5c005c1d30017096c005cd97001712a4005c5390017125c005ccfd0017) (ReplayFast.packedGroup 6 0x1060128041819201060e3804183660106568804187fa0106020804b969e012e147804b8f26012e1c6804b84d6012e577804b8126012e229804b949605ba020c1c700832b44020c1b3008309cc020c5d100831114020c36700832b94020c737056100ae004802b892600ae287802b801600ae3f3802b800e00ae00a802b876600ae448802b8fbe00ae139802b8ada00ae269802b89ba00ae012802b838e00ae0d9802b95a200ae1f6802b888a00ae1b3802b8e6e00ae0768ae2802b0ecc00ac213002b0054015c00b0057224c015c89100571f7c015c50f00570024015c27300570104015cad9005700ac025c5cb0097024c025c5a70097132402a402b845e00ae005802b912200ae003802b84e600ae287802b8fbe00ae025802b804a00ae004802b819200ae020802b95b200ae01d802b81c600ae282802b8056013e15c804f800a013e132804f8516013e572804f8882013e0c9804f8246218a025c04100972b64025c0150097002c025c89300970024025c493009709cc025c56d05bd01061098041845e010600a80418016010644980418fca01063ed80418fce010644880418fbe0106287804180120106249804184e60106020804b818e012e2b6804b82e6012e025804f8126013e2e5804f8b9a013e0b482f4809708bc025c2130097124c025c38d009716bc025c36700972d3c025cad10097028c1fe4041842601061178041800e010600580418fce010644880418fbe01062878041801201061398041804a01060648041838e0106568804187fa010636c8041805601062e58041812601060d28041871a0106571804187762b92015c22f0057001c015c2730057143c015c00b00571f7c015c89100570094015c1c700572b44015c0150057224c015c0090057124c015c68f005705cc015c4dd00572b844b14025842600aa00ac213002b001c00ac00b002b224c00ac891002b1f7c00ac03b002b143c00ac009002b09cc00ac617002b0ecc00ac015004b2b64012c02500570ad4015c2490057038c37a40258426009611780258c2e00961d9802582ce0096012802b83c200ae064802b838e00ae0d9802b83d200ae568802b87fa00ae17a802b82e200ae2dd85d0804b08bc012c213004b132c012cae1004b258c012c0b5004b0bd4012c1c70d7100561178015800e005630b8015801600563f380158fbe0056139801585922b92003c213000f00ec003c00b000f2244003c007002b143c00ac3b3002b078400ac893002b009400ac015005705c4015c167005700ac020c7df008309cc020c34100831b7c020c28500831664020c2eb044900ae109802b845e00ae56c802b8f5200ae17a802b90160ee200dc213003708bc00dc5a700370d4400dc09300372c2c00dc6870b9500561098015845e005601d80158a1e0056003801583c20056012801595de005600580158fce00564498015912200563ef801580120056249801584e600561a08015947a00560158015950e0056240801589a6005626e8015899200562d680158c960056572801595c2005600a801b8abe006e0c9801b843e006e56c801b83ba006e571801b8036010641b82ec805708bc015c2130057001c015ca3f005728f4015c3b300570094015caef0057002c015c7e700572244015c7df00570024015ca4d0057292c015cad7005700ac020c4e1008306ac020c7a9008309e4020c0c9008307f4020cad9008309fc062402b845e00ae01d802b8a1e00ae003802b83c200ae012802b95de00ae005802b912200ae3ef802b84e600ae352802b901600ae572802b95a200ae0c9802b887200ae062802b88de00ae05f8040800f084c003c025000f2bbc003c00b000f224c003c891000f1f7c003c03b000f143c003c009000f124c003c273000f001c015c0bf00570324015c4d300571354015c32700570924015ca85005705cc015cae10057024c015c2df005725ac015cad90057010432b4007845e001e00580079122001e3ef80078a1e001e1398007800e00ae13c802b887200ae568802b8d4a1382003c213000f0094003caef000f002c003c7e7000f224c003c891000f1f7c003c03b000f143c003c009000f124c003c273000f0004003c02b000f012c003ca85000f05cc003ca8d000f2924003c055000f2b64003c04f000f001c030c4cb00c32b84030c96b00c31664030c64f15c5015624982de809f1e0c027c141009f08bc027c213009f2b64027c5fd009f17d4027c6d9009f0614027c37f009f024c027cae1009f2d3c1c6404b845e012e005804b9122012e3ef804b8012012e025804f8c5e013e02781aa8097143c025c10d0ba100ae117802b800200ae012802b95de00ae005802b8fce00ae449802b912200ae3ef802b807600ae287802b801200ae139802b8d4a00ae568802b8056012e264804b869e012e020804b838e012e117804b95b2012e005804b8012012e26e804b95c2012e352804b95a2012e012804b9126012e3f2804b8fb6012e448804b8fbe012e01d804b8a1e012e249804b84e6012e124804b8686012e049804b95c6012e0258055885601565728055883e01560c980558c3201562f280558f0605c2025c21300970ecc2e64041845e010656c80418d4a010656880418d56010634b8041876e010617a8041811e01065498041849201062fe8041844606d2015c22f0057)))) (q (q (ReplayFast.packedGroup 6 0x5bc0b8cae302e31ed40b8c16d02e310ec0b8c44d02e31bac0f4416f81de05be1d9811682db1174576416995da05a60b4816d800e05b6572816d84e60e620b4cadb02a904ae126812a82cb09041174163855208ba0b0c2c9045d044e089822e82bb084c0ae4023849a008a0abc1ab045d04de09b822e82ab06bc117414f8426123a010c021045d00e601c822e8237046c117406b80d608ba0a4c22f0293093416b408b845e022e126808a8033006411740f781ee08ba0a2c24d047d050612683168277093417b413985da08ba099c847045d0346068822e824b13841174123908208ba08ec383045d0466109820e822f084c40e410f834a08ba086c10f045d040e3d9822e82031e3c117406d80da08ba07dc177045d03e6347822e81e7084c0c240ed85ea08ba06cc21307f903561f5822e81a70edc11740c9931e08ba063c395045d031610985ea817f19ac11740bd8d5608ba057c6f3045d02ae38a822e81471c4411740998e2608ba048c2130131023e372822e80f31b8c11740718db208ba032c2130839018610985cc80ab084c2e5404d809a2bb2009c0590027004c094404d800e0136136804d87322b92023c2130b9500960c9802584e60096430802590de009656c802587ba2bba00ec22f003b084c00ecae1003b038c00ec0e5003b2b4400ec66b003b00742f5401b95ca006e04187c0801f08bc007c055001f013c007c047001f0094007c04d001f02ac007c3ab001f1f9c007cae5001f05ec007c713001f181c007c42d001f006c007c00f00c3200c030c23100c32b5c030caef00c31dcc030c64700c30f3c030c40d00a5003e117800f8036003e572800f809a003e1d5800f8fce003e055800f808e003e389800f801e2b6200dc22f0037006c030c04700c30134030c0ab00c30eac030c7e700c32b94030c06100cb0b2456c4061845e01861098061804a0186282806192de01864b380618e261d5202ac22f00ab084c02ac01b00ab011c02ac02500ab013402ac0ab00ab0eac02ac7e700ab2b9402ac96f00ab259c02ac71300ab185c02ac2c900ab0ecc02acad900ab14143d4404f8a1e2bb2026c00715d9009602a802595da0096012804d8c2e0136023804d8a1e0c6a012caed004b001c012caed004b011c012c50f004b0bf4012c22f004b02ac012c01b004b0154012caed004b1414012c713004b181c012c42d004b011c012c04f004b2a14012ca87004b0094026c365009b072c026c1c7009b0724026cad1009b1924026c6c7009b1e74026c839009b2cac026cad7009b0b64026c7b5009901561098055845e015600d80558ada01565768055808e0156389805580aa0186030806580ca01c61d580718c0e01c62168071806201c628280718f6a01c63178071876601c624180718b9601c60d28ae280cb001c5764061845e018657680618fce018600383aa80ab143c576405395ae014e0298362809f013c02ac1b900ab2bb402ac22f00ab006c02ac71300ab001c02ac0ab0049013e027805595da01561178055803601560dc8055800e01561d68055875601563cb8055951e0156092805589be01561b282d0809f013c02ac79700ab08bc02ac3ab00ab001c576404f8372013e117804f809e0156542805580360156389805595da009630b80258a1e00961d98024809f08bc027ca85009f185c027c713009f0a340ce401b95da006e117801b8036013e00380aa809708bc025c1cb00970924270401b8426006e117801b8e26006e003801b903e006e1d5801b8036012e287804b808e012e1d9804b9036012e049804b834a012e571804b86622b9200dc22f0037143c00dc047003704ec00dc7130037006c025c971009705ec025cae10097012c027c007009f207c027c55b009f1354027c22f009f13841c6404b845e012e572804b8276012e389845a803708bc00dc0470037143c00dc2fd00372a1c00dc36500370c6c00dc01b00972bbc025c61700971c4c025c04b009f194c027c649009f018c027cae1009f2b44027c007009f14dc027c2f9009f02ac027c607009f207c027cad9009f10b4027c65d009f2184027c03f009f2b5c027c289009f0404027c11d009f03ec027cae5009f02f406f404b8426012e117804b8276012e389804b8d8e012e0be804b8036012e577804b947e012e30b804b8a6e012e56c804b87661ea200dc0470037143c00d4047845e011e13a804784e60eaa00dc01b008f1aec023c0470097191c5724047845e011e3898047800e011e05580478ffa011e40f80478462011e56c80478c0e011e21680478036011e023804b8606012e595804b95c2012e1ce804b950e012e1b282dc808f08bc023cad7008f04ec023cb2b008f011c025c28100970374025c1cd0097169c025c2ed00972b8c025c50d15c9011e11784e0803708bc00dc13b00371c4c00dc417003708bc00dc007003708c400dcad900371c4c00dc81f003702ac00dcae100372b9400dc1f100371db400dc3b30037135400d4041842601061178041876601062218041827217aa01dcae50077019401dc3c70fa900ae023802b95ca00ae3d7802b876a0056220837a80132a140d040078426001e13980078012001e24980078a1e001e01d80078016001e3ef80079122001e3f380079126001e0038015802a00ae1d9802b805601065428041950e0106197804183c2) (q (ReplayFast.packedGroup 6 0xae2b6802b838e00ae072802b805e00ae027802b85ce00ae03c802b901a00ae18e802b8f060ee2010c00b00431f7c010c00700431f9c010c11b0043181c010c1890043107c010c59900432b8c010c2750043143c010c76f00432b84010c00f004315b4010c1cb00430c9c010c24900430084015c2d100571324015c4d3005701f4015c351005700dc015c0e5005700bc015c40700570224015c12700570b9c015c80900570034015c043005701cc015c4410057218c015c02b008b03843174037839600de5688037827200de3a48037802e00de3c1846e8043002c010c7790043072c010c7e700431664010cae3004309d4010c50f00431dbc010cae1004315b4010c3650043008401bc139006f0eb401bc017006f0aec01bc0eb006f17b401bc4510ae100861b28021801600863bc80218396008600380218fce008608d80218c0e00860c48021801e008620f802181ca00860178021880e008617380219012008616285ec8017002c010c61302c500660108019803200de20f80378ada00de01b8045808a013604f804d801e0136565811a808b107c022c4df05a100de2878aec80432bb4010c021006f013401bc56d006f062401bc087006f181c01bc303006f2bbc01bc50f006f00dc022c16d15ad006622a8019811a00665778019837200662b6801980be0066568801982060066034801995c20066031801995c6006605f8019914e006607d8019803201161b480458d62011608f804586ce01161d98045818a011609e8044811b2bb4046c455011b2b8c046cac7011b0134046c021011b0c0c046c293011b09bc046c1b9011b15b4046c05f011b2b44046c103011b044c046c7910295021e565811a80eb03c403ac21100eb117c03ac46315e1008626f80218ada00860dc80218576008622a802195c60086010807595da01d6173807581ca01d60758075809a01d620f80758b7201d60d08075801e01d609c807595c201d6271807580ea021e0c4881e80eb2bb403ac131086d01c609e8044809f15b4027c2b5009f0b9c027c2650c7900b656b802d831200b620f802d84ea00b6137802d805a013e570804993c206da016c41f005b15b4016c189005b0654016c5b9005b162c016c00f005b020c016c1c1005b02c4016c211005b00a45764011831200460b18011801e004620f80118ada0046008802d84ea00b6139802d968200b6027802d832a00b61cf802d95c200b62dc802d95de00b61e0802d809200b63ea802d93b606fa008c1890023058c008c41f002315b4008c011005b1f7c016c087005b2b84016c075005b00b4038c071011b2b8c046c2d1011b0eec046c513011b0fe4046c253011b137c046c4d3011b1324046cad1011b0d3c046c269011b1bf4046c103011b2b64046c073011b190c15d408789ba021e3f3855280230624008c1630023003c008c41f002315b4008c195002316e4008c07100232b84008c3c100230044043c7d5010f018c043c5170aa501c60c4807182c601c60078071883e01c603a8071805a01c6571807183f601c621a8071814e01c61088071887e01c6096807180860b9a027c275009f09bc027c9e1042900b603a802d831200b6007802d883e00b62b6802d811a00b6093802d825a00b615a802d85ce00b6006802d84ca00b6027802d8c7a00b6099802d820600b6134802d95a200b6350802d80ba00b60a8802d910a00b6128802d849200b600f802d80e600b6394802d805a01c61da807180e2021e5778087810e034e26983c480e30b1c038c26500e32934038c53f00e3171c038c0ff00e3034c038caf100e30834038408d81c60236072808d95a2023632680d4810f013c043c15f07c101d60c48075801e01d620f80758ada01d60e38075836601d60dc8075839201d6568807584d201d6326807593c201d60bb80758f3201d613a80758fbe01d6442807580ea021e57180878072021e09c808781aa021e09680878572021e057808784ca021e043808d8e5a0236092808d826e02362a6815e810f2bbc043ca4d010f171c043c0f9010f05840384075883e01d60fd8075896601d6198807580ea021e21a80878c5e021e043808d811a03d61df80f584d603d629180f5820a03d623280f588d203d610880f581ea10fa0bbc9e102ef06240bbc00f02ef107c0bbc66d02ef06e40bbc79902ef22140bbc27502ef09a40bbc1c902ef06cc0bbc1c702ef15b40bbc08302ef05dc0bdc17b02fb2b8c0bec1fb02fb01d40bec43502fb09ac0bec43f02fb1194082417b807205ee09c817b825a05ee16382b882ef003c0bbc41f02ef06240bbc08302ef05a40bbc58102ef06cc0bbc28302ef2b8c0bbc03905cd05c626e817188460b420b7c27502df09cc19a41698ada05a635b81698c5e05a627f815e82af15b40abc16902af055c57641698ada05a635b8ae482af143c0abc5d102af18d40abc5bb0c5d04962af81258c36157203ac3bb09f90156572805581de015602a807595da01d640b820280e32b64038c07100e901560778055902e0156092805595b601560ab8055876601560e3805580aa05a65688169817e05a65718169843e2b92092c0ef024b205c092c12502d305a40b7c0ef02df2bb40b7c00702df0cd40b7c27502df181c0b7c42d02df143c0b7c61702df09240b7c1c702df0a940b7c1c902df06cc0b7cad102df) (ReplayFast.packedGroup 6 0x1162168045801e0116576804595ca011601d804595de011643380458606011656c8045807e01161b78045880a011630b804581de011622882aa807f2b5c01fc083007f044401fc5570aed00ee56b803b95ca00ee0bc803b803600ee2be803b83a20812012c0eb004b035c012c211004b02e4182401995ca006600c8025800e0a4a00cc025003300ec00cc86f0033218400cc5d7003100ee003803b8c2e00ee149803b8a1e05b2012c8a1004b009419a401995ca006601d801995ca00665778019831200660bc8019819a006600780198882006600c803f825a00fe23d803f83b61ffa01dc42d0077002c01dc3c100772b8401dc751007712f423e403795c600de071803781ca00de01c803781f600de56880378e9200de4538152805f2b8c017cae1005f19b4017c12d005f101c017c0e3005f00e4017cad1005f03ec017c749005f229c017c1bd005f06640f540278abe009e0c48027801e009e5778027819a009e23580278e5a009e09680278492009e0068027804e037a016cae50885007e0c4801f8016007e563801f95de007e2c0825e80272b9421b4009801600260d0800995ca00260dc8009802600262108009880a0026004801f80aa007e299801f88a20842009c50f0027127c009c1b900270924009c01f00272b94009c00b00270684009c09900270624009c4e300272b84009c00700270d7c009c599002700ec009cad100272b8c009c09100270274009c29d0027004c016c535005b0024016c055005b14cc016c2bb005b03ac016c073005b0874016c7f5005b1bf4016c3670e6d004e0c480138b32004e57180138132004e01d8013893e004e1248013803e004e03d80138342004e01f8013805e004e02c8013802600b601c802d805a00de10480378f2200de56b8037818200de1168ad8805f0264017c03d005f258c017c49f005f0924017c01f005f0624017c03b005f0d7c017c599005f0244017c09b005f056c017c07b005f00dc017c02f008b185c022c055008b0aec022c073008b0c7414b403f813200fe01e803f92c600fe0c4803f82b200fe02c803f806e00fe30b803f80aa0ad201ec421007b062401ec0d7007b1c3401ec07f007b000401ec043057d00de24f8037849200de00f803780f600de210803786be00de56880378b3200de5718037914e00de0898037807600de005803792d600de5728037805e00de56b8037895a00de57780378a0600de3088037884a00de5788037822200de1d98037888200de1b380378bd200de0f1803781fa00de0968037829a00de0718037829e00de0c58040805f1084017c03b005f2b94017c02f006f1cd401bc075005100be01d802f805a00be031802f86be00be568802f8b3200be571802f914e00be089802f95ca00be1b3802f876a00be25b802f825a00be071802f81f600be1b4802f876600be0388040805b2b94016c129005b196c3ea402b95b200ae10d802b8b8a0342010c6ed0043043c0504019885a0066275801995ae00662eb801983da00f200acae3002b04e4570400b95ca002e0058aec80230284068400b8ada002e00580118022005600a801984ea00663ef8019910a006628780198f0a012a00ac011002b072c00ac00b002b10b400ac06f002b107c00ac56d002b005400cc0e5003303ac00ccad100331d0c00cc02b00330aec00cc1150033062400cc3030033044400cc25d00332bbc00cc4370033150400cc277042100560088015839600560058015885a005620f8015802a006656b80198032008656c802190ce00862d4802185a2008601f80218c5e008614182e680330a041734015802200560e5801580160056216801590c20056437801595b20056173802080230054008c02f0023004400cc27500331f7c00cc50f00331dbc00ccae10033002c00cc56d0033115400cc16d00332b8c00ccad7003304e400cc157003305842ce4011802200660058019885a0066037802a802300bc008c00b00230064008c41f00230624008c88500232224008c1950023143c008c04900232b84008c76d00230044016402f802a00be568802f801600be216802f80de00be00c802f8fce00be28b802f8c9a00be015802f95c200be0c4802f87821422015c0870669005600580158ada005600a802b95c200ae287802b82e200ae06d85d0802b0054015c0e50057002c015c42d005701bc015c1c700570b9c015c30300572bbc015c08700570cd4015c327005701cc015c16900572b5c015c86100572b64010c28b0565005600580158032005620f8015831200564428048801715b4005c00b002b09d400ac7df002b1f9c00ac007002b143c00ac11b002b1dbc00ac607002b2b8400ac599002b2b8c00ac021002b0054015c1d7005700ac017c1c7005f0394017c04f005f0b9c017c079005f1a24017cad7002100ae0c4802b883e00ae336802b8ada00ae09c802b81aa00ae071802b80f200ae15c802b84ca00ae0b083b8802b008400ac00b002b1f9c00ac50f002b001c00ac11b002b181c00ac189002b107c00ac599002b2b8c00ac10f002b09d400ac76f002b2b8400ac66d002b15b400ac02b002b2b4400ac139002b035400ac8a7002b038c00ac0af002b059400ac4f1002b0ae400ac367002b010c00a402b804200ae005802b8fbe00ae3f3802b8a1e00ae003802b823600ae303802b84ea))) (q (q (ReplayFast.packedGroup 6 0xfe080803f8f3a00fe200803f9b0e00fe097803f8ade00fe0ef846c806f006401bc7db006f221401bc189006f166401bcae3006f02fc01bcae5006f143c01bc00b006f005c01bc099006f020c01bc02f006f044401bc3c1006f2b8401bc8a7005100be073802f95de00be526802f951a00be543802f83c200be0b3863e80232b94008c50f0023002c008c0170023001c008c09900230624008cad70023020c008c02500230604008c613002309d4008c009002300bc008cae1002302ec008c3c100230e94008c1c30023019c008c76d00231974008c6ed0023078c008c11100231354008c0810023029c008c463002300dc008c2af00230ab4008c2a1002100de13a80378a1e00de19380378f5e00de02980ca805f002c017c017005f001c017c025005f0604017c613005f09d4017c009005f342c017c7db005f34ec017c099005f0624017cad7005f020c017cda1005f1664017cae3005f02fc017c50f005f37fc017c8a7005f00a4017c02f006f155c376402f813200be62f802f821a00be09d802f83de00be12d802f87b200be3ed802f84ea00be572802f8d1600be084802f9cfe00be571802f9dea00be055802f814600be0c4802f81ca00be01c802f827200be3bc802f9b0e00be67a802f9b2e00be67e802f811600be254802f9a2600be130802f861e00be699802f9b1e00be214802f86b600be225802f9b2600be0a4802f894e00be23c802f85c600be03b802f880200be24d802f9c9a00be2a5802f816e00be167802f810a00be1d2802f87021db2014c189005319b4014c0990053020c014c59900532b94014c0ab0053028c014c11100530ecc014c029005f0d9c017c3c1005f038c017c5e9005f16d4017c037005f0314017c1350c3d009604c80258312009656b8025810600962cc802595c6009605f802595ca00960058025802e0096009802589d60096376802583c600962038025803e00965708025827200964538025807200960e580258e7a00960118025822200961d9802586ce00960178025823a009622480258e6e00963a8802582ce0ada011c42d00472b94011c5b300470a9c08a401f95ca007e0c4801f8782011200bc007002f2b9400bc189002f124c00bc9db002f278400bc673002f2b8400bc50f002f1db400bc599002f09d400bc25f002f006400bc04505250016005800595ca001604c800583120016002801780aa005e0aa801786de005e5468017802a005e157801783ea005e09680178586005e415801795ae005e03e84ea802b015400ac00b002b000400ac155002b2a3400ac365002b2b9400ac36f002b1d0c00ac015002f099400bc099002f062400bc2bf002f039400bc50f002f00b400bc07d002f2b8c00bc211002f04e400bcae1002f0f0400bc707002f142400bc7d5002f044400bc389002f1e6400bc79d002f019c00bc45f002f118c00bc275002f1f7c00bc82b002f1ebc16e4005802a0016132800580160016003800595ca001600280179596005e3f38017905a005e00c8017885a005e56b8017803e005e00b80238c2e008e207802385ba20ca00fcacb003f1f9c00fc019003f2b5c00fcae5003f026400fc189003f072c00fc51b003f147421b4005802a0016132800580160016572800583120016002801f8396007e008801f803e008e447802384be008e3cc802387761422008c1c9002306cc008c1cb00232b94008c50f002319fc008c18900230ae4008c0e3002300b4008cae3002302fc008c03900232b84008c3c1002302ec008c3b300231424008c1fd00230314008c7990023048c008c275002322c4008c4450021007e005801f8132007e0c4801f8c2e007e156801f8166007e546801f83ea007e161801f9056007e56b801f8aae1bb2002cae5000b143c002c015000b342c002c265000b002c002c007000b0264002c189000b005c002c2bd000b185c002c573000b035c002c01f000b00b4002c535000b02cc002c173000b2a34002cae3000b39fc002c00500472b84011c3c1004702ec011c5dd00471f54011c11100470e24011c2110047016c011c06700470c14011c0a50047117c011c46300470604011c61300470ea4011c27500471ebc01f4005817e0016572800581ae0016345800581c6001613280058cfe00166c38005800e00166ff80058132001662f80059dea00160c480058cda0016453800592d6001601c800586d2001607b80058e92001639e80058286001626280058e12001669d800583ca00160638005827600160028023818a008e050802387f6008e2b080238056008e07480238046009631d8144802b099400ac00b002b2b9400ac1a1002b06e400ac015004b005c012c2bd004b185c012ca8d004b0d94012c025009f138c027c02d009f09bc027cae1009f2b8c027c009009f1cf401c40258ae600960d08025800e009657280258fce0096416802580320096216802595ae0096148802585ba0096275802583aa00960838025819e009611d8025804a20ba00ac00b002b068400ac007002b2b9400ac099002b062400ac055002b0dbc00aca8d002b0d7c00ac365002b0054027c7e7009f20b4027c019009f0a54027cad710650056572801589c600560168014809b3cdc026c255009b18a4026c60b0641012e05f8ae280930ecc024c4430093045c571404595da011657280458882) (ReplayFast.packedGroup 6 0x2600d80098422002656b8009825a002600c80098086002613a80098fbe00263f38009845600260e480098e5a002611c80098a1e0e32002c441000b0024002c7e7000b276c002c19f000b00140884009888200260078009801200460cf8011802a004600c8011885a00ea004c50f0013002c004c43700130ecc004c27500131f7c004c10f0013191c004c55f0013156c004c77300131cb4004c01100130624004c0cd00130444004c4210013002429940118e5a00460038011801600463038011808e00460288011885a0046115801186060046008801f8a56007e02a801f817a007e546801f82e6007e1b2801f8232007e2428336803b2bb422140158c2600560038aec802301cc065400980aa2a12001cae500071104001c00b0007001c001cae500070264001c1890007005c001c00300132b2c004c7e7001320b4004c01900130014004c50f00132b5c004c01f00131664004c01300131474004c6ed00132b84004cae30013038c004c0e5001300e4004c1750013229c004c0bf00130114004c1cb00131cdc004c559001325ac004c3b300130104004c5e90013062c0ae4003800600260058009802e00267aa8009802200260048015910a0056002801580320092004c00b00133d54004c0030013002400acf6704a9002657280098312002601180098b3200265718009800e002600580099eaa002600180098022002630980098fb6002613a8009830200262878009802e002604c80099ece00262ab8009804e0026345800983c6002611b800980520026071800981ca002600e800995ae002628e8009805a00261b28009949200260178009806a002607b80098766002600480158202005615780148013361c004cad7001313ac004c09900130624004cae500131474004cf6700131664004cae3001302fc004c27500130024010cd0b004334ec010c50f00433cdc010c007004337fc010cef500430314010c02100572b64015c28100571fb4015c4b900570584015c02b006f0c9401bc573006f15a401bc1e7006f0c5401bc79d006f1d240954035817e00d65728035819200d64588035818600d61b48035891a00d65708035828e00d63a48035878200d63b58035809a0442017c099005f0624017cae5005f1474017c599005f2b8c017c275005f143c017c617005f0154017c1e1005f0ecc017c161005f2b64017c219005f0084017c16b024500b6572802d831200b62cc802d95c600b613a802d8a1e00b604c802d951a00b6543802d8c2e00b602a802d876600b60b3802d82c200b60108ad8803b009c00ecae5003b062400ec599003b2b8c00ec007003b184c00ec275003b060400ec50f003b02ac00eca4d003b00bc00eca8d003b2a1c00ec111003b185c00ec055003b0ecc00ec167003b0d9c00ec3c1003b058400ec01d15b100a65718029817e00a65728029825a00a6376802986f600a656b802986ce00a61e08029949a00a639b802995c200a61d98029951a00a60b38029914e00a608e802980aa00a60de82b6804f0264013c189004f167c013c0d7004f020c013c53f004f2b5c013ca4d004f2a34013c617004f015415c40238016008e00b80239eaa008e00180238022008e572802386de008e10280238166008e02a80238046009e526802795ae009e09f802788a20e82011c00b00473d54011cf6704a90046563803480070554001c00b0007005c001c00700070264001c1890007000c008c7e7002320b4008c01900232b5c008c0050023020c008c02d0023004c008c01f00232b8c008c1e300231bb4008cae1002302fc008c8a7002300e4008c1cb00231d0c008c0450023008c008c549002300a4008c873002316342a740058032001656b800595ca0016202800586de0016059800580aa001609f800583c610da001c00b0007005c001c00500072b94001c00300231084008c41b00231014008c36f002302cc008cae100230154008c64d00230044013cad7004f04fc013c45103c5004657280118a1e00460f0801180aa00460058011802e004600c80118dee00464428011886e004610880118556004629980118e96004656c8011877200460e3801180f2004604780118e0603b2001cae50007143c001c00b0007005c001c00500070264001c0ab0007028c001c18900071664001cae3000702fc001c01100070064001c27500071f7c001c88500071f6c001c009000700dc001c03f000700bc001c003004f0254013c59f004f035c013c5d9004f12c4013c5ef004f07d4013c127004f009c027ca55009f1de4027c367009f0f04027c0c7009f1cdc027cae1009f00f4027c37f009f229c027c1c7024100fe003803f9bfe00fe04c803f80da00fe09d803f892e00fe04b803f803200fe3ef803f9a7600fe12d803f99fa00fe685803f9a2600fe699803f86b600fe6cc803f87b200fe01b803f9b3e00fe254803f861e00fe214803f801600fe00b803f800a00fe442803f831e00fe3ed803f831200fe2cc803f9cfe00fe571803f95ca00fe62f803f9dea00fe055803f814600fe772803f822200fe1d9803f886e00fe1b3803f878200fe1fd803f8e6e00fe570803f9ca600fe045803f92d600fe336803f914e00fe056803f823a00fe130803f81ee00fe224803f8b6a00fe6ca803f81d200fe27b803f894e00fe0a0803f833600fe3a4803f85c6)) (q (ReplayFast.packedGroup 5 0xa8c004c009001b082c006c867001b2b5c006c23b001b07a4006c0dd001b13ac00940098002002600380098c0e002621680098016002600280098aea00262b980098c2e00260048ae480070004001c0070007181c001c42d000709d4001c00b00070014001c575000715cc001c6170007000c006cae50013143c004c64700132a34004c36500132164004c0330013200c004cad7001313ac3404003800e000e105800390ce0022000c00500030004001c6170007001c001c00b00070624001c0990007000c006c017001b2b94006cad1001b071c006c0e5001b19fc006c011001b14cc006c0b3001b2a34006c00f001b00f4006c07f001b0564006c365001b09d4006c7df001b003421b401195ca0046005801184be0072007c575001f185c007c00b001f02cc007ca8d001f0064007c293001f0d94007cad7001f10b4007c303001f00cc376400995ae002656c800985020022002c00f000b0554002c50f000b001c002c607000b0cd4002c16f000b10b4002c7e7000b0014008c0310023004400ac1c9002b005400dc2b900370c0c00dcaef00371cb400dc563003716c400dc5d1003717cc00dc0570037110457240158dba0056568801581c6005657280158766005622180158096011a008c00500230554008c16f002302d41d94005801600160aa8005800e001619a80058fce00160b7800583ee001630380058a1e001602a8005802a00165688005838e0016072800587f2001621c800587660016124800584560016571800580e600160088005812600161818005808e001618d800595de001605e80058f1a001657080058ea20016572800592c600161b28005800a006e076801b95b2006e179801b88fa1ffa00ac04915c9003e0aa800f801e0056005801583120056001801595ca00565688015838e00560728015867e005615a801595c2005602a8015900200563a8801586de005601e801580fe00560ac801586ca005603e801582a20056006801584ea005600c801595ae20ca006c05d001b003400ac1c7002b039400ac22b002b2b9400ac50f002b110400ac377002b061c00ac37b002b078c00ac53f002b0ed400ac0a9002b03f400acaef002b042c00ac0df0c1d004606c801180c200465688011812600460e380118a1e0922004c00b001308ac004c0e300130394004cad10013000c004c11300130194004c0eb00132b64004c00700132b5c004c607001307dc004c42d001301ac004c23700130214004c10700130374004c50f00130d44004c573001310cc004c05500130404004c0f30f7500160078005886e00162208005800a002623f800988f60026230800981ce) (ReplayFast.packedGroup 2 0x2b94000c001000709cc001c0010007000c002c1930689000e0038aec80032bb4000cadb0003001c000c00b00030004001c003000b0cd4002c25f000b007457240038016000e001800584be001600e8ae4800709d4001c00700070004001c005000715d4001c5730007181c001c42d0007000c004c1b30013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1200000100000000110002000000000100020000200000001120200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1200000100000000110002000000000100020000200000001120200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1200000100000000110002000000000100020000200000001120200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 53, 56, 60, 93, 113, 128, 169, 184, 188, 224, 249, 252] 0x1200000100000000110002000000000100020000200000001120200002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

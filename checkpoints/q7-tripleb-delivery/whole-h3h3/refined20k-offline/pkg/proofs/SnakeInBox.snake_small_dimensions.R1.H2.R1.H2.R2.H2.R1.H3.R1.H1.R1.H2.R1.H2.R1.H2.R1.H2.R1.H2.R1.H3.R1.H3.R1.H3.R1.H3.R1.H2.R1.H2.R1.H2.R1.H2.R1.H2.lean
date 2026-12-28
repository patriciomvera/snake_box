import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea39471865)) (.fork (leaf 0x11518f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xbf57723a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xde1ac33863)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdcdb2362)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2c45682d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xce595242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23746689d)) (.fork (leaf 0x15623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1be36c678cb)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe7dc8250)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x1762b45588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a62cc49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043f861) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394568a5)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe2dbe24e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc1a833)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4346)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x116a2b)) (.fork (leaf 0x10f18d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10ea1b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xeedd63aa)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a452889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da39452865)) (.fork (leaf 0x1a228448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f23c)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3345688d)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4b81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdfdb836e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5588f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd259d338)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xeb5cf252)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc29833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b45582d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xca58d240)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1288a0)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1dc39867) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1a233c2884f)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744a88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd9dac248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba56d236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023f460881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12c828)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e2344678cd)) (.fork (leaf 0x1da1b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x72064)) (.fork (leaf 0x1722a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a472865)) (.fork (leaf 0x1a224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc157b2f4)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b839) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e440879)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdedb624c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f45688d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x122894)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x1d239c728e3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x112a23)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xee1d439863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x15222414809)) (.fork (leaf 0x1762bc5582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2644a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc8589310)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x14622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe3dc037e)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1942a845)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x144858))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd7da8248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb8569236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x2023fc7c881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xf0dda256)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1de1bc35867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16625449883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc4d82302)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43685d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ba3544e895)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe0dba372)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x111197) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xd45a1246)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xed5d3254)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744a815) (leaf 0x141852))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121812)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15226444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1be35c678c7)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x14a864))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1b23542c855)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2844e81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x85)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x5d03a)) (.fork (leaf 0x15229c52889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ca38c52865)) (.fork (leaf 0x14224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc05792f0)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b869) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0xf61cc35863)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda19431845) (leaf 0x12681c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2b45282d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xcf597242)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3546685d)) (.fork (leaf 0x15623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x129822)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12222408809)) (.fork (leaf 0x1762bc558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x2022043c861) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2dc578a7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf24e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3646b897)) (.fork (leaf 0xea1942a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1722dc1c837)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x124818)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023846c8a1)) (.fork (leaf 0x15e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11b806)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12b8a6)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22c454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ca31452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc3d802fe)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646a859)) (.fork (leaf 0x102a03) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de33c5788f)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4781f) (leaf 0x14785e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe05b9370)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc5582f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x123816)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb355f2bc)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14e29451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12a8a4)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61dc39833) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcb58f240)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x10114b) (leaf 0x1da394668c5)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc2a853)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbc5712e0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023c460881)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf3de0258)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7506a)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3b472865)) (.fork (leaf 0x16224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11e88c)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc4087f)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de39c5786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda19422825) (leaf 0xdf5b736c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d439865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd159b244)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xea5cd252)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10f1ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x120890)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec578ab)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x149862))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe45c1380)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21dc39857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee19c2b847)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd8daa248)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb956b236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf1ddc256)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11620c05803)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11f88e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3b83f) (leaf 0x114621440))) (.fork (.fork (leaf 0x104147) (leaf 0x17e2dc4f897)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12789e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xd55a3246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xee5d5254)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235469895)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2c45682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x10e195) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcd593242)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe75c7250)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac32863)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdc5b1360)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea394718c5)) (.fork (leaf 0x11018f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11d80a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf5de4258)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca38c62865)) (.fork (leaf 0x12223c46889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbfd782ee)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x134838))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xee1cc33863)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd219431845) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2b45288d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xced96242)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19623445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466891)) (.fork (leaf 0xde19c2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x18620c21803)) (.fork (leaf 0x1762b45582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c718c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758723e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2022043e861) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3945a8a5)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe37a)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1d42a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xee1cc1b833)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd65a5348)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023846f8a1)) (.fork (leaf 0x13e2444788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x110a1f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x12b826)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x1722c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea39452865)) (.fork (leaf 0x1a22c448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be33c4f88f)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe05b924c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xde19c17827)) (.fork (leaf 0x1de2c4578ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b817) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb2d5e2ba)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12a824)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439833) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ba354668c5)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb215c2a853)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12589a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbbd702de)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e478881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12c8a8)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x73066)) (.fork (leaf 0x1d22a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3a472865)) (.fork (leaf 0x14224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11e80c)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f44087d)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdf5b724c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b235462895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b44682d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd0d9a244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0x106151) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1d439833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x19222424809)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120810)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc568ab)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe45c124e)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe15c27847)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd85a9248)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf15db256)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3545a895)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12781e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2bc558a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xd4da2246)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xeddd4254)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe618c29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2f4588ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x121892)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1de39c678c7)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc638a)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da39471865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbdd742e6)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac3282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x110619268))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c440871)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12689c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1422741081d)) (.fork (leaf 0x1da2b45282d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142854))) (.fork (.fork (leaf 0x10615d) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1298a2)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x12622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c578a7)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe35bf37c)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x20230440841)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508))) (.fork (.fork (leaf 0xce19431823) (leaf 0x124898)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xf05d9256)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12e25449883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4581300)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x104a07) (leaf 0x13583a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2d44e895)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e25c4781f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x10d197) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x10aa13) (leaf 0x123896)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15629451883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xecdd2254)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcbd9031e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3946a8c5)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be35c63897)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee1cc2b853)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdbdb024a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e27c4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbcd722e2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf45e1258)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1722a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da39462865)) (.fork (leaf 0x1a224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc2d7e23c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3344e88d)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdfdb824c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc558a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd1d9c244)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227448821) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xeadce252)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1161ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1722dc5a8b3)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x128820)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xde1ac2784b)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239454869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd95ab248)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce39471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb9d6c236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xf25dd256)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12620c09803)) (.fork (leaf 0x1762b4558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a625c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc658523e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b897)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe25bd24e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd5da4246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xee5d53a8)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235469855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b44682d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xcdd94242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x138840))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1a233c668cb)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xea1cc32863)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdcdb224a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x11218f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11d88a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d82a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37721c3ce2108ce388a1bbc801152a1ffa1bac1db08950d9e3e08abf0f7d0d7e718821f1c650d7639e835b93760d662ff86d686af17f450543558b0a27fa1a3c9ff0e4216121a2c97712fe28241b483f4867b19ac555866c866f201c4048a1a866b1e04505432f8ef21fda196c39514d20e5a186ca0f03b60c32194c7f9157e1fda18ec9ff0e420c0a186c45b088d0c26319863b04dd0c162218a0e860727fc45d85848603080417287730ffd0bfe20b84190cd50bbe0a183b085db17ec33542eb864a0c840ff42e98dfe0b92173c7fb15761ffa172c80b100a0802171c58913fd0b861b98479087d0b7e2c689fe85bb19d4553866e85a711e423d86dc859703dc07c81fe859310fc163c2d905ae07ea162c2d505a607ea160ce4f1cbd098e1318cd4857f098c66942bb84c6334215ac263199d08961128bfc856708945fd42b1844a2fe2155c22517ed0aa61128bf4846f08dc5f742a7846e2fb2152c23717d50a8e11b8be8854308dc5f3425384a62f4214fc253179d0a6e1298bcc851b094c5e5428b84a62f22144c00b178109861308b6e850b09845b6428384c22daa140c26116d109361268b4e84b3096459f427f84b22cf212dc25b166108ce12d8b2e844f2c841138233162509de1138b0e84e727ec14d427193ee0a02137c675152a19ca136c5bb0b7a286a135ca090ece254c48e42698ece254c3cb4267841a14bc417852281db03b4500426599c61e04672426399960004666425d8dca1b9c37486eb040220844118a1a84ab018c02f406f968e2d240374253978a083c5e3423797c62f94300422997a6293c5ea422597e2084c5f9422397622ebc5c28a47170d002e5b9800b04be09845d5822316be2dbc5bf800b04c209345d58223175a2e4c5ca8b85170e2dec5b6826316b9088e5ce8b9b16aa29045ab400b84ca099c1308b7104be2d8c12e8b5304b22d1412a8225045208dc12982230016397472d8ad48017002c571422384462bc2129c25315f508de11b8b08845308a458c4225844a2ca212ac255166d099e5b98b8284cb098412f824d172e2e645c28b8716e62dfc5b78b6104c72d3c5a38a3b1691089e1138afd040e2bfa113c227160109865b2821116cd097e126825d16a1093612f8261049a08cc1138b23164a2c745888b13161a2c040738afe84c3096c599425f84b22d0212ec25d04b6095459a425d84b22d0a12dcb2b00062cb212ccb39041a2cea12ac225049a2c9a112c229044a2c5a114c23704522c1a11bc253046e2be2129c25304aa396c72c8ad284ab002c570425384462bba126c22504662c52112c229044a2c12114c23704522bda11bc237049a396472b8ad0849b002c56f423784462bb2119c225044e2c0a112c229044a2bd2114c2290466395c72a8ace8467002c56e422984462baa113c22515e6089c1148e531ca22b2a114c00b15b1089e1118ae6844b08941138e551ca62b32113c00b15b50896574822393f62b92005c9f715ad00260048a8d001508860048a8b0015087e0048a890015085e0048a87001508560048a7b0015001e0048a67001500160028a2b000d084e0028a29000d08460028a27000d000e0028a25000d00060008a230005083e0008a21000508360008a1f0005081e0008a1d000508064fe89f9142d07fe4fd89f7142907f64fc89fd142507ee4fb89fb142107e600589f5001107de00589f3001107ae00589ef001107a600589ed0011076600589eb0011075e4ea800a83ab274c00541d3939e002a0e6c9cd001507264e5800a838b238c00541c38f2a001a0dac793000d06ce3c8800683631e3c00341af8f16001a0d6c789000d06ae3c38006833f1e1400341998f06001a0cbc7530005061e3a78002830b1d34001417f8e92000a0bec745001505e63a1800a82e71d0400541678c2e001a0afc615000d0576309800682b7183400341598c16001a0abc609000d0556303800682a7181400341518baa000a0a7c56b000d05362b480068297158c00341498ac2001a0a3c55f000d05162ae80068283156c00341398a42000a09bc51f0005049628d80028243144c003411f8a22001a08ec50f000d046e28680068233142c00341178a12001a08ac507000d04262818006820f131c00141038982000a073c4bf0005038e00384bd0009037600384bb0009034600384b90009033600384b70009030e00384b5000902fe00384b3000902ee00184b1000102e600184af000102de00184ad000102d600184ab000102ce00184a9000102c600184a7000102a62428008814b0d6c004409986b2002204bc2ab00090256154800481270a9c0024091854a0012047c2a300090236150800481170a7c002408984e60002043c271000102161378000810709b4000407784d20002038c15f000901b60ae800480d30564002406582ae001202ec1530009016e0a7800480b304840004055823e0002029c097000901460488004809f0234002404d81120012025c05b0001011e027800480830134002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x27403c805e8913277450243e9941e11641f4440d841e1032243c94f12a212242434215842a224c473446f88de27fa2c6c20d0a4509a6002826885c30b84507458b8d0e071c5d88baf0b7216cc283810f13fd162618b8a6d0631161e35082668b0b0c6c51f83148afb27fc2c38a9905bd15de0c68a4b031d0cb61968a088137084404d4447888e283a21fc43f141d11262248a0e87630ec45054007800e1d1a2bac0010ea9085e10b89948ae3246c504456f928a282a2b6c94d141515ae4a38a0a8ad3087c4eb4567800a1e5a2b2c9431415126e4a58a0a8443088424d40cb819627fa2b1c58513fd15862c389fe8abf08442b74275800209d228ac0030a290e4e1c98a088abb083c0914361842a0d822adc2130c311566106805e818b03144ff40cf819e27fa063c0c713fd032606489fe8063081c0184399873228221cbc39714110ee61dc8a0a876f0edc50543b5876a282a02bc00300ad0fee1fd8a0c87eb0fd450643f987f228321fbc3f71419155e10785de87fb0ff45064555923a28222a9c91f141114fe4908a088a7b245c50440eb81d62802074c0e9140111062208a0e8a77168c5004539841a148a292c5a71401127e2ce8a008793169450043c38e26281214dc5a114010026004849e85070f0c1e48a1884b70a6c1418bb917762ec45d782230a4a0a0c5dc8223175e2ec45dd85b3173a2e845c58b7304b514964ff80ff17362e845c58b7304b50a0e14185250a720a0c5b9825b171a2dd414084df00de09fc11984ff04ee2c2c5178b0c8a730a0c5c38b8b16e6096a292cb8517162dcc12d4521855a0abc0fd451f93fe1c7429b82e28a3b28344ef83fa8a3730cc3408c348a3323643cd87fe86db0db40fd40ef81de2802264c2070f3a13cc26445179126226c50d44ff89fe2c7a1c3c3871c4d144e1c38e2485070a0c5d3406f80de2d2a26fc4df16b1144664186ed1909143e506840708320d8c1fd450d9ad222146b5450b99061bcc64245098f8e137401c89fe8a0f1a3c0e78201000a07fa282ccb5074632ca281cc8f1906299464245019a4e203469444199316106450544bd85ca12f410043b389a61f021d1ca050e6d0c8e2a8859c85130e8c507425f8bfe19aa129c1350482062a126c3b3141508de10384c8845320bc41581fc81e728040768a3f01e50896191831f1431002e1148501044a08dc12c8be104a6002c5b9824d16f60a241118b8e80170a24111825f17262ea40058bc28a0305b46054229983a306c28082291819140612c8bdd054e0acc14fc16d1811096614f850105062ea412c825f172914065df8283174a2e6c5ce8bbd176229245d7428384b22e445b9825b844e2dda12cc227049a2df2113c2830a02140c12c825b09fe089a281c06f1699140626f8b5a89ff2c6c27c8b1c89fb32fc0038cc089f733bc0028cf089ef33ec3d38cfc89cf139c5008d9706a63652273cd9511be365a230c461141237e44bc8df688c337dc2048df8870f0e1c71184611c410e1e5048386850b38fc1108e4084c3391c0048e4884bf09345c0826109be097c5af424d850a139c037824c89cf137c5ae416d97fe30040b68a0c84cb33941328a0b0532338a270c5ff0e5e1b7a11dcc830476321226fcb5501022d5a265cbaf1762173c2e48200898f34846988d331a4e34a468d8a711a2d13163d088bb09a21f02261c4d911760d9a260c21103fd12fe14882ad04e912f63b287c889771ba437382e48973205c50d44b78fee200427584b50402204450d44b5901e12d21e9cddb07a6377225ac8150401055633781550967048410044b19412247455b891e895f12b4380833682ab19ac0aa866e895b1c0c38382e489571cf42fc866a895311845044445888a283a253ca010e6a1672046c311011a0c5a252c623140911864d18461141d128e50085a1091a12862d68200893b162c4ff44999412101c1b58392892b0e041bf81fa8927100c2058a188923207c4128200891b28042d081450b39122e48c8a088913172c2e68a1a890f25544a8894f12a608042e285c7143512166ed89571bb910262048a0c890728341fd8a6f07e911ee1dc8a53076511d646588d714350dd623e837488e317442e98a1a88df14b42c2446b8d4e1a94233c79f03f9117637a86ef1435115e17282010eae1f1a229c5ff1415114637c8a1a88870b6c1f3443593fe16ac0a0858a88670b943e144319872313a115cc8304563212216c5450db903c60788a008857281430d8712885328341b9841507fd109e3bf898906510e961b283a4884b28341b98187882e0ffa0bfc17f030e1f021adc73d0a961ab41ad4421928e2aec4a5440d8bce177a1f9ca0d07e629f41fb43ff87e628321f8ce0b042e38321d5c8bb075505060a0814b0b510fa61b4844887cf1e6c45643e19ad20c9c6b543d79bb637744af896104010f560798a00879b0b3c2224345868a2832040c0810aa628021e3cd431aa90efe6d082151b450ea671683a8877b1dac50443bb86e610fa1d7ca75088d0eb61b4844087571e6c56388ac86bf0d7c71b43a986be38d21d3c951129e286a1d2c45908910e8e2248a61087d0e864a48a0a836306c40da87be872b06640cf87be84fb09f41ca439d8dce1b821cac76f14110e3e22f81db08890e3634f85de8717117c222435993860d6217cc2f714d20be21c4cddb0782)) (q (ReplayFast.packedGroup 6 0x126c0af86728f0f36fc6e846fb8df6080208ac25f0bfe04523c2cc330d1e30d23c1cc5b18c51e062f986df02ba19ca3b9c14704011dbe0998204842b05343788337042a286a3b6cc830df632123b4c133072d1d9636e81570dad1d8e3b6811c8ec31fec55c87fc8eb313ac3fd475798661a1c61a475599ae09f466c47539b120d0c6c54115822a19ca3a0c5bd0bb2170c6c085c705621d023a4c6e50e911d4610084bd0eca1d3e54887c68e9b13d450046bf8bda255429e41138dce1afa087cbb1175e043c08981fe8e97155c0fe47498dd6286a3a3cd611ae51d1620a83fc8e870b94100877310011d062e88db50e721cfe6e1873b9ba6378a39cc4e705760d7c27d829f0752098239bc28303fd1cce37482008e5b318c63b460f8c1e2832395c7c315661f12393c4f5084d1c6e29a885e8e27134c0fe47098dd2152436e47079402236c500855109ea127a382c9ff09aa1f0c364811f152e1272381c52b0a711336266823682cf17cc37386de82b3059c0ac86de8e031dac08ec7c1023a1f2237fc4d50b5a127237aca0d080e120a2a3ca010b56151c29d46ef88be110236ac4d912ee1f02369c54d0a711b364ff88c309b227fc29b87270ac512a62ff855113861b5a234c46909511b2608f811d0ac11b1e50486150c59195e32b83108d8b1c6c21546c383fa19ec11b46c18dbe1b742f9854505c91afe2fb86de8d77020403d849e8d7310641fb46af831a29340c946ad84f60c8417d46a38bbe06320c3c165030d1a66507847d0511176e17286f50bb51a56507847d071d1a4e2a285ab0b511a264c4825e8d03134411b467b8c4e18940fe46758c520fd2337c16903f5195e040807f093d19263968739074d18fe246829b023e1852210c421141505563fb87fb033e055230fc6210c3e07f231dc5450de21b6231bc4d3046d18d6093813f0ab918ce4ff871d0b5614c445d82e28c6328244d9876b0ae1103630f840c873b17dc1ce462f84020b943ba88008c5b282429f85530ece17b4100462b91d623b40fe46238ebe15d230cc5450dd2185e3708aa90db914a63ae85288c2323ac308461592a6255410046138ebe14a2308c7610a51183e1fa8a5907f90db61b5836c874b0e94507460d941e117c35584448c17283c22f81df08890e3e1c78a0e8c13283c23e843f0c0f078c0f081fa8c0b283c22d81dd0881180e13c82748bcf04f42ae437b86fa0dec0fd45e5831229540c545e18326177e0dc81bd03fd11ee23d8a0a8bbb2a3c4ff8039117a031c03545db866e1bbc17245d99ae60f82064c9ff019e28e406445079a5634f227bcd091a310a8e6848d1c84ff09fc15144df990e326226dcc5f18e5125e62f8c7885530aa4627416d82da30aa230cc1118550fc60b68c24871b30446124387870e13dc6444387870e137c63a4387870e136c63043878552118462842a985420aa461d42a182da0a846134255841a004c162825482db0a2c0b68c1285831a1c0e38506854f1894476820f0bf617a41c6429d892e0a72113c227054d08ce1138ba104660fc45db428b844e0a2c1608ba2857f0afc1c344e789ce0e1a2ebcdd91bd117566eb8de88ba737646f345d19bae379a2e6cdb71b91171e6db8dc68b87361415a45bd9ace35e22ddcd671aed169e6b28d768b4b350c6ab45a39a4634d22d0cd251a69167e6928d368b3b099468942639946098a2cdcca504c5164e6408c928a2731fc64945059902325227fcc5718d5002e0058c468567002c62242a797420a2a113c2a7044e2de2153cb751719098671c8260853f38e471e425984b230ba13bc2591859002e12c800b1861096e13b8c1484b313fc14f82b3054e096c12c8bde89ff09dc60c44fd84ee305a130ce3b04c10d7e717835e870f38741c344fb9c32144a15fcdf5057d139e6f982be857737bc15d42b59b260ad2158cd9105610efe6c783bf09ce366a1dfc3bf1b4d099667082648557337c15542a599ba0a92151ccdb0545098e6588262851b32bc1464281995a0a0213fccab04fd13de63884df98ba136e6268461986e0aa661182a182da303a145cbb5046505b61f8816d05520a845eb8bb3051505b60b68c0287e32e7c160cb75171101be586806e850b2c2c0374261858209841428e4484c3098472642c185820fc41428e4287e3098472542bf857e38242308dfe857f0fc470942bb8576381c2308dfc85770fc470842b5856a139c6cf42b5877e36aa158c2b109ce3672158c3bf1b51099615882b504ca33b215ac4fb19f10ac627b8d0485570aac158826519d50ac627d8cf6855713dc68142a5854a0aac1328ce8855713ec67a42a589ee3402151c2a3054a099467342a589f633ca151c4f719fd098e13182a30a0a32f2151c4fd19910a3615f828d0a0a32ea146c4fd198d0a0615d82810a0a32e2140c4fd198909fe15a827f0a0a32da13fc4fd198509de13b82b104b62f6c152427782da301a119c23305560a8c1468bd8846705b4602406f8502137c037827f046609dc27f437989b600e44ff436f86f2282c1b788ef141112e670084191c0512de47885e90d46155a1a9c8df06a6280225ac6e50dd21bac37384b70eea080427587fb096a12e2164ca0f08ee0b222c8ca0f08fa0b22091c20f02de04f4091452980021e8c3bd87548a470834294852280bf0834030805e897f000425f4079841a) (q (ReplayFast.packedGroup 6 0x1be410a463b9402192431f45cd92560e9c30a892f0c75167623e8656856b16742e642a5856a1732140c2810549096e12d8c408eab096462145cd90ca1732155c8651b890996155875504ca345247fc2ab1a2123de1558d0e8563360c15848e7883228323b8c0c311cd15d63b885748c0714840fd836d0c051e263c48a0a91c3230c47b4863940a1cd41e148158186218a369c09f1029061e0c38a0c8c6b058431a4529905614a2309c8eb0c250956006825489a7010c47044c9906e1b4a1e0c4d309910dae1ee83c0859b0dac1668279097d23f634d85270a8214e2308c82b0c21118627e846091f3283c24a844091ef14dc47848f58f660fd2479c4d50f8d09d624a827491e31dac4d9885e91df0dcc50548e99b020ac2473ca090c2a17b42b848e5835a0802471c76b0da903be50080ef146203c22e3c59d0b8d238604f81630ff1237e2428a0a90d30a8443484310f1a307a138c27d04e1219e6b783bf90ce35fc1df47af8cfa1eba46ec6a70d4a07f2080c021003e2ec45d7810f020227fc42b8a0091a712842d448cf87120f5c505475b9a4e203469445758c561d6c2ba48c99a4e29c469444678f42119a223ca0f088229dc22348c791b21fee27a87fa918b277c50248c19402236424f48998dba2a9436d420b8a561a6c45c4051840a0144105473f98de144463b8c8a876b282c20b83b514da226231bc9ff170e18da1dbc2bb10ca1cfa0cac037037a0652047c3b1011e0eda338c5f5131219b45568670917f20cc41b81fc917320dc2a785388dfb320c642850b0dfa286a45ac0fb01fa0a0c16547b3880a1eca281cc910a0631bc63b461d8c2a126a301c291059a180a267c4f30c3a133c11b48af8f2a1db410044c98c3a1322452c9ff117613642b0455980f6156243cc09d013e07ea1e0c3c107b6282c0ff895f10f1228e6b98de31b02374c158889f90ca370a44ec08105f5226e03588909133282c20b83b6879f0f3c4ab8a0a912b09ec17a489381d229140754891917a22cc17b488f8532161217dc31714d60c5217ac2fb14720bd2445c7310dad15ae505856d154e15aa442c07f062d220638e85370ac504fe09f83b090f704ac10248798006080242cc77d0ae908f64ff8111047a0312213c8d1084d2156093884f84820812311c79f0c45092612482048f2f02040784791917a22cc179431d93fe136418e41cf837a15da076c0ed009a03a20d9c7c9023a06cc10041c7986630d40e381cf03fd16ae1a7807f062112862d584a08793280414d8a9d0791019610280650411093630085ff04991d4e27a829a8e6f03ec07e8a18875b283c22c83ac8c17283c39b83810c16125239bca0f08be111c22481dd0589182e162860a8c6f088c14588191735188631084f10c6d0bc639b82f08e7301ac42c84650e6f29cc179405b94160ec41dc805b0e6d12e64c288090ec10fc64ee8a04850b0fc4142879687e328241428dd50bae215439c42a98972307c4ff8791170e0fc4218884b05511d061428753109e34cc6a08d2d0e81170e14287388b3b1d4c2e143bf8ea60efa27ec4b909f909fe3aa827e854b1d5415242ab8eaa0aaa13bc7550b39096e25c827682db12e412d406f80de12e40b642598972096243ac06f09720fc21c3c06f09720e1c64c4869897201bc15442a1897201bc150428b897201bc1454223897201bc11144ff801613fa273c28509cd0afe14282be85770a1415d45cd909e17322e3c84f0b8d0ac63a982b0856b1d4c6c382b490cf213c6d94865909e36d214ac2950621011e0c580470321218e50080cd09d2128a19aca0b040218543ba83a085330a6419a48618656024c0ff485d941a107c0b883fe90b713d44c487f68667320c11c8c8486570cac1998a1890b301ac23282f090af2ec42d98bae8f2735241f0879290ab378c6f284851b9a37423b7c4650edd214e36c8aaf0dad1e6639886a7044d0f463cc879d03f90ace4ab83d11415002e25c82b300161e3460f400b84ee002a427ca0d1b5a0dbc6d744b997a604d45ea428589722832037c06f0f2227fc26e82848ea7362c6c48753118e27fa426c54b0a71212e28d8c0c9093282c14b84150761210601a8407107f04cc0c5403d807a00cc01843a5941e11dc1d2483b92de25b4100478f867e0d0450c46ad8f1e1ab40ff48298102154418a482586a6235418d482189de08da40fc28f0642161240ccbb101fe2eba0d6c1ad0935205e02188d914011d8e4598762902b01143fc4813937a271c22447f9806a00c2316c8bd115906d650482010c5a1d9c0da87c88feb27fc2d684d50dfe2a5c2b045af8b5e16c450d46ff8dfe27fa292ca010b56151429247ef9402080427584a28fd728042d585450a751f8e3e387c909ba10240c5458d8a961632204c979081228220d7c7c3035e1f022dbc77b03f9055e0ab866c835b06b42b245b58b6e16d450d47df880e0fd2036c06d03fd1f2e33c85f304dd1d4617287508e8334fc6a98d610e811ede17282010ece1f223a7c74f0f911ece2008a188f5f19e410047979baa175c39c8de31bca0e246e58dd08edf01ac3b7479599061bdc64247939a9a10b66ae8d6e84670b9425d842c844f152c36b4223844e088c1194791850a00e403740c79a16346a020c0cb0082031a3c7c067064a0be23c6cc33038230d23c5c1ff0bbe00dc35747898bea) (ReplayFast.packedGroup 6 0x27ce68b850113e51926324828b0da62e1251ac21303fd162e21888690b1630ca519cc9f05190a5623b81fb058e0a52518cc3d136128be3c288ae94572e144ff8c0d086221a43ab84ca85b30b0461a407d85b201f234dc52f0d3526f669689bc9453084c48d45238a82148a513c26d0c2928961c68430944707740ef81fa909b00e43e0469b8d362132133c69b04cd12f646184bc8503326c1408d0a94431a9c2c64a1f829e217a50ec9e91bb9285e2fb89550bda1b9c2ad4a1588623192509c5df0aed09ce0468311053209ca508c43109b5281e4cc8c8b08620ccc0e34a039a5a26f46a64789822a1e224fec615074127ee4af89f9800a22ba4fbcc33186a071c108868e93eb356463d84d7193e0a3447b8c771916168468f8c9b1a620a044d68d0b0b4a27ce68d8740933331944cc49f1800a132a4e4c9c9141527be1408c6519362666637873f18ee26624f6cc9b0501239614883108d9b27fc38e86cc8f131e2447249eb8ba2227c39dc73b0b8527a61ed83dd03fd279e14c8310897b0b9425e49e589aa1f0a3e5c72f0f95278e6ed82b31bb927866a78d5d07c235ba256c07501dd04a60f0812885d312b4174489380fe224a48ac4e5122920ee41d8a0893af13dc28349d5912628023f7caa90fdd274e50482010c2a056c25849c7983e271a4e8c8d91159273e08c82e2939b09141e149c790ea271a4e5c1dd102d27263c084e1035a1dcc36b49c78862212c43447ef819a03744ac47eb8fd61fba4c8c0c301a225622c6c52d0b191a1e34386708d1f1a1c347820092bf320c11a8c8492b3282c30a856d08421dd42fb8200923f320c6454817824e1572395c6150bea0e8225ec72b09aa12f20abc15d02ad145628a8200807700cc01d481191b2110a368c95912ba286a367c8171159159637486e70e92204410044fb8da21b3c2b243a989f60ea2366c5370d9a26ac0c545e79322257a2ebc5e70bad21a64c88b7310d10a162f382848e83247c2f3874085532dcc4c882a88b87179c2e14507923e141a2d2c91f0b490f1e48f83c680df2dcc037487596e621d21c3cb7313220e1a150cb730541088e5b982228863264421844ff932213fa005c9910016315c636435f8bce0d7a1d4c5e7075126f648f8d3e936b264462a49b19322314a4d6c91f1a8126ae46184dd0ac5269e099845b073514563ba862f15261ff2257c5cf09aa1452226ca0f089a11b422442e9895e0ba419b403b807600c24d2ca0f0892298c220458f8942163a4d1ca0b0bea255449e47338dce1cca41dc13308b60e4a159c2b3042220ea4cdca0f051207741634999991a316c26d499784622862271c4e30999265646c892a8ea7280446c87529327152c3d24155891a0552464c8c91a2d179e2f38a0b1c52271471545e79c52120471542df98fa140a11cc2e3151e0b7a11ac239046a07fa094c1290bcd26466248c4b0d571aac502498b86de247249fc93f0b2522a646188a892ff227c6e947a58f461e940fe497b98f60a346478c9e8cdf05ac3374979916e217a26fc4df04fd133e3d284ce92e726243ba87a509e61ff24b7c7750ff925a618c8a430635258e17582cf05f9257e5b981c7020221a20e1c36908b61da20d5c1ab038615aa4a6cb7314022e7440c82a08c6f10241fb428b96e60a2c31b492f98ca31dc49743cd88fa0f324a5c8d91005252647b8d1e928f11641b483ad14c611223b4ca09080e1da21c7c47d059e117c1828a85071d01f603e8310928b1a7c35081fc92870da42c9493f8d562812145c28b0446215c5ce48a989a21f1a1bdc8a9093d04fe505837b052e04fa3d4c7a90f56158a49ec3a1157a126a254c73d095124ee01c87c6927313cc340493780fe0c4a49ac2811916326a189c31114e60c4a3aac2eb103e0c5c03a81fe85031d54140427f8eaa09fa146c7550519166e3aa859a84c71d541314933852e0dda2ebcdcb14160aac6e982850bae36fc2e18dbb090a378a0aac8d902a9088622a822088d71e84235404f8636013c18843ab91b20eaa3c1c9dd141d017e0ef82d900f6017a26bcc8f0a0614443c1435788ee0d5a1e7c2e5097a135c39542b3879e0acc0ff436f86de2832498c4ef0d0124be1158c8a8e0f1c1c39e8a00925b282c2b28ac90add24ae459879b11591b1634b8a050e5e1b121cfcdcb073e3732494c73d0bfe1b8a1b5cddb1bba25841b54745941a1d1452b842880bb01741dc492791a20f9a248cd27092234a2492c5fd0aad0bbe505842305dd172e2e285cb07ad1d566548245194d09663aa8259124230a212cc259188124866198c3514ba307a48fcd3b1a720b421b5cddb06d6377229ec53d1592122a48ec6751409246e2dc85bf0401239e47383fe9233297c1014917807209040c945dd8f8a17743e442ef941611e417749158f42133243eca0f058a1bba3a2c3730e8915c60b586d284ab21e412a4553941215c455a8552837f020414c887d069e0c420ddc1bf03762862489c52d0a71243e6068461187a30fc3c68c1f0719242e4e284770ac91a764dd869d02261ccc36f486589ea2192482c06b0409240e3af86d490cb1cf412f4657990608d4642446388c608822c9ca0f08b6111a282c5930a0a320c6428c7b14ca31ba0a5c5610296158a0e9c48b03a61552324cb9b16e6088a31fc61905ce0b942ed85f70dbe24dc4998328842b)))) (q (q (ReplayFast.packedGroup 6 0xf7c20b8a0b0c2605940d181a70352155c2bb820d0d4e244c24a8081004a03a225ec7950eda1bf44b884bc90ef31bc6f5850102ca0fd443b84071a0e202c4028db9115e27d2441c16510ee0f8c284857690ef059443b83f48aaf1cbc2ff88b30cf624c431581fd11ba155c4e681350322064c26e83bc82ab280439a88d902a91c6e1728973040104160828a0d140a27740ed838e8d1f23fc68f407983c601e2125c4ed0ff9088612582208d1317cc373891a8c470e0424a8559858e156227bc33706ed0fb6441871a831b0b943a184ed0ec104165068623141617fc08282410832281439784f706de0dfc1c083eb07da0f7c309892b147a2364500887900be1254103803500622374129818d09f21d2c54d866c89ef188c5058a0513ba1cbc2ff810511661dac5068419118a1e6c309892b08be0b3c22384f7051227243558523138a1dd43e687e70dbe24ec34481570cda18a4100811b0d1e0ef42bb49e1854e07f240bc3a7143625c42aa474b8cf61d2a369c6d300be07ea3f9ca9f0dc1188e4628a0d140a2a0423b82cf13ba0a22306c169102d141e315862303f913de33d829e820b28143cd8105116622b44ff827f149227741a98a0d0832249c16784f7059e28344628a8108ee0a2227bca0b054e17fc30981fd0b0e020418c8a7d062d041650289dd141a04140ed838e816b02d410041059556282c502879b13b2276c4ee88b3115a283420c88c50e5e17fc082836f07da0f7c465861309ee02fc167850308420e8424087e70c1a1a24291867a8a0727fc5338a6889ef27fc2818a0b0bfe1cbc27b870f0cf611bc11c894709aa121c2bb833507421f9c34344f7941617fc27b4503941617fc39785330a5a19ec27bc689022a1f9c4fe435998de316c60f8c0d170a0a2c1c689ff155d0416459879b156630340b68259183e30a45c2828b071a26ac6348c5b18c631f4281800b0a0a31bc63b88f1051a09945068419116628144ff879b115a2aac1ac8d591416277470b8d7b1bd61dac462850113a22e742f384db0fe6345c2d18c9713da041447f8d0d098e346c2d289bd136a35842de85d911d20a942eb83bf13c2141c68384f69567274450047f38e5e29bc3eb87f30d1219d443bc4090f911df620484c486b3282c4ff8a730e5e270c2ff892d0eee1df443b867b06b21b6408a867311ba1c340ae84d102960802555ca0513ba28344628a8108ee0a24167437588be0b3c1ba490b89022aac4854aaf8bce136c0824aad878e26c452e4aab85321b5c0408318910b11f44424a7d890229f2553c1fd0c5617a4245499f88d2267c2234aa18cf62a840fe4aa5848a2a4a550c4f30e5e097a54ec6970e661b2a54dc5230d1d27265058289090217fc496429f94160a2434c84810e5e097c2ff811509e618ac46e89c884c30a7c1304a99941617fc53f47ef94161fbc51e4a9793ba2812549ca050d2e1cbc1e14a9184260cd2546c1c71461264e5008993118101f623e807c87170b3c1c542c988ee266c164423f847e032248dc6e1153e059a39fc73f13d91a165d8891b175d137e3418685143509fe4ff88c309a22202082c4df0f2a0ccc13f8bb1175e132c082800512bd2a2e111828b173a2e1c431c71d10c528e6111838c945f347c503cd31136123c651c8a07191610c40028a2e8413117c035820885f723c4040832705f52a261938316950f341c4cb4a8391a224aa53fca0b13861dfc4964a7d853224b24d6cd631ae5072e61981cb1869265e15185011379166e6418c850476265a13fcc0d09be09fc3b682d985b230ca2bacc330d1e30d209fc013001e04fa12ac013002a095205ac0b5017215d2132c59b04c9098e131826484ef166c13b435f84c609da14fc35f053d16964d685a4936b26b46a949b1935a354212dc25b1369096612c89b4851b328414649ab987e26c2240c481138a282a408c8bb1021251e4d589fe9273251c507438f871e283a498c7a112710f361e68a0e8ee3189c49843bd8812101c1de83668d3703443b84371905e1a6a094c371025108e611c89fe94f71e84340493d927a282a0e1c1c31411017e04e805e8d8b1b1450246218f3a1882206c6a511da17f4206492f925e266253cc03701f206f401f805694ef06f41ed4a75891a0b924adc56f12b60cda539c6a70a9e1cbc1ac4a7192b615a2536c4e9053513962fe888a899b13942664a4197622ebc520810e8da31b446ee488b8aa2222a535c45b088129a64ff84870c2a14cc11c438786a603a213fc38704fd299e3928719074d287650e8dda94a3270c3978a50910322044ff4a6588b2111a52fc80b09da200a52ec5a71ac2171c6b988e91b96282c5048db9090a27aa39dc5d10e75294e218849694a317fc4294a4f8072062a216c42d056129360d481a701e528b60c88a2d031d243e48789b094970b944634a4994f22382523cbb1020a2eba1eec43107ba30d2514cbb1175e28a40874a4581f206f402b4a4380ce07fa4f3c9e70741162e30c81130401130628089f487bb30342c543db9bb637741eb83dd07b61302520c0051235224e4db833690af224c5004161970a27fc6068a011736215c434412982c204a251ec0e3019a037419a439987b60e62515c2ab1ba5179e5c28c0d145610c400285e68ac7040c2b149cf939e158a51dcd1b137928e64cc822b191528de131827713e9) (ReplayFast.packedGroup 6 0x28ba0a4cd1f02910e6e06185ed153906b64ff84d50b5a15820a4cd590fc9041e48d8a05020e1b340d68148842b280439887ea835b101c504876b08120f7c4188417141610644168827105620bc562879b05121f2408e89c5100a201c457821518de30340b682590016144c20b8a0b1c2e107c6bd8a090a0212146f58d071b72345c6e5878d035a0e6c62d8b8718ce0a2c63d8461191e28c413b8c63192e27d210ac9ff0efa08a449889d913b6140a0a4c10712361b34413882d105e20ac0a48a09140a08546f5841f0f3614046ac8e171af6105c5058a09090a36e468b8dcb0f1a31bc606816d04b2002c20c8d07035a316c6338c7b0a0a0e6c5c3828b08c228c463184d704ee168c2ab88d9192e1c444fa45578f1a303414584611462341c68b8a01173a20644348c97125e28cc4f688f70aad08564ff84171416296410a47118f2a1db409145579a3e1f921cdc4171416282452c82158346155a0d6ca090ed6107c2808417141612146dc8d171b9629643c68c6f181a05b412c800b083214444d98513035a1e6c46c8924835b28045ce88190446325c230835f146231a44fa8c6510d2068c2ab8b868293246c3668419140a041c20b845b06d204cc1c98a0b0736255c418882d08922714498822908821aac5628a59097a1dac3e0876b158a04cc5058241035a06440c5856d1322126c0e080390a1221343e685fd10121f3c1728975121a08a411b87110e1e276c10a86dd029205142b48007066d1f064ff84d10f8e1f0440588fb12b215b40a587cf0e1e29ea498ca0b11da17f424d492594121a5c39889db0c32048c35f869b12ea18ac278863e87db1e6c34b83ec9237283c4ee8a04920f2774507441988322832451c9ff170e25323c5c01b003200743c548839a621692407c76b10751f9668385011a1634c42d289f28ac72b142b18228898321bc42941399a2e31bc68384c0820f203c505898d140a041c45186a5027220ac55047dd88121dce3b587c0853f1854318428186d21bd2083ca0d118a37ac14088a3105a20c4502880f053e2824505898d0e5e20bc415867b022a097c562882d106217fc3b587dd06de18ac14489c9020e039c4e287c709c21b5c3c0819f0ee51f763b58a0b105e20ac4c68ac50e5e282c33d825f0bfe2a843f287dd0fda24943e4890707410a7e50783690dea164c25f81df0cdd0a0646285011a2e341c606816d04b2002c60f8c29101e282c4c688a3105e2814415867b10ca2e74111838d135631a42828c6f18f6220c13b85a3154220b470b8a0f104e35644188dcb192e28cc6bd88f71a3e34c42d28281080e0da414f883a8503341c5048db9090a0a9c4f988b7050123c61538c5a82b31b5c0ac86de91af345c28089d682b3051c0ac480f918a235a2b2c76d06660b62255c80f0ac905563978a0109ea12ac4c9815491af23c445188d7106211dc1448a81141923c641688a291af228c4168a0e9107135c4418785146122de62d8c6f13561cb44784883991e27e4441483f848220fa0d6c24111f604cc527836682b3126c0d681590401228e4518a048e9b1d3446048a3941a1b344ee8a0e86b328045ce83589107323c26b833315190f765008b9b07b91d0670b874090ef281438e8a928e4f17446a685c31ac6228a366c0c114120da4203883a8d132a2c502468184460a2c5ce8b87116e2742125c2e50495164650087350f36280446c88c709ea29d2263c72f0d2e1a2225ec7a707e90bf62a5849e834b236c39341058efe236c42d40e989e61a02060ca0d020a03a406083eb05f903060748a0d020a23140608a0502ca24ac1a988d91402094442b81a5139616421f6c8d90e62186409142fd92562364500805f09a61252091c2e50c5e13ac17340c19af6283420c8105083e105c09183ed0a2230340b68259001631bc28980e91bd6282c242879b0a02372c68b841d0f1a0594459876b118a0904502806b13ba24ac70b88d914022e7440c8223192e11845188c6918f6323c5198265098e090452482cf08be0a2422382fd08da07cc19f8341018212f2263cb8710d2319443b83e31a0e220c4fa44bd8376064a091c0e9141a04144628a05097a076c0918590897b231450688b301d2041420f879b140a105c50589dd1c2e30340b6825918b6319c6378c7b001614141208deb090a14046e58d170f1a05943b584191af62a0c4958d5911b228045ce8819044611845188c6309ae325c26388c5020a03a4506841f11661e6c502892b11b2325c606816d04b2316c6338c6f18f61e345ce822308c228c426b8c631506235c4658d7b082e282c4ee8e17001614141208deb090a14046e58d1702ca1dac20c89d912360f8c68384bd04ee27d46dc85930266269c420899b03161f8c4ab89c50d9a213248dcc6f18f6135c70b879b1166341c13b8c9710ed131e5198b8704ca21a42d1887713320f8c4f68d0711fe342c68f84c71a3616944418740856335bc158459183b624ac1a988d91402094442b804313ba1642441cdb90266269c2c988410316255c4cd884d12762714366c7cd11f615b21f6c9b30f36282c459876b11a21dfc1f686cc8dfb25c44a7853e8d9b29fc40086138bee0b92074ca0d020a23140744123824e048a106c1f303de1b32074c8b313fe1e6c4e88a05125627741a980e9059e1dac20b8419034627243e6888281d3)) (q (ReplayFast.packedGroup 6 0x201c402880b13fe276c4ee8a0f0f36230c504876b0c22277c4ec8503098a074c258853f13520cdc51384d10b8a0b944e985e302a607f4114852d115a265411c83530fa61f343ea8471135e0e84338841706e605941ff899f11ba266c48986cf005a1e5a513ca0913fe1e6c46187728b8b27fc29985c50471279e3e98aa6898b277450782cf141223b41b789df0c221dac4ff89dd0f36230c4f384c513fd279e0fe82290d4e244c45687d30f9a2824507854105ca17dc14489af890211dc49644b18e321c944038a090ed6299c5478336872f24b42b7895d072d122e4ee8a0f091628245068369159d122e4ff88c30ed60d9a0f4c61113fe230c53d814b13ce07f20e9c76b03a6122c25889af0a0607a42f84553935225442a945f193b6205a2bec61113fe25c44ba88c314f60c0c2be814b00da07f430a85e30be2279c2ad89a9108a05e423a88ac877b1e6c4ef8a0d02e227fc4618a27077a0fd41fd80270aee068a513cacb13fe230c5134acb93be28340b88deb170a0a2c27e8259001627fc4618a091b760da4683885d1a2e140456587a7004e35ec4ee88271c2e220462d859318ce1aac0ed8c970a0a31bc1af8c7b0b462b3c2048a9d10c6282c6e5814b15a628344ff8a0906d2230c5664ad38f8e23cc40288af07ae323c519814913da322c63b8c63121e2b46397842a959f27fc4618367159b0ef44074acb941a0da4203860e90bb2834157885c954f1f341d04a9d941a105c1b983fa93cf0b9430a89e6951f26a429f480f84fa203a545c4f513120bb2535c251009206da41fc83f0f911dbe120876e924b11b44924a5b825e06e451641e383c2078c2904a5994d6283a52bc0dd01a220643428a0089df07f427786c284b7096c619825902da303452d8c34902f205c50449cb81662a724e2caa714111f8e3a787e28b1f030c2c74557938a283a058c0b10aad092e061824a8efb1df4506439b81c60e6a164c2c9141d1bc60f486f090c71c8452c485991d6216237ec9cb141903a631380e88d7f218c5024221868208821c5c38b141d10fe37e8a08875f1afc50442d5941e0ebc21f407985aa01e23f9c06715151f963f986de80a70b5c0294571855e15c2044c7e5121d006600e8019038d007e011801f038d021604280890761143e14782ca832326242878a0a808f0e5c023819094ab0cdc23a82e6945f28341ff8a5707f9279e2f18552930717ac2ad493d9306085a3dac93d13cd11965048465141209e451744638816118a036c7b905ca1ed40a54047808e01b2096c235025a080a41fca8f0f8906261208133107e29540c44ac98e3a158417184d50a62185224fc32505ed03fe24f80ff0b512b1e4ee8a0e84eb09d40fd407980c601e2562c9df14092b0e3a486970c2d2b066f18dd3113e23a41f08d72957f05941fb4abd802e0044163847d06212aee20483f4949718a4502488d8f36292a02ec05d07612226444888d143521663af8858957327fc45d87f4956f0a643bf83149567282c4c4892c95630d4c4688316865f2344197404180820baa557ca0110f207ec02180f2955701ac42a83b2953f017c1d94905848224121d9c52107652096049808b104909563808200847f27fc04f803514321cdc11f407b80f609524b2c94f12ca282c20a83b8953b17ec3a54a2f941204cc24c45ab918a27744d244bf88fa16aa1e7c79b079d0976517881b04b9014e1bf84be809b014c02683169537318c63e84d69533007c00c807505d60c5a546ca0b13122a62545c32500ea03dc04d4643826a091401c86430315193626c89770c991a863508538950718a41ff4a819402185448684eb053529fe50681650822100c1fb41499a2e23fc0a448f3901623ca50fc9ff0a66287c1714a7d828a185a2c7c0cd09aa163a256ca0101ee12b2368c6d11bb5213e030884e94f727fc461846e94eb1ca436f86f18de2176a534ca0d06c6105c1fd48d79a0e235a52cc2450266062a527c2eb05e9210612088409493195c5204a2f8e92207412e4a2792ee1dca427c133109d209e4138a8293fb027c01849f983b631ba4fac3c70b4d272e0098017139527ce511887c93970e043be48e382ca177c0db43b38ae207ea1bcc9dd141e27cc1b98a0b06d2282420683790f4e25dc459876b07661f243eb89ca86f3277450789f306d228244bb879b13ba283c4f989f5114227e4500804906d228241c0837f11c61dcc4ff837900be21e424a8711006127e646c89f593ea22cc45649f593ba283c4f9836906e6282c48dca090ed6246a4f9c9dd141e277c4f98857088e117a4f9c9df083e05941ff49d78f5e19da4e5c7a7116622b248cc245123127165118a6a91c7230c47149a791ba222a4ccc29b091a24324c9c8c309b20d9a48cc919049101a60348202931b27fc29b831c8e2305c4388463583ba18d23e0ca01009209443e0497381fa0d824abcdeb05751fc650587f10fd217b236dc6d915621b6a36ac4670da924be35583c2924b11cc50c4849941611dc424491b941225dc20683b3958a20bc1148467076524364a78951144d215e0ee81df0a4120b64d98aa68fd7119c45647e588c228c428d413f941611dc09f42c38116024416147c194020d3c42b477d883e21741ff871182de07ea366cc8b051917b62b68aa90741155e33d80e8820f23140838a0c89cb270c27243df91ee) (q (ReplayFast.packedGroup 6 0x146420c89890532017214dc48d0536047c100409185ea0d2c19f897305ee0244521446388e611b4492849304410bfe1a08462825b0c8409682ea8257105420c82ff0cf61e8c19740518256005c511845b00a10eee23b83ba8a5307f409a81330e9623b450441478dbe051c36b45159402236424642dd89d219f416e450390461a3449e44d18a6a157a262c4f9008a109a119c619022608cc28a44b187da1cc4089449d941a14841ff44998bda282a245c5f90e5e11c639987e488df26cc375889712ce15a218ac28f06420c52229c53f08122afa1edc40908320fea1dec48108ee114c42943978e120b921bac40909050d9e45f8858861b11dc167881e85e71c243a140f385ca0dda01fc03f01e50bb64378376841b180437041e9956a1f1a0ebc40714d1075640582e683a717fc4eb404180820bda0e6ca0904f212620e4c80b0eb105f614c832882f322cc3b94173853224ca0adc45d0ab5054e6a68d630b7a171c2e88ac10b85029e30081430dad028605080a705e5054626e87c6828b041c1fd40b193be27fc0a98809100e276c4ee8145106220ac417815105121204058893f02b61c844be831d114a187c03683c3107a211422e817314e20cda0adc15b13fe054c4ed89dd141e070c0bc895d12c201b43928719066d05e60ad8dbb02a6341c5c2828b09fa096400589ff11861ee44408c5b18ce14144058805028a20c441389dd02a21a644578c6f18f6323c13b8c97141e0a2423b84811c2e35ec6ee890f18c6372c27e825918ce37ac09c89890bfe1f442b7415b93fe27740a981510162164c507814510620a2423b848113b625d447d890908e2108419b85f70e3201b2058c15313fe202c0a2883113ba0544507828908ee1204415880713b61e6c50489750a0602c44c48931045105460a28b85051613f412c800b13fe230c0a987b91102316c63385051a0e201c402880b13b6209c4ee8e17141e35ec1b7836906e60dfc5048db91236372c2428975121e37ac2818c63153609dc4c4815103b6288c64b8207115e08a409c85fb0fa20e820a8c7b9100e28244ed880b12ea140c4c48151105e20ac4ff88c30f9e2774507879b0d8617ec22f84210902111441889e7115905464038a0913b6202c4ba850307422aa42b6414593fe230c403880b13b62774507879b115a27643e987cd02f205141b483731412140c1d08aa90ad905160bc89ff13b21e6c46188ad02a6276c4ee81450f3627fc074414582b61c6419b814508e2164a0a2c9ff13b627643cd88c3115a056c38c83370e161c3438787d50f9a1f4c1a987b90f62201c405882713ba283c50485031352154c0a289dd141e083c1768151077a0b241d041458a0e14b4489849d12f202041678145064e07342c4899105c9056e29487b90f62201c405879b13fe230c036846f0ac207f40be85290faa276c4ee8a0f0b260c34355820d13360ef4338815b139505f6504857d03d2178c0be89a90be105e63cd89ff02a603a44ff89d911861ec44ed81790e320cdc0e481d703aa217c29985da8393341c5c2828b09fa096400589ff11861ee44408c5b18ce14140bc8c9706be1c844878c63100e276c4ec87190da20cdc385870d0e1e0dbc3cd88ad0faa1f4c3eb83531bd61ec441389dd1c2e283c6bd8c85039232144ff88c31102316c631836f1bd62e1414584fd04b2319c41389dd1c2e283c6bd88fb0b260c346dd81dd03be185c09c825f0102372c1de8294839328246dc89a90c5614b4489897901020b3c1ba83270b12372c09c417986de1e6c4ff88c3115a1f544ec87b91012201c4ed89dd141e01b4237862b1412164c18686ab041a11744cd83bd0ce21384341889282a7277c4ff815313ba283c1b4830d13b2276c0e485330bb624fc0bc883105121204270417993fe2774507815306d2209c64b830d127e164c0e4853305ca14b44058805115e05e44ec89db1c2e1e6c6bd88c3115a1f54106899b040e122c31584d909ba36ec0e98407026605ac343818e841b1f343e985f7090211dc53a895a839327fc0a989dd141e0da418689d908b6276c3cd88c3080e04cc40783671016201445789ff13ba283c18e815302f224040e1840706d220ec04a8dbb170a0a2c27e82590016243c6348505181a276440389db104e385c6bd8c6f18f6323c4ef8593127e37ac0ee81df192e28cc132820d13b61c6419b81c903aa1382106c239128e074c60f872f13ee0e341e184310cea292c632852107f60e7c106813886cf277c49f839713fe2774507815306d227641868407101e0d9c26889df127e276c4188229051217f42408a75066e138437c85da872f22b44bc87d30f9a0b3c1f483a509020e5c38c85c50c2629d21cbc809066e145c309839686cf27fc4618366861b2774507847d13be0c32106c5cb0da1074e5c2828b09fa09644878c6918de31ec647800b0a0a28cc1328deb0266101c0b2820d031e29a42418c5b037a372c63183db027105e64ec815302f211c44ee8a0f06d2277c2c9417982a614a44ff89db066e1c640bc852d03a61aac39483c30cf505e64ff89db066e1c642e282e513ba283c1b4823902f205cc4ef8593141e1aac0ed89df0bee1b7c2408289059d11c64ee8a0f0d5611c406886ab13ba283c4ed81db0bb626dc270447185ca076c4db86f909c1074e4ee8a0f06d2277c2c941539012) (ReplayFast.packedGroup 6 0x7f44ff852b0e3a0c0c3d487ad0aa906de511837f1419056e3308653183e30d40f8414d98b6076c6318c9718de31dc4f689fb191500863cd8020823f31bc6068461121e316c45b8c63071a31dc60f80f5191504160f781f30315020e4ff88bb141215544ec89db0053121c564402180420dcc5064021810600a45cd8223121e288c3a58c0d08c228040ad84370876281464b89ed004210ec2178437141628045cd8223121e05840ed8163140a1cd401a827d06de1aac63784a9011604141c28a090812090407a8c8b18ee318c62d86190aaa07cc30a8193023a1d8c2ef88bd093d0416637834d18b615dc63185df18ee0ccc6454021983e0e3421883dd186630d45c3810514021cd4010808b058220942a3410593ee071c505843708760dbc3558a0d06d228244a981050d56076c2544105809e0a640ed88b70932194c35f40f599060ccc0f385e0805308ec3a5815b192e27b40148b9d0446020c511800d141610dc21d836f181a28341b4866f141203d401382af07ca262454687ef011627dc1388431050e0e3414e8c1f04e601d450940f59416262454687ef01160132049ca0b06de303443c89ff170a2834145886906d20e345ce8a09183e1afc4a9865d0cc20e82045c08b01260c6a026c223181a27dc218838d183e134c4ff8b8510d204045238a35099500a60418a23192e281421b843b00b21aac01484d703b6282c2548a0501060114006872f14160dbc606898909ea23645068369076619bc50489ff0c921fbc349857508620e3460f841f0586013414c81bf0622013c2d480db094200ec51a404d9006126440586148053020c511800d0e5e282c2ff843708760dbc3558105131213d408f8a0b020a356427a89890106288c103872f181a05b412c800b18d2141421d8439087a0dbc0a68083144600b40148027005e0d2427d8105086e10ec442821b0432087404980f5009a177c0db83eb141913ee637834d18b6318c63b8c8b1906079c0f285e4829b21943128a0d1bd60da45048d7b1a0e1fbc46c835f10b61d940e482990d9e22bc2ce8718823f236450688c710b60da43378299111e28242ce8311009e024c04080db0b52185c01d811f029a2a440ff44d7855e28321c1c9ff141612644a9895509421a4c2d4861509f632146458c7718c62ae462d434d83e607bc2f2434987ca283211dc90f04462e7446c8a0d121e0a2c5c38223173a020c02c8b8510f21cf4505815b086e10ec1b78c0d02da0da4504823b006a05ac2b8885b020a262427a87ef0532223c02786930aea0c440498a3101c230a43fc8c1f04820f94351423b8106288a118c2990a0d07c66148a3082b7020c50281f104462e741458b87170a2e6c0ef8a2302b6282c1b98a0c82b71cc401a80df01ca0d4c2ff834f13b628344c484f506d219bc3fd869314121fe41f281c91012201c172857704a6276430a86870382056a0f8c083140a0d4c13e86ab121e1d2c0ef8a23192e081c4f6872f0f46090401a82310f46020c02c88791032288c01a8241121e076c606816d04b231a46378c7b09ae1d641038c9703be002c282835304fa10e421e836f141a37ac1b983690cde0ecc505838303e231ec26b82651a0e23dc3cb41f1981a2e1c4348b9d01b20394067803103e21ee2118ca01141a0dcc3378a0b0bfe08c442d898909ea1dec11d80b70c4a2a2c294867705fb07040c9423b94020bf40fe42318d5628040ed8a0d06e6282c1b48a0904821cbc1a9843906de30341a6834910ae08c40f9861903161ec42048554846328346378c0d08c2243c62d88b718c60e3463b8c1f1916107c6418c8504760fdc11884928f632e6c500895512a6185434288150f611ee61f2818a8f632e1c43447a3981a05b412c800b121e31a428281db18de31ec26b875904ca020c5118207192e0d4c13e8439087a0dbc4ff81611a0e23dc5068deb06e60da45058383069e1e5e45d8d7b141617fc6dc8a091b96341c68b850113122a3451e88f31ab222bc3678a370eca23c46314765845224aa3accc97146515562aa8a088e97076c64b89ee887b385c21e8e148707376c2428383141115ae1b783730ad514f629e8a088847088c1458b9d07562e1a09fca0b084604fa3a1cb8510d11c9639e855110a51c6647b8c6f12f51c2e63d8c8e8df3291c4fd46d59a2e140451d43a5941e0b3c1d2432394021cf419146d18c36275a10ac77504291b3e6a483e10b111ab668388f70b111a0e04b88288cfb20bc51046718902162a326c79b0f6d16266dc8d170a02347c2d185888c27185424c45f1933228021ddc3bb141d17be5008615121a29b22c6c82f0b1913ae1ff83fb0f4e102445d82e50f6e1ffc08487c283ab13ac0ea431d8e3a22ec30d85ef09b20c74326814b0a561ebc3b386d484731c7411c45ed9176249a2f5c1171001178e10087330a921b8a2e5c7310aa21d922e2ca0f08f20b521b3c1fd08ce0d9a2e1c5eb0c99034e06f80d3173a2ebc43445bd9386269a2c9c86f0ad5155629f8aa30aa916266988aac8afb22246b5434789b20d1a11cc531047115b620c83fa8abf299450745338a5613221e8c45b10f50f2e20c8a2e878b1dfc4df89870ad90e6645a83c507961cda13dc1fd07a203a2097ca0908b227a413d832d025e07fa13dca0904f60e62296c4590d59127e033849e891b2ad43e1405d911a))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec015405b8f2a1db4017403b928224a2004ca050042002401d8a23010e298423b8a9700b5024e211805b93be112202cc47904360ec2026cc0d02da243c0ad86888077106401088c507fd002601d89ff006a262404f8b87181a27fc40c828b121e1d2c4348b9d140a2834046872f0832008435583c313be09141fd840b08ee016423b8b87181a27fc40c828b121e1d2c4348b9d004230cc00c801f0f0a072c0a6805b01b203dc06b80fd05960024026405b83ea033a02cc431071a307c06480d901ae00241cc83b508f604ec287404d851e016a01dc4190042013450280b9192e27b40108419131e2a544c2803b0e5e1aac2a888db0d2616a42d685b101261e9c02c83010be627642d7845d015d00ee5ce8223121e1cbc10386ab004e016446885ed13be0b3c45f81910c4a17e45048877007629840ed801d1026053436b8147018621bc27540b9918a0ffa057c9b90dc5024e46283fe811b19843298c1f186a2892026ca05012611dc046802108ee01345ce82230cc200d439786ab10ee076c4e68c9713da047c186408d983e0232049c4190042024c5c2828b0e5e11dc355802703b6023464b8c1f13da19844e68877023e0c32049c8c5145d0236606816d185200840ed8c9713da02341118423173a277c4088288811b243c1c6874b116e10c443b865318690166007800d0a422832026c3ab1022277c144402f85ca00ae4f287b68047139445f40218042282c1b98a0c80431aac026802103b612a2010c02f036e00ac5cd8223121e1d2c0268a050e6a008450681db06d228240b58161006a2e6c21b842f08760dbc60686ab020a18641f2840903de07d40f981930062016400e8023011a0d4c3d885550ed6293a046c08d01021d3202cc223181a15d4514843105420e345c38c1f037a06e40d087f9015e258a022c229018100c6504876712a61552017c1b700562e6c111890f0e96058401a804d140a1cd4606846118b6076c6318c97141a31bc4f6816b18ee00ec45b8c8b003a00143ca814d0d0a13a41508b8711b2128a015c1b7005e281404f8b850516243c3a58a0d06d228241b98c9713da27fc02680db01be00940158207086e10ec35588bb008a02e426a814d054e00c42cc88d5114e0c443818230806300c445f85330fd500c60db802f013e27fc05c84d5140a2e14145890f0e9628341b48a09009a00ac01280df01b6325c4f68373008a053431986150d561c7415388bb01aa2ebc0168011086e10ec02c8311062e023414c80310a560b8c54c82eb038e084c2188093094100c61b48a0906e606dc103843906de07f43af84990062155205cc04d036e00bc015809f004a037c06d8c9713da2e14145890f0e9628341b983691412011446c81b7005e027c4ff88bb170a0a2c4878c9713da013406d80df004a00ac21b843b0d5602e402681b7005e281439a809f13fe22ec5c2828b121e05f421a836f141a0da4504802b005a081c21c82a70fea1c7430a83550a56119c0fe88ad0ebe06142aa803101c902e60a681db035a12a4122808d023d01165c2828b13fe281421b843b06de30343558003003a0064218838d183e00ec31986bf0c2a198432e87b48077243c62d81db18c631bc08f8c7703ca247a018c4090d7100be502843b086e06dc0268045005e0dbc39a8a0d06e60da40b58a09007600c43fc89ff170a1374145890f01c202e20bec9ff0b2a13a42b0871d02990396026836f141a0da45048b850516243c1b9873503b6325c637838313d903864ff84dd1176262427a88d90f3610d4070880b0fa21cac17240e1891a142205cc9ff1176262427a88d90f360724194814d0ef60a9c38e84ef0a560d52022c4f901ca038446c8045098a0c444c4817c805f06dc0068059005e1484506402f809a10e40db802f004e1e9c103843d06de30340b6825900161aac0d2898911b23564463885b039220143bd8a05141a0dcc1b483e51af637ac68380b9036e00bc50683e5004e041205ccc5b03b6319c64b8c6f0a0a27b41af88af18f6322c6478c771466318c47b890f0d9e1a040588765105e094c4e5404d809a28241b48a0c809b28346068b9d0446243c3a58a01009a06dc01a8a0506de0dcc0b58571131202e460f838d086230cc61a80190eae1e143458691029a06fc6068b9d0446243c3a5804d0172307c1c684310f0a00640a681b702d600d41f28104837f27f427c85ff066a1cbc15386ab01ba1ccc0ed84e10c2e26dc4e085410f4a276452a40b9809a28040db8c0d173a088c487874b103221a45c384d30f4e22ec0b181b7009a280426983e502d62e74111890f006a041405c416391e6202c26a848c8173073c0a6404d973a088c4878a01181a1d2c5c2886913fe2ebc5d885cf036e0dbc21d85e7071a307c2e48a0d06e6058c0808437009a009c1f2898904e2177c2bb404d973a088c4878a01181a1d2c5c28869148e27fc5d78bb10b9e05340db8a05054e0dbc21c843b0bce0e3460f85c9141a0dcc1b48615017206fc0b1843704e6262430a84090aaa22ec3b387b704760132139c3f7034627fc10382a703fa14ac38e8163060613742bb42718c2a0014100823b8bea268c1d08321111d086645f85ec837f18544c4877b093102e61b48b9d0446243c5008c0d0e962e144348a4713fe2ebc5d885cf029a06dc502836f037e02e43d241bf840e) (ReplayFast.packedGroup 6 0x37c3ac8265015e345c28085a31a0e23dc68f8d310b4a36ec0048deb1b96282c35580f5004201545ce8223121e1d2c5028c0d01861e3421888a30e3a23143978a0d02ca00ac50480b91176002406d81a9034e282c05789890f3617fc35582cf12720fa40838481077a09f403b8167028e02044798a230c5e00b41c340f59a920b3c1f089b112720fa42d38d610902171c6b984e111d21bb444f873b143a04043f9874281cb316c0ed8c63192e31bc63b89ed1916320c3ca876d03ce07940728c0d003a291c069874281cb053450681650f3622ec17284d50fc61f0c13e8409156a20ea022c0e9131223443bf85ed1002297c16788bf100a24e4245402b804201545ce8223121e30343a580c30f1a10c44518a050e5e28340b288c5015e002454682cf1ab2282c153816d04b231a428880df0eb2036c4c4879b1bd617fc00585050d56341c45d80e907c200ac55d8409156a23cc6bd827711ee039406181a3141a0594022857700ee009c51140e59a92277470b858912720fa447d80e0805723140ed802a81c312040ac40df991e27e463d40db859e035e5068165118a0fec2038a0908121e6c0ed802a818701545ce8223121e1d2c5028c1f181a0e342f38a0d08621e1400c814d118a30d461980091416008435580c314120b3c22c85ff0e5e27742d583e9090213840a386ed0fe60b02061c055173a088c487874b0012281460f872f181a0e342f38a0d08621e1400c814d118a072c00f8c35186600843558a8d141626240e885ff05d60b3c0618351069628fc2318ab7156626ec224844f08aa2862061c5ff110a035c040831701860c6206bc617077a1ba454c82c081870a644d740b9941a101c48e8a9280ab01545c3828b121e281439a89ff0012282c01086ab03b6283406b86ab001201545c3828b121e1d2c0ed8c9713da077c5028735017227fc01088c5141612a450683b305220b5c290834f0bfe303423083cb145e107c207841b183e0e3421888b7186630d43c281cb0c320b04061804f04be165c1de40d79312231406f854b13ba020c49780c102ca035c06d82ce81bf1aac0ed85ff0e6a0d7436b848105120b3a06dc6b50512036624084e0810713d44c48625010619ea06bcc9713da076c63788d918b6318c63b8c8b01a600740a6879b0391034e120895f006e03d2057c0b910ba02bc00a8a2280ab077c0ee88c500a9020e46c877b0f4a1fda02ac009141600840ed8055140a020c39e871d125d015664b89ed13121cf435584890bfe034c02a86ab091203242408289059d034e36f848105120b3a064ca0d0e7a17fc36b81470b2e166412f867702ca02bc3cd815d118e216c3ba84b280ab2814606862901922e141458461116e0e3460f80af01a619ec3bd88d900a9034e2ff835b0f32120414482ce8193281450686ab0bfe032454f8571000219ec1ad87990902266a064c73d0bfe13d446c80550ef619ec2a5835b0f3216a4240857305120b6c29c40c380ea14842b883b3058e030c148848106320564195840b1315030e0fd82c711c903064c4886481071c7435580091416076c39e85ff004218a406084830dea102450488bb0106152c29586e10b1e1adc35e80c30e65020e5048a0d0c4e19ec31580010ebe2a7c04140c191b20302061c7670a79030627a873d00aa1dec3ba867b0a960e7446940af941a107c24e407f869e01fc1488abc80ab13d44c483288013002402a8a0d02d6231401084890591027e145838c8127215c3a24009801229840108a0508ee024c16740978aa2236c2d440878e3a14dc4d9839a80b31aac0ed82890902059a01dc79b09ea038c402888d1296120c0cc8409107d00260108c0d121e1d2c502809f183e0e3421880190f0a05340048b9d0bce206415480870f4e0b3c02c85ed106600ea043c8c50e5e1d5c61a86ab10ee283455d83f50c9e101c504879b117600bc10886e9038e076c3f2830c80b3007c00c830d08ee0bac4fb87550b0a20141a9817280771c74397820b0cf624ba004c90f140a1d2c606809f183e0e3421887850032053439781cb186a002401086ab00760304057403b89ea236450680d30f4e231c3fb8299033e27dc2ba8733101a1514349814100760b4c2d489ff0b7201641f7841307c60324000808701ae17e4327824d154a025c2c284c90d86088401c80c30505035e39786ab0cd61b8433d821d11720c52064c9ff09ea281439780b90d56288c43c802701ae193c55280c881af0c34264812a81a7283446c84f50e5e30cc61a868b03961d5c60689df13b6276451783f5082605ec0bb879b111a231c10886330a8a1a4c4068337038e03fc10f84930185022e04581c680b31aac16983b100b20832061cb8701920ce419f80d306c1030650682ad055e288a057c8c50851027e010890f141a02bc3d38c0d0e961e34218809f13fe2e1c4a68a0503b61cbc00486ab13b6276406b89d913b61e9c39786ab010e0ab446388071012030424080c30d81035e51182af118e0354360848101820b3a06ac809100e030e37884510bb503064ee89df051102e60078017144502be01088c5030d027e010809f0042243c506841703b61e9c46283fb080e1024504802b059d027e462818680b722ec3cd805a805722ec02d8a050e5e31bc3558c9713da322c63b8c6318b621dc1f8865d0512120436f81470dce)) (q (ReplayFast.packedGroup 6 0x1692125cd311369007647f801c849323fc690424791ee007211dcc8d051908e664689ec846f096c634423384b2319a118c25918d1002e12c800a844721a424b421f90d2136a10ec86918c9086e145846084230a2c27e420f844611820fcc31d13fd07ae3c48a0a82eb186c0ba40c992d203220ecc1eb03b207e419b879b0e9d02e605c8a0c841b1a9c3528aa083eb1a7c24541f38176272a0f7c2811419079611c89fe83a7250c50741d1848e0bfa0e7c5531411072e23e83bc838f02fc125405780ae283a0e0c3c514150146007805081d31e7407441bf8f3e06e6419885880bb141402e41b79466098a02ec05d04c5069611184fc834331bc288870a833728045ce881900dd06666dc89111b75064e31287351515032e4ff83430195064631486f4831b1eac3dd88ac830f01ac22f818583ba2152006c015001a288c427417d8382245a0bdca5b059505e6190889482ef093c12b87b282c31f143e1827d0f21011e0b0804682eb262439781d282e726245504161812a0e4a0afc60f07fa19d420c811482bb2354456415b859e293a0a8cd590f25033606680bf0e5e17fc368405380a6283a0a6c14913be28120a5c5eb0fed05063cd818c827727fc26c814a82571a5c3988618824f1874505411f88be23141b9844a80cb01ac032410594160a4c17741019402152c3a640f59402235419140e5918623ca06dc7670ace0c9a06bc2e505ce2624276862e81a736e46df89df050902f646c83e681730db437a40ad8c0217fc048c8ef1091023650485e90c610226438859280ab283c4ef81db0b8a0dcc506405386e61712027c40700a9006600c8c0d0e42281200fc7a10ee1006e39e80ac803300641d58a0e80330234044828b170a16042c1816d012202e460f8c291462006427a88d90f36006c39e8692803713d43ab857505ca14640cc87c6803330d461981d10396007c00c80b9141a0a2c5c2857904462e6c1a78571009e0a2c5c28a0d04462e6c61a8c3303a216043d38a6f055a017c33788c5141a15c402f8495069e072c1fd86f5081228240bc845f0035013e27a88d9017a005400b82d706fe0a44029873d0d2616a416c8081009e0a5418c847314162184060848f08162472064c3190b0a020424086d6817b0a2c5c28223173602f438e8a04817b28342b8805f1446117c55540b9941a02e41bf82d7002e00440008a050f361cd427a828b170a15e446c85a904462e6c02f85810b06274409b899d118a1c3c38686c305921a641448a0b09020d5c4c480c90dbd02e61458b8504462e6c502805f141a05942c180b905162e141118b9b140a1c7402f8a0d02ca09142b88a9f14461254093860d0336064c05e824908bd02e63cd89d10172262439a84f50af223642d485810b0609144e8885b026e0614387870d0d8608dc10785fb03f619dc294803505f902e6168899d118a282c23b8373051102b627a88d90d250236056808905162e142bf808d106a20cc41c8a0d01120a2c5c288ab01722812061c17514d502e650788c50b021c74387870d09de208405c845f13ba283a05cc0b900d6283c0ed82e11232282c2fc8528817312a42fc8a0b134e0dcc40940ad91aa02241458b850b061e6c45640918e422812046c4c90e1a2812045cc1f0a3607c202eca9b146501663098a0a80af1114542830480ab0da4407404584fa054201dc9c709b500ae2be8d6880430df431a401d8b3e16844648d1e8037007c00c806b059e0bac17b82f501220d044928a9901150026606800914022e6c111890f08c21d2c50281610e6a007400d8a0c803b316c0ed8c63192e31bc63b89ed116e322c1c687950cae307c5208869170e28340b280d3003a05340228814803700245cd8223121e1d2c5028021181a00ac462801a8057307c1c683dd08622e1c61a80570c521894046864f140a23143ab8a010e6a30d401580550dea2824241803b07e222ec167805906f6152c23340598aea1d9c619817502ee1f8c144819f135d015e502871d152501562c88a04808b2364500403b94021aac32886be8057280435585250ca21afa00dc165004202bc0048a011736088c4878a050e961c1c39a87530e9a006c0b08021181a00ac5008a050e6a1d342a288d90ea6059440a857b0886035c20c84170076223450585f303b61a7402c402b970e21a45d785bf0b8204042a2808109ea0b3c0158989141611dc18a81ff1452084c402805c806f26dc52a402b8a8a152c04088d909ea1e6c50287350d56231c4468329100a12ec40485f3053228a4015808313b600dc33b871f02be29544db823314c6122455b8449066211a42b44037940a020c549402b9416105c23b86830771006e0048b9b0446243c3a58a01140a1cd40b08021181a006c00e8019006e043c2188869071a2e1c60f8165037a23143cd80af0ea6236445d85b30886035c20c81a9118e203402b400980aa2e74111890f181a1d2c061878d0862228c0108a0d02ca03940618055173a088c487874b140a30343c68431114628340b2802101b600ac50489dd1c2e002400d801d148e21a45c282cb0f1602b4526400980aa2e74111890f0e96281460680c30f1a10c44518a0d004223140b2802b141202bc3cd800914161aac0228d5900aa2e74111890f0e96281460680c3141a00844628165005628246bd816d04b2002c63485050a22) (q (ReplayFast.packedGroup 6 0x28045068571083e23140b28a0f00be125424e81dd069103ae2fa86d081b337ac06940b587c237ac683850506be385c5078d590d5a28cc15081a080ff277403f8a0d13be282c507837308ee0b3c144407f80fe2774507407f81b22824153807f131227fc1f8871d10ee189c32f8655142e02d45048655142e197c3978a0d131227fc38e88bb0f36273c0cd80f703c902d64ff85310a5607f43d2877b0fee1ff445388a10d9202d206cc07f13fe0fc443b865f0caa23144ed89d9141a0da40b2840713fe0fec0d481a70f361cbc34b8989059e11641f4893901b212040e586e90dce020412e84b101ae1ff41a9877501d612bc399413d81ee1cfa03fc9ff07e2283c5068165118a07bc504813d0662107c43b872f0cc2195450b82150cc217fc50782cf054601fc16084bf06060a6417e42a3941a059450781ef1412195450b86610e5e17fc4ff88bb083e079415187a70552120423b849b06de0dd401742a9941a0abc30542a380622a0c3a2863704020dbc38287e10741085650085251572080401887a711b20b9410a894a849f3564127429389022272127c5d9049e3582132cd590b4e0f82127c24b0552093a0dccbb10b9e2eba0cdc2e512de08020a9c47501ad054668b868f02a1028e64286f71905028617880a101461aba0a8c501140d052605789dd141d047e6dc8d5907c22972018c3ff0c6e0fcc1b78030815f02bc27a40e786d20fa42b68481096102be08f81db023e27fc0738a0d02ca28042b88a0d015e0dfc51141079a0e2a1c151824e81cf1b1468b811f170e27fc108819b052608c40d0875900121a3c0738501020e3524503800b0a0a099400e88830f3635ec4ee8e1702a606e418e4107904e039e68b811f170e27fc108819b052608c40d0875900121a3c005850504ca007428088831ab235ec1ad8d7b1a2e047c5c389ff0422066c149823103421d64004868f00161414132801d0a02220c3cd8a0d02ca37ac4598151090a277470b80e71b9605246dc8369080e0fec0838391145a068a1adcd4907c2281c2d38d611ae623a41528d171bd6341c6858d1b137a277406940e78ed626cc5068165153a0d3407384070bd214f20a8ca0d02ca047c0048d171416373454e834d1a0e342c68d865f02a10c76539831c82a728340b280091a2e37ac3558a0b1b9a2a7468384071a1636e468d89bd02a6376c6ee896d0cd21994276847081cf1dac5068165153a0d3407387c906af1f543b24151941a101c6dc8d7b1ab214043cd8a011bd627fc27c88b30ed6039c380884d0f9220343ea8665148a1d944f184b70e81034e70b8151077e0aac06985d686ab150c29386a081a70e9406941178462037c3ac4109822e04243df4351878e095c2dd85c70e4d0bce2e582f285b723a470b89ea820b0414303409d8fde1ccc39886970256185c02c854b0b6d018624a8381013a01842ac42a181ee283208fca0d023d0706308812b09e20dc430a81fd0c56023209cc38106fe0d4208fc11f13ba03da08fc4ed0d2e047c5058139181a25dc16789dd06aa0eb41b7845f0062015c399848109c104e609c89dd1c2d04e615083691b720e041bf81c1170e084410d82310342002c2888c6f0a2635ec08f8a0b090a372c4ff84f514022e7440c807b07660b6c10e8c9704ca37ac09c42a193ba117c22341c1823e282c3bf89c3054218541ab836f06d2256421081c10fb2260433185f7040200c41348975110e21ac561435793ba117c2234355859e117c220435180f60eca150c6970a921ba41504343917e0d0a14ac12b0d2e1cc414a411f941a0b3c23b811e800f1c5439486e5000d0d362048a9c81cf039c45987dc869716d429d434988be111a0f2c69703c90d0e47e81fc8673051c10041e58dd229f40f243318cd21a5c38e83c30cbd0cae52980b8852b282436380310ce20a52089c9c302250ca63a487e48647106420f8800827b27644ed88bb0051030e09e80c30ab90c8603c83b2863b13cc4f0431b937a093a18cca090ed620b212bcd0b04ad0c5e23b83650891095e1248256829f053c0d941539a92054a18ac407141e0da4115807710750c3650683690fbd0c1616888ac84e725dc139430390ba182217fca0f08ee0dcc22442fd86de0e8207bc1db071d01ce500807301ee0f5212fc1fb0cde2102115c25f141d02e6115893480270d4c495400f941a004c007816901710bbe2038a5a83e7068462d8a9a832b283420f8a2e816f05940ca40b3816e02cc31581f285c7186c3e542e1827610ca038c407107501a60388068851f0a3c50242db992e28ca16bcddb12d63772126c8830552093206cc9a50882112435580d885a7086c0458c0c85830a5c23f834f126d096e60f825a84af281c12b82a99192346a150c6dd0cc61b6a07cca0f03b6074a01fca0101f200fa14ec40710c5086e10d8a311356248404f429588d22684222428394a624d411c822b05050a4e3c68a30852322345ce428f8e4210aa146c2cf08ee288c08f428b89561cca143c76b11661f220a0c8d102810a1637b855a850731bc50842818e5e1b5a139c4d911761f0a138c41711c5098e63b86cc84bf288c0e9420f841e28c44d589211471096e0d28c291356022c6068a3884b3087450a8c0d0a35017627f805c836f002c1188505034206da037c1a500dd095e69989b0849f34cc4da424d9a66) (ReplayFast.packedGroup 6 0x845058ac706e61cbc34b802b02ca27644ed89df069a1e6c01886270cba18943308655117e1f94445815d04ba12044588749042e0a5c4b240318042282c56389df005602840b284250d2e1afc55280070d2e0ab42a888d50e5e03fc07a8091017a00c409f88788063032c031813f0a410086563802b1402282c1b9857113ba277c0b28425055a2b1c5058021019100ae50589d913ba276c050802b00aa01ca015ca0b13ba283c1b9816513be109420b8a010056050c029847904a20784047808510f2181c021803080571e6c00380a10972276c4ec84c70d2e1cbc015883711fa249c0a088b10cce0ca2015c00713ba282c0b289df1a0e075c6dc8deb1c2e02844ed879b1b9a02ac01540738e6a1e6c00384b911a2131c34b809700e626e413685b5060101ce39287090cce0502018c07304e100ae34b8a0110322e743cd80070972209c6a488d113b235ec549802b0e2a376c6ee82d70062286c1bb87611162199c493809d90da21bc140402b8a2206940058c6f0a26140468b8c970d8a2a4c43b835f181a1c545c385a3041e0874015823105be027439f80b48123282c0488873014d01e65068165083e127403c40e793be277416a402f917600ba050c9dd141e277c05040c993e6283a05acd0b0daa0d42057ca0f141a282c1b9805310ba0412055c67b0cbe198419740a1866202ba04ecc6f0a22098a046ca09074901fe200841107f501f63ba880504d1001e4ee8006803b28040948079003901ee6838d170a020f7a030c8b3079d001e00386c4809b342c36a403f93be2a72003ca0f000e2834462837308ee0b3c1444031901a202c53c82b2803b2804128803e800f283c50680f7000e00743988697141604ac0558a09118a00c446c879b13b60b9c4058807100a0b942c58a17136e276426f4007941a283c07b8006806b102c1104007803a23145078007059e01fc506841f1a0e059450580ab141200c46a48c0d02da002c70b8c9718de1444289835f1bd635ec46c879b00c200744628a0f000e325c0558d491a0e1cc45058deb1af623644ec89db181a05b4005851118de144c1af8a090062385c15c82bd00f6283464b807f0156001c6a488c51a0e283c1678697003a1cc4505812b1bd635ec15e82b9056e1e6c5048165181a29e401a804d04360a9c2ff8b87019222ec074816305d60274109836f06ea1eda03dcb9b118217c4107808104620c4c0d084811466091c1e3811f04ae002422f84470bfe26241b7849a80c3065437e863706de0184507837f0da501865cd83c9041e08c40d08a33048e0f1c08f825700120a54405811908be01ac0b04035981a05b4005851118de144c1af8a0f059e385c11881a11466091c1e3811f04ae002409c86ee80630cc40a44007918a02ac504876b1366282c00e8a0d02ca01fc4598061000e23643cd89d9006227644ed88b3000e1e6c00e88d9060a02ac5048a0b0c22283c030847d118a1dac4d98a0d02ca01fc144836f07ca1a6c05082e705ca201c174853500f6081c01a894504a6073c3658715102d00c603e836f0d3600c405082e7100e01ec10384d30eca18ec046407d91661e6c46c8305141e11f4144407b941e28341bf807f092a181c398851500f500c601884190245001e507806108fa22cc46280ab1412282c5068165083e001c3d3879f0f4218dc18c852f105e161c16782fa800f283420f8a0f00c211f445988c5015628243b589b3003a282c0b2807f13b6276405a836f087e001c50688c500c2283c23e80b50702148415e82b900f9001e31b803108a61dcc29e86e90a8a254409a85b509a2145c0be8006816b107c5078a2f03c60b52030c8c5015628243b589b3003a282c506816502561cc41b8813d003a0dc446280ab14121dac4d98a0b141a059420f80610f4e1e7c3d0863713890186506841f003a0dc43988697141604ac45988c5015628243b589b302ca283c03f8031055e276c4ec80b509060dbc1c084950d360b1c15e88d905ca0ae43e3806106620522030c6bb062210dc073836f141202340308a8081cf1d9408184e301cd04f646c879b13b6276405a813d0ada0dbc34d82e505ce0cc40a4413d93b61e6c46c87310d2e28243b589b307da072434d81c10c7d039e1e18643053d02d634b88b314121dac4d984090fba0a1c1d78701036a0804315881d1036040c1e18715143626dc237403194121dac4d9863700620ebc12a40ab941a059400e8a0b118a283c167893906d21a5c20386f501cd02861988148807f0b3c5008165080e0bbc22c817902f62abc13c815b0f1606f401f80ab014100766bd8c0d02da2e7410782310016283403f8c97118a04f46a4801d016a37ac606816d173a083c1188a011c2e283c3e08d07036e06845198247078e047c12b80090272117c223401d941e04f416783e11a9223142888d7b181a2e74107816d141a059464b8d5906d2157c49c8009022e06dc00e83c71a0e169c68582571ac235cc47482a51bd607bc36a80d2829b283c16783e8827b35ec606816d00162e7410782310a0a01fc50088191b96282c5068e17141e325c68388b306be069c68b85010b4606a45048db9090a37ac09e8a0b054e2624308879b0662021c0b180e904f6066c11488fc827b2e1c10e82df1466053409e41a9918a28340b28a0f00fe0da420383fb034604cc51641a780fe)))) (q (q (ReplayFast.packedGroup 6 0x283402780e114121194507836903de003c0b5809681c3277450240b9872a06c42b7409f8cde00c2027c04f140900865058dcb0041013e4ef80fb104e052c5078a0d009e11dc1b98289059d013e2808b850422316c11980c91536030c68382771a2e168c4ff80fb009e048c60f8c0d013e318c0778c6f18ee02e44a488830f36282c0a58a0d01620a1c6bd89890c22083446181630bfe12146e58deb0e5e325c08c80631b7223ec070814c827b28040aa8101010503be0a58a0d00e502be62d8b850192318c6378c77183e04fc4ff403b98b62e140648c6318ee08441198a9b13fe1b3411d813d007502363c0833880ab08a4291404f81f6209c6dd8a090296283c07d8d1718b62e140648c63042208cc54d8c1f1ab2013c30d86290c4a189c5068deb181a0da40ae81c3080e027c64b80ef00ba28cc34780f50096341c0268d0b00aa093c6bd876511d2277c46c83fb06b20e7c46b897f1a9e0f84057404f93be27fc07d814b141a1e6c5048a0f11861cbc22d81d303be24bc1228133009e023405887e30cde07320aeca0f03b6277c0e9414b93ba28120a4c0d50dbd050e0c98172827f03bc43a8935027b06e437c41238ed625dc4c940fb941a325c0918a0501f60f840398119009a04f45468deb13be048c6a48b850422316c11980c91536325c519807b1a9a26b402e80f5078e16ec6ac8d5d05620a945028d7b01a5015e50585ff13121cbc5078057090226bc3bd88dd02b20dbc4628446827b048c5028a0f059e117c4ef82fe82730354176412991ba056205cc6cd066602e2091c9dd1409047e4ff87210c3613644bb813b05c206bc3d785c281731b3411d876d05b22842037c0ef01720cac425806e8233316c5c280c918c631bc63b8c1f13fe03bc49a809f00b625dc60641138996087a081c38911bd03ee502810301f628245068a0f059e1aac4ef83ac820703ec3548a04817302e407740ff8bfe262427a873d067903ee4628a09141a03ec50783691a92140468b8d07170a084462d82330186032454d82770b460f1c6dd89ff00e6101c2328071140a09f4167872f07d229642ab84810eb205ac25e80ff02d61cbc074830d004e0a741e18625043103fe1d28a0b1b9617fc0a38d7b117623cc1478deb07ae002403140fd8036223207dc9dd140903de523895e81df31bc63b89350aca0a0a064c21105a502be6ae85bb10ce171c6df85d51ba2379407f408992a2253c0448a80811b282c04640898a8a0d2a042c62d018901fe0578118804325fc242802080c71a3c68582651a36171c4de85d1049e03da02ac5010495012e280888280431744081401d803a209c003401d8042282400e80891419007600e8021141228340b2803193be1bd200ec9dd141e00740108a0908b20b3c2d5401d8096001c00e89db004228243cd8a0d080e059446886970e6215444e186dd13b2277c2b684b4803b2774018802114122834507801d0096001c4e18697004228245068165080e1dfc46889d913b6277c3cd856d07f60c8c0a5828b09c1012e50580211412012c1b18a0c8097282c506841702ca008450484070a3900c64ee8a0d0062283c01082cf009500c60188a0f00422824506836908b2015416785aa80ab283c5048459059e283c46280070aa21cc434b879b0c42235450483691026015404281d50efe276c011858b1302276443f8887158500c650782cf00622834010804b941e28241b4841f13be0eb442b8a2e806328340398a0f059e277c0108a09141e28341f4800708b200c413c830705e900c60108a0f141a28241b48605141a283c0108a0906d2032403f8007075a0fa450088790062018c0258307061611b423982f901de03ec3c74031940221e40108a0f141a044c50480c907d207ec021802114120da43cd8697000e23443bf8a01061611b418789d501de0e8c07e803102ee15b440040c9941e00845048a0d06d205bc0b8811f002a032208fca0f0042282450683e908b2001c3888279060e0bd207fc0b501fd046605582608227283c16780211412283c22c89df0109014e3c68052810b28240428a0a820b169c3a385c705b5040e05a8de301ff03fc13040f7816a23a407b826081ff0aec05540f7876e02aa07acd170a02168a073c2ab0ba5002e0058512819713fc28940c38016141205ace1709cd02be70b82be8157385c1d440a793ba283a050c3151411025e4f98a0e81232b44502408f82ca075a038c071141102261b48782810b0c5c507407983ee076201ac48f006901ce07b8a0e80df088c10d821c80ab0724179405380de28c2026cd07009900c64e18113072d00860108a0c80571a5c19440218056001c01081bf054e2774507816513b2276c4ef80a1084e07bc018805511aa1cd402984a70be2153423386c300f20dbc044807302b901e6003802113ba283c01580a113be109c0ca81e308fa039a039c18d0f7a1552029c00700420284213802b13ba283c029837f07020c8202ac00700420284213802b13ba283c500805306fe0e041904053800e00840508427083e277c01589dd141e059403c848303c2030a018c9df06e6109423c81e301cd00ae0038021037e0a9c4ee8a0f02ca131c5398a510d2e1cbc4e1867b03fa152427089150e36080430a87670eee15ac1e189df0d661ac41ba81ef0a790086015802113ba277c0574021800e) (q (ReplayFast.packedGroup 6 0x12e092836f06ea193201fca0d007e012c50289ff0036001446288770416292c31386250cf607bc45f8467141221640498a0a8097006c502803f13fe1c7400288c500960da4089404b90ae00fc00d8a05000e001446287451b96282c1f08d591a92325c6838b850422032411880c306be0b3c1f880ed1466091c1e38deb141236e424282a703f2002412b8d7b020900fe1f88a0e804335641f087468037283401f801b0ed62e141088c5b01de341c0028129141e325c1af8a0503b6015c11986ab13fe1e6c0918c0d0012086c6858a9b0eb20924123804b04ca35ec04f8a0b0c2202c46f58287115200843cd803f003600140948a0f140a027c50580b1050e10244ff88bb0ed614246f584851b9635ec02b8b850422316c1198123181a086c54d87590012341c0778c9706be091c6858249009609940b28577014a013412788e9054a174403f8de312fe36e41b488c503460fea010c04f00b623141ac8997049e23a415280211b72066447d890901661fc43b240a590ae107c1fb843907f1027e46280050252283c53082ff059d016e2c68142803728346a48b850422316c0778d07000a04a45078c9706be08cc00d80c915361d6412383c7007e2814052800904ae37ac0278057059e0f840ef8a611ab2277c17f8a0b1b9612146bd81051b720da4166809e808b1cbc50081010285006e02b8129141e0f846a48b850422316c0778d07000a325c1af8a0503b631bc6ac82330a02011468b85a3078e169c4ef8deb00b61e6c4ff8a05117600fc5c2801a80b7318c54d875918ee01ec3a38d7b11d20a94069804d001224d40518126808b00fc3cd89ff1176058c02b83e11a922e141088c5b01de341c0028129141e325c1af8a0503b631bc0ef8d590466215c20f812f1416372c24289df1bd601146dc8d7b02ca065431b836f00b61c2c5198247078e041412b80090e4209cc09d87d10fb60162022c369008904be50782cf14c2231417f412993ba2812093c9ff0f3622ec01f84d90e4225dc170407f8576277c03f405793fe0014355803f140a015c563872f141a29843cd88d101d22a344ef8373012617b44ed821913b20b4441988370bf2204c02181390dad024e0498a0c80af281400281db13ba283a002c005140a27745074005940a015c002409f813e283202bca0d13ba23140e940059412281450689dd13fe22ec002871d118a0b3c3cd80e9015e117c02b412594161cbc0f28a0913fe22ec01482a70e3a14dc13f89b30ed6220428f8229139e10fc29f87ad115a25e410081c5064e06ac1498ac2823f17fc4c48676822706445494029805227fa083c9891bba233c49181c68207282c21081591216000c192812e81f71524374889881ef270c2ff872f0bc503b634a81a080af0eec1e6805681cb35641f0842c81c30dcc1ba40af93fe135438286c903d1001646280048133040c6dc406d87c226b201dc6f70df5007e4b88502800b28140028a0d13ba0b3c1dd401b8436303408f4005800a02641c78a0c800b2e141088c5b01de341c64b835f046600fc50280a5181a086c54d8a33048e283404c8a0b000a17fc4ff801f0076074c6dc8c6f18c631dc6ac8deb08be0e2c1f0844709020dbc0578d49141617fc4ff89890f3601b400d8126815f282c2428dcb117635ec68383c7020a095c49a876d13121e6c0b18126815318440b9403b837e16f2002ca0d013202a40e98db91ab231bc64b8deb140a117c1c583e1088e12041b7803b01ee28cc5c2821118b603bc6838c9706be091c637803f141612146e589ff117635ec39785ff014a30340028d0b0492093408282571a9226243cd80e90c22058c094403b973a28046378b850422316c0778d0706be00fc50584851b9627fc45d8d7b007602bc1238d0b04920934082810706b21e6c08f40a58e5e27fc45d828f0c3611ac481872f13fe22ec26c8977051e1c8409d80a508d623740d78915040102a601f8a8c814b19e42e1409993ba2812047c08f1419010e39780e9023100fe5068043141228140708099141e101c0b2803e81332774502406d93fe230c07288510dfd0116166877c808728344ff88bb0f36010c1d58a0f118a282422d89d105a223646bd8dcb1416140468380e11b762e141088c5b01de08cc1b48605134a110414486ab03be12045028c9706be37ac0228a050e621aac50589ff09b2044c390813b024a06b449784a50c3e05fc0cb845707b617dc0ac4045981a002409980fb02ca101c038830d0436342c68b81d500ee2a6c3ac82490b4607ec4418207004e008c0c78a7700c5010e4ff8a0513b604fc50788bb0f36282c0708a09118a27645068369026605941868407038601c41fd827d00ee025402180b10e9e01140c781a28087107420381650266283c1b489ff08b6280416783ad07d2155c0548043004e00b414e809913fe22ec3cd874f098601b406a86470c8217dc0a540998bca063c12181ed033a177c0dd80ed014a026417b414b92c2156a09fc9dd140903de5ce8a01170a084462d823313fe2a6c38580f700a6028c4f8411983fa23742fc87e482270d1c4ff40f78422316c1198a9b0e1603dc02940fb918a03ea002cc5b173a083c6318c7714022e140898935047200144af8a47043d044e1078c63170a27fc63b89350472028c08940fb83de059450640ef8466030a070ca0513be) (ReplayFast.packedGroup 6 0x272201ac017141e004400a84950592282c43e86ab03a20b1c1448699145e106401a860f14fe1e6c20485ff141e004c232845f08e6120400b8011058e00544d7829904ea09f4270806b0482035401c40358022005c5078013002a125443e86ab08ca117c0e8806b058e0a24236847309021a641648a0b048228bc20c80010bfe1cbc4e484e10502051c14c827504fa011439785ff00d6090451784190006057c0968409113600d2022c08d00760804525867b0cea1e6c02280d50406055c55d813708061cdc41f81810fce021201cc83f0f92058445e889b007203141128111025900d6084866d024200d202cc9dd1409013e38984ee806b046c3df40318c2a1ebc10085f5050900be17180608057028c524401f81461db43a8400b8016030c2888c5b0465003622d800c803b070c04a80708027283450280d30e5e1a5c01a82cf005e17fc56289dd005628144ee8ac5003a00bc009807f003e0da401882cd02d608aa015ca0906d205341d68481039611cc2708167028e0204376806700561ad4089402b8922281400e80d30d8a00244ee802b158a28241d28dcb1b760f846ac8c0d02da144464b8d17131235ec02781b7022e168c347806f0b8e174402680b30156014c4bf88e900420c6c68380c6803f034c502801d002600bc56289d913b62804095807f0e5e1a5c3cd8989008a030446c8a8111d61d7c02c862901c21552009c02f140a277456280d30d2e004c1b4814d0902138400f86b50225004e6dc8013140a00bc00e82a713b6276406985ff0e5e1a5c3cd8989015212040e589af09c21dd43f687e90ef61ccc33681730d1a04dc3a488b1115902a650280130ae22774562860a802728144ee8ac5005e034c362801f002600241c540139af600ac6ac83e10a02345c502801d01a61b14606816d192e00bc4c4804f036e168c167801f002635244fa85c7183e08dc0d08a33090a2774054815106e600846e580bc81532814069801f13ba2b141678288802722cc054876b1366099c297882f10be02040098a88813b280405883a6805f282c23b8373059e281456289dd051100ae5068a0501a60274015802f14120da405f8629006102fe0698a05013a1cbc34b85ff0fca1ad41e1402f8e5e1a5c2ff87e514e629444ed84c713b20a9c0df80c904ba119c33d84cd005e1ddc4358268813b28340158a0b082a0dcc5628a2f055e0ab4146402b81a62814263872f013a189c31280d7117e0d54493814113b2276c45889850cb600aa04ec8d10f362814263872f0d2e0f0c38a871f13b602fc54a898501b602fc4c28a9511a21e6c2638697013a133418080fb137221b427b409d906e23443cd869701b222fc40385f90139036e49388b10e92286c4dc80fb11320c042a7891501b1027604e837681b3131c39786970e92286c08c89b90ef203ec07940bf91a21e6c2638697028202fc06e80fb03ea26e419b876106ee13cc3bc834281af23443cd872f0d2e19ec3bc837709761f9432d8659065d034e5068a0513ba01ca064c2a706cd02d612b80c70e8e280c4748d5d10ce0a9451580e7016902f647485d112fe02d60268053015602ce5628260814b22cc05e405989ea1cf450585ff0ef6186433680590242252a023ca09080e04cc023876880cf376c6ee83d306d60f640338325014a026c0858a18803f26243cd89d90bfe1a5c3978481135e13840a381670eea1bac372820101ae11d44a7801e814b019c19d80a480972834203804b028902a615380a8816323342f740af8e7a089a052c10d0135013e60f80c904b607c45c3804f173901be68b868f00dd027e39084cf11ba024202ac8dd00aa07f204cc6110089024e30a87af13050226474808792fe014a03fc72f131204f203dc0991b7501b624089bb0715018e3a3806d0a1a018a037c5010085018e6a48a0280af1e1c02b402998b600a202dc2cf05fd015e6f2895680a7378c4ab404d9bd602d2021c8830b4d00fe0448a00805300a4037402f8d2e03da014c00704b1006e02e80f4800f014c0644005800e00140ed8a0513ba283a003c007140a00fc00d89ff01d21cbc3cd88d1041617b410c88330bf2010c25d837710da1302003c00500ae076c01f85011a0e2e14108801b140a001c06482310186015c00280290146037c13b8117048e345c4a488830d5627fc171872f0012059c685804d04ca093c0178a09090223144ee814d141900be46280871a92353407282a51af6277406c402980ae00140ed801b140a001c506805700b600fc4ed80291412101c1b48dbb0f361cbc0f280d706a6140468b8d07170a08440648231018607cc13b85a3000a1d644a488831bd617fc4628d7b00fe26246ac86ab059e0f840a683a50902372c0818107020a018c03d8009131a3522014c03f003628143cd89ff0e5e079406b88cb05ca17fc45d89890e3a276401480af005e0b3c10089710eea2b0c4d780db01022ac203fc9dd1409016e02b805b059e282c23b88c5141a0dcc144405b93ba281202bca0f13ba2812027c75701f9012e2038391031500be3cd802e807f012c413803e8097006c50289ff0e3a0fc450788c5141a012c1b48112809700141f88a0f03b600fc504876b003626cc4ff8537140a0fc4507871d13b6276446288c3139e147c43b8087149618942b188e1143e0b3c0258a0d0e8a0dcc3d38375029d))) (q (ReplayFast.packedGroup 6 0xa4200cc01303b631bc64b8d170046282c5068d5918b635ec012816d0466006454d801b0e5a1d6416783e1004e1a3c037802906d236e42e3807b005e23a2014c0290046282c50280250032004c62d816d04662a6c3ac8d1703b631bc39682cf004e1a3c64b801b0d56001412085ff0e5e276c4ec8989001612146e58ac51af60254240814709c2341c3b588b30a021e6c06a80c712760a1c18d8409011236e402588fb0312292c055402f9a2e341c28080c700c500a60118a0b00aa002a013c023141617fc64b8a0513122b140058009126a0114051876d115e0cd43ba836f017d0066502872f041e086c5ce8b87003219f4041892e804b008c505800b00aa3032011cac508ee28341b98095059d00864c48a0109ea0214030401f84d6007601d8030802b0014009806b08be017c017400b941a004c5048005001600341b48079008e097c0388077002d002e03c80051412004c62d8021140a28341b48c9700e631bc01286ab0c361cbc1e18721170e002c506845b118a009c02d8a0a801728045ce8059001620643968029126a320c642801d080e04cc05b8234801700140358023002a345c68380c70042007c6bd8021140a0014009806b004600544138d590a02341c68b802518b6186c3558a0d00e61cbc1e18721170e0844119805915361d644a4806311d236ec64b8c6f00160d7c2d180430b8e02ca013ca0d00e623144ed80d713b212043cd88b30e6202943108229108617f40a4874e804b004c002876f1411008e03c8a09002607741e84015940a283400a82af02d600841bc861b116628243978ac500e602b4167836908b602441a280b900b612041e18a0b11ce0454046807f0ce500565068a0906d20b143018015158a0312010ca0500420204167807d0e422b14504800508b605e40ee81db0d5628341b4809101a202f40128473061e0c2c1838a0b117a015c17a82791446008c50084c5059621e40784023840e008c4934021802602040ed8c6f03ba077c504845b141a0da41678c9700fa1c845c3821118b608cc06180051a0e0d7c6a480791b7635ec6ac83e102f22b1404880d1017a11cc5058dcb00ae043c013802506820cfc0108a09080e2832010c03900661d6c1e985a313ea171c2e8804d00a625fc4748021140e25245198a9b0e16022c641895f03ce02da019ca0901a2372c1f08d59170e08440098c5b0466030c1af8a0d06d235242cd870b1466091c4fa8033126a1cb404580070c1e2e6c11f80a0806735ec1f08d5904ae008401b4027800a28045048a0d012211cc1b480bd08b605e40ee806b00f20b2c01384651419009e511887902d60104067833f0066009c0ff82eb07ea01d404d822f0f6500e668b80ff005b21743014025941228341b480bd012211cc02b800500d601e422d8739007214b40208279063e288c0b58025005a08f447a4057941228341b48005002601ac03c845b026201a4101832d045a101420080568103004c504876f000901f601a8a09000a004c3b740578f1e015a03cc2410009015e1128038806f23a42808056805706941198a9b0e1600ac0034001892a07ec04a80010902237405781fc805f06141d9401f80f2209c03e83c111662814022879b003e17fc397861b141a02ec04f88dd158a2e1c1e180d318de00dc0178a0d01a617fc39781470902035a017c3d7005e02046dd8977081a0d5c14340819af6325c0408c5b042208cc3858a33000a13d45008819173a001c39689351a2e341c4a48501018e0c6c065835f0b462b14044808f1b9500de502861b0e5e0f0405d88dd07861c5c4598ac50f3601142ff8989141a021408f87510cfe00da03ec055141101e606c8a0480ab0f043cd88b3140a01142ff86110ed625dc206828700fa01e402a8805100e06cc4ed89d908ba024a03ec79b0c2225dc03e840d050e01541ab81748177281430d872f141a0da445983c1158a02e41e187170f3617fc05d875d0eca01e43a788050faa05d401bc3690f36281405c80d30786051c39189db006d01164c4804480cb117c032408788be241200cc21b00322e1a03dcdcb141628246dc8485010d015e0638a031aba219c15a8a2b016a175403d8057009902060408a0480c70c6c03140b39b7628245058dcd0712021a055c5ff03d5022602180210b8e0222043c5d1010d02262e88088810f021c026408981120132028c8b300a102060098906809b0134040409f813e2812031c0630041011627680cc807700ec0224029983e21d401440818166020405540d993ba283a05ac08101690136040804c80b7020402d40d78102053204bc081012d028604080a080e7020403940d3810203e2068c0810749032604081d2818b02042ab40c181020e2a05fc081139102f6040844c8173020449f40b1810223e2054c081088d02560408288812302041f4408581a2038c075408193ba2812028c8bd1176010201ec521095a00f40ff82c302b5011e504845b06d201440b48046805f1cbc184802e80ff18e405c406797622ebc52b85bf0061011e0028241008d004e009800480c3280427a88d9118e1fdc0cf829a80b328045ce8819000d010e2808d171a0e35644a4804307c101162ff873d0a8a1b6201cc45f059e0bda01ac6ab0121005e0028059141e2b140088015092a2814517841913b6276400b82c9058e282c23280350eea) (q (ReplayFast.packedGroup 5 0x1cbc4ed89d9015a026405288d9007e107c423801110ae114a004cc970026316c0018c0d02da08cc0118a0b141a000400380151736083c54d8a3300ba341c1238c6f0e5a0f8422f8005158a28140068db90e5e276c4ec80ad1ab2002c6bd89f50b8e01ec474874704ae002449a806d01521db4285836f013a1082006c013001e003412f4007855a005a001c0030e5e2812001ca05141a000430d8007055a000a003c61b141a005c001c0050026090456280231416283400380c900060004005845f00e603041048087002a02a4240813514020dbc4bb82dd003d001e0018a050e5e00d40008a0d015a186c31e826e800700045068ac50006077c0ee800706d200b2003cc971a0e004c62d8005158a008c5058a0d140a00041bc80730e5e000c355828f170e084411980c306be090401a885718de0f84167806b08be35240058977083e35646bd8db902ca191400b8195002a0fdc1b78a011736060c135802b040628cc0338247000e27d439685c700f623a43a3802704ad000e00282410046282c5068013000200145628a0508be02a41c0837f06de01cc03680c90016103405682cf00d625dc104820500ca04d4135801b10f228043cc801d08ce000c00c82eb1121006e00589770046282c0098001141a00145628a0506f2117c054836f019201ac102813504d60194104807300da103405682cf00a2006c3cc84670031006e1c0837f00d6117c20f8a0100be01241a786230e2200f200cc40d12ee1e6400e804f0ebe0472000ca0d140a01cc00282410032280402f872f13b2008c50585ff0f3600044c48a0d158a0014005801308be0b3c10480c100da004405889af129e25544a882070ef6237436f81470de6054a00cc72f13b627640118a0b0bfe1e6c56280011312002c46c885b03aa231c40385cd0023282c22f806d01520dbc21040018046282c4c48d17001612146e58d590026316c6bd81db192e31bc00c8d4907c2341c280801b0a02341c00c83e1059e35240118a0b0026076c2ff8a050e5e31bc64b81dd03be1aac68b8a0d001612146e58ac5000a356462d8d7b081a0a3c1e08b87042208cc061835f0b4627d401080110002016454d872d0eb2009c05a4021940a076c397879b0046282c010800b12ee0f0401a8717008a1034167800500d61aac12085ff13b627640ee8a61131221e40128029140a1e6c0118a0b001625dc01a8717059e001403589db13b229844db83370c960582014c92d028e1384140877502ea035409b87e702c206342ee40258f36282c00581fd0c561d7c0ac88930bb9006e606800902da08cc061835f0b4627d405a8a3315361c2c10780a30eda) (ReplayFast.packedGroup 2 0x2814053800100162a3422f8ac500b62832000c001141a01ca000c023141628340008007158a00140058013015a117c1678187002a2804001836f012e02a404a82070d561204057862a8007002c0048d490ed6008c5058a0d0002000c0038015140200145628a05001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004000800a00000808000040000000000000004a010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004000800a00000808000040000000000000004a010000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004000800a00000808000040000000000000004a010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 85, 87, 90, 154, 175, 183, 205, 207, 219, 234, 251] 0x80004000800a00000808000040000000000000004a010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4d893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1422744c821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdc5b1360)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x1be2844f89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xce595242)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc3a873) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239c728e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f45089d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de39c718c7)) (.fork (leaf 0x1021e42c839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc6d8623e)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2b452825) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e638c59873)) (.fork (leaf 0x1a224446889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12781e)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xeddd4254)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x6704e)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc357f23c)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c440871)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e23c4580f) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x105603262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x2022043c861) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd1d9c336)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb255d2b8)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe9dcc252)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xca58d240)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10a16f) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a625c49883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe45c124e)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd95ab248)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba56d236)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023f4768bd)) (.fork (leaf 0x17627c4e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf15db256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0xe619c31843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x108175) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf61cc2d853)) (.fork (leaf 0x14e29451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043f879) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x122894)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61d439863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc8589310)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x148689288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe35bf24e)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215422815) (leaf 0x124898)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22844c889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12b826)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1181d1)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc4d82302)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x103145) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10a169) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de3ac6586b)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x101153) (leaf 0x123896)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb4561234)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12a824)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda1341680d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121812)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c436869) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1171a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1458da))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23bc758af)) (.fork (leaf 0x19626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d439835) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbd5732e4)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762744d88b) (leaf 0x149862))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12c8a8)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea35469895)) (.fork (leaf 0x1d21c434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xea1541a815)) (.fork (leaf 0x1be2844f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021fc3785f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcf597242)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xee1d439853) (leaf 0x1378be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728e3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe75c738c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b6354698c3)) (.fork (leaf 0xee19c31847) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744a88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c638a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc758730c)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe2dbe24e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd65a5348)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee5d53a8)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10d1cb)) (.fork (leaf 0xd219c31847) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x73066)) (.fork (leaf 0x13a26c4681d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc3d802fe)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xdfdb824c)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102169) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1422741081d)) (.fork (leaf 0x1be27c4781f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x20220438841) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd2d9e33a)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc31853) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb355f2bc)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcb58f240)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021c43786d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x128820)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d61ec35863) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x20230440841)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x19623445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12581a)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbc5712e0)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d81b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf25dd256)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1c61cc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4e01c)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39837) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11e88c)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x110619268))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xee1cc33863)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba16c0e81b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e879) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd159b244)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb155b2b4)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1298a2)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x120890)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d89d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x101147) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16625449883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc024e)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19226444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd85a9248)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a844))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf05d9256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2844e88d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e43b839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f88e)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1ac2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe0dba24c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf61b435863) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd4da2246)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb5563234)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xecdd2254)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcd593242)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c434831) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe65c5388)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13a2444688b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdbdb035e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f470881)) (.fork (leaf 0x1762744d81b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xf45e1258)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x20238460881)) (.fork (leaf 0x17627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1da394628a5)) (.fork (leaf 0xf21d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbfd782ee)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43582d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13a2344580d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdcdb224a)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2844f897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xced96242)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac728e3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe75c7250)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e81d) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc758723e)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e634c59873)) (.fork (leaf 0x16228448889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x18628c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd5da4346)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6d66234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xee5d5254)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xde1a433863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc33837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc357f2fc)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc2782f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e27c4780f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdf5b736c)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3b47586b)) (.fork (leaf 0x20220438861) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd259d338)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x202384688a1)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb2d5e2ba)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea5cd252)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcad8e240)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10c16f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a626c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61ac3182b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x125643274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbbd702de)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10915f) (leaf 0xf1ddc256)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x87)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11e80c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238440861)) (.fork (leaf 0x16629451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12681c)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235462895)) (.fork (leaf 0x1d21e434867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043f861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd0d9a244)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb0d5a2b2)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x129822)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744681d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce31c53867)) (.fork (leaf 0xfe1ec3985b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x120810)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x114e22442))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12e25449883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe35bf37c)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c69897)) (.fork (leaf 0xf61bc3582b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1822844f89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15226444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148860))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12b8a6)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1a433847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2844e895) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43b875) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11f80e)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x107145) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1a224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe05b9370)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3686b) (leaf 0x107607262))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d638c6586b)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd45a1246)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4d62234)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12a8a4)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3d877) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x121892)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c434851) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x15229c52889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c48821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc738af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb024a)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbdd742e6)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023fc70881)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf3de0258)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc0d7a2f2)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227448821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122814)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac738e3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xce18c23827) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12620c09803)) (.fork (leaf 0x13a2544681d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1d61b43582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15224444809) (leaf 0x141852))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb7d68236)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xeedd63aa)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xd219c31827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc4581300)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba36c6589b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104169) (leaf 0x106605262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x20220430841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x123816)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11a804)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xeb5cf252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43a83d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c437851) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1288a0)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xba15426845)) (.fork (leaf 0x1822844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19623c45883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12589a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbcd722e2)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023fc778df)) (.fork (leaf 0x1762744d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12c828)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5602c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xc2d7e23c)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf61cc35863)) (.fork (leaf 0x1c62cc51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e27c4788b) (leaf 0x143856))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d239454869)) (.fork (leaf 0x2022043e861) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb1d5c2b6)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe95cb252)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc9d8c240)) (leaf 0x1171b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x108a0f) (leaf 0x115623444))) (.fork (.fork (leaf 0x104147) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4e821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1922a444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd8daa248)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb9d6c236)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f4768dd)) (.fork (leaf 0x13e2744d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf0dda256)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1a433847) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744681d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e43a869) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc658523e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e638c69873)) (.fork (leaf 0x16224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba372)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c69897)) (.fork (leaf 0xda1ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd55a3246)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5d64234)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xed5d3254)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4d88f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcdd94242)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844e899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738af)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b124a)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b846))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023e470881)) (.fork (leaf 0x17627c4d893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10218428821) (leaf 0xf4de2258)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0a13ac275126d0af635780fa856b1e7415a42bb8eea1dc451142b98f3a1e0a15bc88b110e040215ac5f10f7a1e12159c8ed11d603ea158c31714210abe61e8c528557321c11c8c888553275c41b829d8fe60a6e43c8a9f10e50a6642c8a12852b032406e80fa85131a5c34842878d5e24b20a9c49d02a50a16732811b1ccd0a0e4618206850335d46c5427d9bd604646f642799d0e09e213dca11093a0c5a128c2511d2109e61288e8e84ef24f449d8a2284eb274c4e48a2284db13cc53684e884cf197c54d866084c717b42db42618d3a040212dca11093a0c6212cc4ff03ca13ba12bc4ff09dd0946745811d1d19090e54483bc847f1d243a380fa844f20e4113423d8c2e188432f4227906e03ea0b3c1670fed07de0fb8a1284471ef43c2421f9422087453c8316843b0c6c508421b89da285a10ac2cd058e03e2104c6af0df9081e43b8ab910e9081647888f301f5080e4eb8a16840318dc50641fb8a2613a20fac87d03e907e61a8835301f107de079885503eb220408041f38c7628320f8c0a1044907be3838aad0e01075e40e882101f507561178a61045503ce509885101e621520e9c2d302c507461a7834d01f1073e190832701fd06f67568ebc826f04dc67541b7826e33a20dac13719cd06ce09b8ce4835b04dc6714125824a300a0d5c125180106a60928bfe833704945fe4199824a2fea095c12b17e906560958bf2832704ac5f8419182562fba0c7c12b17d904be0978bd6831b04bc5ea4187825e2f4a0c2c12f17a105de0978bce82eb04ec5b8417382762dba0b8c13b16d905be09d8b6a82db04b45a7413382662cfa0b5c133167904d609a8b30827b04d45974129964204f40948b1282d304f4587416794120aaa0b2ca050529058e1e483b682a7127c0a7c6a90e09053633b8679144504fe67f87f71a0104de66f800119c100b617c802d060104c65a38b490133171404c8a12825f2f2c0838bcc82572fa45f586b4824f2f6452d8bda824b2fdc08a8bf8824303f45d0400b80162ec45d08123001604e409d8bb102422d845b88b8300162ecc5cc8b8a82472dd45298b7682432e845ab8a4916b1002e09f812502762dcc09c8b65026e2d540998b450262048c093812b025e04840058ebb1d722b52005c00b15c504860908af0825f04bc57d412b82562c22093c1271631048e0918b28826304c459b4125827604e40968133026a2e1c5c48b7716e22d845b18b5916a22cfc598814d025204945888b13161a2c040568afe829b2c843248b1c827f2e745c5413d827a2bf40818afe827b0494580413b96ce04345b44139825a04dc5a9412d827204ec0968129024a2c8c5928b1d16222c4c5868b0101562bfa09dc135166504e60998b40826f04dc09a8131166904de0998b42826b2cac0018b2c82672ce40828b3a8263048c0968b268247049c0918b16824f04ac0938b06825704bc0958af8825f04bc0988eb91d6e2b4a098c00b15c104be0908aee825b048c0948b148247049c0918b04824f04ac0938af6825704ac0968eb71d6a2b42096c00b15bd04ae0908aec8253048c0928b028247049c0918af4824f049c0948eb51d662b3a094c00b15b9049e0908aea824b048c5798125024e3ac47578aca824f002c56c412582422b9a091c123024a3acc7588acc824b002c56d412395d204865048ae48017281456b400980122a5c005411f80122a54005411d80122a4c005411b80122a44005411980122a2c0054007801229d40054005800a28cc0034115800a28c4003410d800a28bc0034003800a28b40034001800228ac0014107800228a400141058002289c00141038002289400141019416281c50f40ff9412281450e40fb940e282c50d40f9940a282450c40f79316002a07ac80b000d03ce402800681e3200c00340ef8fc2000a076c7dd000503ae3ed800281d31b2400340e78d8a001a072c6c1000d038e35e800681c31a3c00140df8d1a000a06ec68b0005036e344800281b3179400340d78bbe001a06ac5b50005032e2d78002819316b400140c78b4e001a062c5a5000d030e2d180068183168400340bf8b3e001a05dc59d000d02e62cd8006816f166400340b58b2e001a059c595000d02c62bb8002815f15d400140ad8ae6000a055c571000502a6003856d0009029e003856b0009029600385690009028e00385670009027600385650009025e00185630001025600185610001024e001855f0001023e001855d00010236001855b0001022600185590001021e00485570015020e2a1800880ff14f4004407d8a3a002203dc51b001101e625b800880ef0fdc0044075857e0012038c2bb000901be15a800480db0acc002406b85620012034c2850001019e140800080cb09e4004406384ea0022030c1730009017e0b4800480bb059c002405b82ca0012026c0bb0009012e05b8004808f02d4002404581660012020c0b1000900fe0568004807702ac00240398152001201bc07d000100ce03c8000806301dc000402f80ea0002016c06b000900ae0348004805300cc0004027805a0002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9f613e8df2889735f4224cd6b088f35541d4cd3f071f04fc69541a999fa06a20cdccfb0335064e67b8192871333cc0c8413f835a0e241c78cf1027e340a1c7c38f1a210e261c48d1e826f330409b4185997e06120b7ccbb02dd0e6e65b816a835b11140d6839b196a0ea4663439b87363352222cc9f0887322c220cc75087f318421ecc51087730ec21ccc27033305dc60a418f977604f20bbc383087206640c78bdd177205da21ccc05180d0e0e5d1837f96f22e3a098cb0d026106f6585813082eb06f40ba837f1d4505d60ba8eaa837b06f41c1837f1d410e0e0ba8ea8850b0a1473183831cb10a161428e6c873f0e7c73083831cad0e7e1428e6a86fb0df472f83831ca90df61428e68836f06dc1c38de8836f09f46fb41b5836a0e1c6f341b584fa37d20d9c1b3070e378a0d9c27d1be106a60d481b3027e342a0d9c38f1a3106a61c48d268337066c0d4813f1a1106a61c78d1683370e2469241938326066c09f8d0683370e3c68a41938712348a0c8c191032604fc6824193871e344a0c8c3891a4104de09b81910752333a0c8c39b19b906160db8185075233320c2c39b19b505be0da816f0752332a0b7c39b19b105ae0d9816b075233220b5c39b19ad05a60b481a902462f840c94169980a302a09ec13d033606440c28bde827b3014604413182de0df4098816b027a05a41cf43178b0e2832188cdcf07a63732160c235062d041643f887b058207d2050c10501420c421b7c7bd07410db64b184a714210cd6507870f06dd09961198149066a0caa08fc11f04ca14e21a7c10306d90a26083828885cf041418842e3869e285a168c15505cd098e49d893d05c60b420f9c10504c5068e5068635153a07ca0d0ca0f034229640d14437942e13c454484ec817b043405e443589e2285a219c4e9142d106e2798a1686e70dcc509441980021f8a08dc11b1321047608e89ea882f00144064415823e14e2209c633141910363188a0c880318d450643ff821a17aa1fec85314250a2e000828a87f721545094141820e05021bac37514250dde1bb8a1286f70dec5094119823210021bcc37914250206082808087f3040c01a4179822a05e21fbc11b097d069e0d38a0e80e7000c039419d833a283a1f9c1a3141d06960d28a0e84ff041c3484007800e09fa18ac31514210fc63728a0e87d7047c4fa431d863a2842189c31314210f964d68a16801300244fc43e3934a285a1e8c9af142d061e2758a1682e304142db41358012151a091c187141a048c5df8bb50cde2eda091c3d102e22e845c58b91024604d215bcda3056e369215fc79d057d067e0cf8a0e87c3033c06680f887bb28343cb85c304010f6661b87131871053e385814e87af07bc071870f02010e7e1cf8b1e82e305c45d4438187023a021eac3811cfd0f460b88baa826304c45a5437d86fa2d6a1e6c97712c50f2e72d89811cb90f1e6a883291aa50f0e643876f19110eee6d188831b490ebe643877319110eae39081dd0202001407f43a9998a1f0c66143a7992a325c6438c8918f629cc63943a58f7a1e021d0c6070f010e1624f8a10866f0eec53e83b4809f284416483e9009d0c6643f887b144509b640f882303f707ec50b420987860f8c1df4173893a05fc23d416d87d20fac2ec8658829709b450b413b8d661bf209cc97f041104be1c28883142504b618c8a108257040c2bd412782961a8450741259052209407d41219aa20cdc6a9400b824e0e84092812b02662f9c097817302da002c096813902762f1c5da8bc916ea2e2c0908b77176e2d243068a0c82432d3c5b1812116ee2edc31e8b5882432dc45af8b6f170a2e640908bac82db05b45bf8b8b172905ce5c5817317322ebc0058bc8874330146074127984630841d08c11024e304a1d0c13317c606540d5818d980a3032099c18d074205c45d7813302e62e6a1d0cbc502e22ea45d08bc3176e295c5da417182662e545c5413582522dea099c12902da2e02094c17107420e940998135073e04a21d2c13116990e861be8b5c873f2c742c98b1a873733440038cd2871f34340028d0e8713284468d82e11a390e1e6ee88c71bbd0e0e1c18e5112ea394a1c1ca0f1ca2123472943819cfa0d6c73d437f9d3a047c74f41759d4a0024753417382da2e140ba837d02722d820b6c17306fe04c40b6437f86fa2d7a098c1311419094e643825319110df65ab85db16b10dc62c0863286df1614373436d8bde16042bd436b841203ea063c70101c6031c0804367921a2adc4874365909e284a0efc1df1441038e37e80e30e010d8e2778a16809f28440e780ff009e087a1b0ca1713ae23a44d2435f91c2238c07d435d8dc2283a1adc9bd0a02285a06bc65d01ae0d663348100862f08c4119823701fe0ce418b8a2086af07840f180f8869f26e446c89ae86871e8412f8a0e868311f42408a20867f2884134823104550cf61e9833b8c72283219aca4504210cce507817f065b283c0a481c503490cae119814904250c6e0af8224862f11f419d83008623078c040430f8822103c07c430b9426215455b885681af197406b8658860f073c17d42f590a2284a173c2330459017e112822b00be0b9611a80fe85c71a0c3428a2285a3250449e893b127e040433e867f14450b3671889431c650b16447889302010b0e0e7821c85831c6c51142bf8e8e)) (q (ReplayFast.packedGroup 6 0x11610580450421168e63d8c9085cb08cc17245a1868e13fc27a459f942e144c0f28436875f20bc41980fa869b321c64483af0eee288a163c34d051e0b1c299459d93ae0b8a17dc2fd14ee0bea2cdc56d1c29166604c820c8b2f29dc1bb45958b7e04022c8c74313b626c22c4c5bb0fd203ea2c3c05904f515fe49b8aad126115ee3ce8147141d15e63cb85c308250e16158821d070a1fdc49645778e8627644d84575839e0c02183c2cb060d15ce50987e913720a622b8c7f3083115261168a47045114de46c89d7136107761bb837b01160a3c07c41d38a5e074a0eccc37187207640ee80fe86b3199c1ac44f185220c0224ac607044511ae509853707f90f2e1e58e2b096a154c2784455879613c2227c3cb089d0c4618884948367152418881b286fb0f2c1be438787960e1a13ec31104f906f60de8454871314041c441938a02064a0cdc501033505de280846a82d306f40b44133837a04ca098c131037a05da091c1bd02450ea60de813107510dfe0de813106fd04fe0988501037a04fa0c8c131037a06421c0c1bd02620e0210ac1bd026208520ccc1bd026206620c7c1bd0262063a094c1bd026204a219fc1bd02620cfc63e445d8016117222cc00b08b112de1e584b6850b0f2c14244538796114a1cfc3cb073d11361e5844c893f152424f44998a9212620dac311036906de1888dcb036d15be2a48e028adb1524702456b8bee17e407d456982be0502015c19f005606922b3c5ef025515961558c948ac725a44b68a2286bb02942c680d6866b283c19a85850e1e0d722b0c73f0e821ee435980ed01f602c409d41198a9e0464510455f905620b407d435d95520d722aec96312fd0b3e16782d501f1156e2e888728ab32edc3378bb48aaf1d0c3dd87808aab236425d890e8aa738ec1664551826206f40cc83d9055d153e1918325144115360e782a30639150e50883c71abd115e128845104f21512005c1bd08ae1534612854b0a86002a2a6c1690015152e0e68c108a9337e44778dfa837b2f640938bda8263152409883170379152650781bd009204c22a3c3df1419151674d81748a8704cc0914541892e11ea29fc3d9182503c607d86050b1e04aa056c0f1126902ae05680ab0cb114f632f80b50cb114ee335866d144514e633385cd0cc514de54e82988a6b199c2e6865e83e7174c0f94533854a0a2a1efc3df1176284a298c03d07f103c6078892c865f0cbc07f45298a2613d2293ce251c6d04a65c581288a47356c290cd311a89073661b81cd1871147e0fa829b040e1fc42e7810081d31aa449a80e90e0914767088e248a3706340d5451982761acc0634517986e1c8461c42df98be319a162cda3058a369216cc2df05b203e2284cdb11b660eec6cb8d7b1b05141e61b87191871140e359897f0276031e05b87048173366c6d8409d814a027405c80c68a0333b41498cee854f0a9c14544fb92fe04ea279ce291c7504be09780fe89e312dc226825108a2063413c81aa89df319c63d40e79212039c48844ed8cc62a7c32e44eb8cce173c32f44e989fe061a062c48f08f5030606280c108010a4e3f682931425139645688b504ed13861148a5d0455137e09580fa89b726e450b835b03ca0d8a26ac18101f112fe07c8357097905760a3815d028112f60a3817b028112ee49f89410201026604c8a0c8973283c0e480430341112e4b7896688931ecc3c8878484b3096450b44478816102407c419d833a298c0cf41eb838a072407f40ef83d6051c10540ed81da03bc496437d9c6a0df2222ce0d1c4d110e7068e20836737fc6e981b2888336a46de443f9afe366221ecd7f1b2510ee6ab8d6c887334b46a0439b9a5a351a1c4c39b07110fd66468ca08757323465343a9867e31da1c7cc6318ed0e0e6318c7c842b0854629417782ee30ba0d6cc17185d06460bb8c2882d7305c614413f827e112c6ca413f827e11246c0413f827e111c6b7413f827e0ea46ac413f827e0e3c6a1413f827e05ac0c881ad19e904fe09f8d2e82d70e040b5844519710e061c0844319450e061bf8441191d0dfe19f843f18f10cfe19f843d18c90cfe10a843b18a90a5e53684fd09f20cfa10ac199087230fa0ccc177033230aa0bbc18f02ee306201ac00f001a040c02a8215006909ce38c81d90755062e139818a81a70fd4069413d8a620a5a094c129174a04f41c18bbc831f04a40c7837f174d0a161428380889f113c1c04453850a114a25bc44f08a512d67178e40895f38b472044ab9c5e38fa253ce2d1c7d127e7038e1a8933381c70c44959b9206da243cda11b6d120e6cf8db6890336846da447d9b3e36d223ccd751b1911de6a68d6288eb353c6b144739a9e3592235c1a91a7104de656813688cf32bc09b4465990a3262231cc831931117e6428c9a88bb316c637445998ba31c2005c00b1895115e0058c488253115c0948b7c88af2de45c941759d2a05d20d5ce9302e9065674a8e98831b3a4c74c4123824630ca0b4c1231861002e091800b186904ce0b48c1a8247115c0c681ab032a048c0998be488af05a460f445582d230720bace9702e909467448250870339e41c044539cee0e021eace7507a9114673983d4850b393c142444f9c9a0a121cfce4b073d1136724839e86fb391c1be43879c8a0df20dbcddb036d06d66ec81b484fb375c13e83871bc9) (ReplayFast.packedGroup 6 0x19c41e545018cb618d42a844558ce2115221dc34b087511e61a5847885030d2c14041318c6a04c21d4c6350cb60ea21bfc6350cb60dfa09fc34b0cb618d4280813e832318d40c843818c6a196c1c041298c6a04a2157c65b055d0cfe32d8635067d117632d845c8017196c0058c5b18e10946338825084f319c413c4691869635c2347c65b18b11a3632d8c568cfb0d2c6b940638c1e288403181db045a1ad438243dd8f2e0f7433e81a28837285c20d8a6f030d0af615e86288d171ef42c786fc8d130edc52883be8d031aa44a086288cff00d40fc45d38ada174a33ec3170cf70f7c17c467993c617ba01ac03d019e00d233bc0c30e05014e01e805288af0f841da40e18ce2114c22b4061941e05240d380610421037606e80e1121119d62c687210c2909261248a2087570eac0b746738d6a1bf20a1c143028119c674189e51d090d2e6b3834b1ace208c6b4434b94260d2c6b444598cb6316422c466199020e9a2c3c58714210f9650b88e907c9196e62681e7189d15966398c7f0ac919367128dad0c3518ce4aa8e430a89063e31a8a0d1716063a2a2cc5f08ba0aac231813702ee11dc140847d037a048c62c8c6b18fe325465481850ade35246af8d731b0e366c6d885e7036e129c25b82510a8a09e4228844d1c7638a413e85c112de36b42af8d9718ae360c2d186331ae1192e05480a50fe212ec2bf464986120c02323c043064e0bea183c043060d191645188990531190e2cd8e288c8324fc48844d58306135231dc2650c7518fe1fa83888c7b037c07d4317862e0124507463b85ca03fc04882128c7318d41ec8a0f0b6608522d1cc5f0556319c2d140f58fe215fc07a829a8c5717ec315441981f60ebc20c45a9907620c440f85a907790fde1fb8a20833318d45d08559033118de31a818f141918d65ba85ad16ed18ce6528d5b02de1482318c56f1a9118be3f8857f0152029425d462d8e6e1ce407d4247839e091c2a7418f8ab2063a315c79d0f091626509846b0b120c2a314c933157224d2313c183030207e2312ca170806167a2dbc33b040216dc024825f033d15b61e2856c8c471e5c3c1461f82de3244652461b8b82384230cc03d01f111961cd84648c2f1acc49c416f8a0205ba1c4c50107110616280818488cf140423341378a0204da30ac7bd0e01014e067805307f1184e29d87a30f0917466a5854287c7285c41883e2878717c43cb878c85bf32541d383c305bd105627e84148a3724b4560892e865f140470e8383192232940b78d311a8a356c6b88d831b2e36b42e0827d1c5212d41c783f5071210e421d843d0366384c7128e3d089a0a14128851b04f20f541c382cd1c6d04866a88d5302420cba2d2c9b90a6d07de0fb8a128b2b07d42d285d1040d07de2ca81f6893f163c24f45dd942621f42ee461189761fc449b425b9422073c12d460f846e08c45104159846605642a4460d94220c7451d812c8c170e1c293ce110a4d182650884a500b20c4a302c97f08b6258a246c48d12de283a280ccb304be32c2091c5010246180c616412382463112301cc37187229a4612456981860402032c20b00ca0832203c1e1080e15a2300c5d90a790a86150828a83a3285c0e884e88bff17fc30180fa8397284402c83e90625071e0e581c7144105c646f823f136102f62dd8170808321bc55d8870807303fc17280910082011c01c80bc8abf304c0d68a0f1882310c0e68c2502d50fee1e983fa88ff0b242af40c588fe03122fec7bb0be2197a2fac7bb0be21e321f8ca0f0e161a741f845ef8d6625fc49645ed8f6a19ac33145dd8fd611aa2d2c1f502021fc443c456d879e28822afc3c9077d10262af8408893f1f1409d437b9c6e0e7a1bcca1306f229141bd44659ab60f1c508445f88ca117c6438c8918fe29cc63940d988020364209449986b626e42cf41b7836e127a0c9c1b7093105be0b7819282d305a462245018246311a24fc56d093d09f62b68e16835309f46d48dc28337066c28081a91a75160e0cd8d368adf066c69a427d84fa15ba0dacdc70369097e12f8a0f0f5228321c2c21f0709110600a8582881302542204405902216921aec0950bb905ee051835c82bb05ec0ae42db85b61012163c409058d05961498164835b06f40d645eb9022203c07d43d193ae0f422f4ca17061e061a202c4050a65179e6e281b48bcb25fc07145e39042175410345e1891610522c1c4470a65159e2b3858305f1159e2c785668bbf02b408045dd811e20743f984408ba7153c18045cd8fe2140c08045cb8a3203a408045c98afa04aa2e3c3e9078116b62fe8a0c86230c4424c404d8f72204402642158332085415781cd18490e2e1c583bb142500fe7048d851b3a36c46e285ac807300e401f820e8b8b36b42e0c56f1b8209f22dec02100321e143c187c31566027c02f45b98f3a16ba2d6c1b50ada38542a9856f04fa16b46e0404d8b6a1e02025c02100320b9404f84e0808f011c026820e80830104025820e8b6f28341008a99067516d63a0873f01f50e2e6d1838b1b4916ce2ac8a0c8aa738247088e2b096a12dc128854504f211442a9844c8b63270c1f54343868616be3c28ab30f0516b66d68d8f1b2d11061af87e9083106ce22081b28b5722c445441a7941e069c51c81a48b530f2450945a78f022a943c445a592fe2572170c2e11421))) (q (q (ReplayFast.packedGroup 6 0x11c4234845b0a82207c4dc88df12fe047c3a387490bd60ed40e983e90f7a03d2088cd3d142234a41e3852280c717c403140bd8bae02f2079c2f1034103561a385dd0d020352031c0630f7a1e02062c1910221018e2f8806280f707d42df830a80c72844238846d08d211bc22d854100f6079c2748025142e05a403187bd142e01ec238846d08d211bc22d854102d200940f384e901e6270c4e3807b142e1314238846d08d211bc22d854111ae079c012897f061a07e40a3833b0d6a08640a98629041a097c04c819e80c710dc031835b0eaa03ca031c469142e01ec0f38169086e13f427c87bd08e211b4234846f08b600940f3897f0936031431a830d010e09540fc8063028e06943ce878483e70f7c45883b881e725fc46b868106aa079c2ee80d5861a07e419d86b502a21c1437e80b7019204041ef810d0ae901ee012807b142211a423681e70866285c22d846f08e225fc2a088d701a901ee508897f08e211b4234846f08b6150446b81690d02079c2198a170a2a061c1ad802509d21ef407a83e90b8e01ec1da83df01be230c45485eb0b7603ca03dc7bd0dfa163403d40d590361454340881d076a18bc1f480d482f70e7c07040f58d3603d41ef83b682d31274508415386b6271c21a82190421050e180833d05f9047e40f85a482230abc29f8214804b00942d683a48217231400440f59162206c34d407d84ee24da032ce3b1c4a0dec07040498b7607ca016c151028500ae3f58640804b284401280cf00561d0c39d81e70b5a116c2378049072200b2024c46f08b616b4015806500fa126c234847108da03140128a5111be25fc088810b00921ef43a187490e8e26e446f81e7103e275c317809d0bd61a2423f83df079e0f140fb860f0b1a19cc11740c98d02020e2ee81f6805b20ec180802d06420b9406484d909a207e42a4814702a2084404181ce8193275c171408384be16f2024c7bd1372250407181530b1e039411f87e9121500963de802b0e761d243a380651372237c0f385ad08b611bc236897f103e28444eb868105c618bc1ac809d01060e44268802d05f20c040128049064207e40d182e5028e097c108409d903e1d243a389b906ba08fc2c785670b920f7c1e481f6810725fc2f5863907be0f2434d407d893a284203bc7190e420402032c497142101860a38406808b1fa4235402b92fe11c423485ad03ce285c236802b06b610d44e3818706a201dc46b83911386116c2378a11008a0f840a381410d6a18a4030809901de0834032825d00fa18d2030c08303ce116c237847108da0c040cf825f0f3a047c108806100fa091a022c97f08d216b40f38a1708da00ac1ad8435030e01dc46b85150d020d5407a83590f7a01142df85cb02010116238846f08b616b40f3802b06b6271c2368469142e061c1aa8391086a145403b897f11ae1a0450880f506b20be4180867b004a097c3ce81f900c2051c02281ce80f7195428f4077892e2842015ca1103ce11a42368a1700560d540c384fd019211c423785ad013a235c219807b08b625fc40d881d0a2a1a0431780d5019a033c34482b307be05ec04c85c30b7e0cac080800302d201da0bdc8d70c5e25fc34081e708b611c42d683590222042c34585b70d6a1acc0fe822e81ab03543de835902f604042e784eb0cc6219c2c7863d125905ee0bd858d10d6198a064c49d1421027624b8a10805732743388d3d0056170c0f3846908da03242df8675059a235c70e84e91af22a747388e0912fe363c2ee8681013a07da34dc5dd0d0207dc34cc3590b9705ec2c683d7953e198a195c9e7156618bc2e5416984aa09a4118832b0426051c1f0828b054e0a7c49680ff0d6a027c117409d98be1174612851702d21a3c635845f026e0eec2d687bd0b1a146404e813907ae31cc6a98c13055631fc0998c95185a2e2c6548c410c6e0614346816b0336168c1578477194a0e3c140816f07ea11f42c183891a9234cc6af8d450cfa356c6c386911b36360c6d88d97032636b425381b50b3638a471d80e1073e38dc7128e110b8236e434bc5eb0d2b230c4544675892e2842338c49d142117262e480fa8c931ad42ed822e8677051c0a0402b88de285c22d846d0056051c19d83df11620c0417c802503f20efc1848a10867716b419d849d14210cee0798a10858304340e7419f8cf6098c3df8784816b02d419d80b3017e1c0205ac0b501861c02079c7bd08da11a40f3846f08b611c44bf85410f0a1e7446b80f30cea19a433881a0805716b4015825f0f7a1e12015ca1108de079c2d6846908b611c4236897f02e61ef446b87850f2e1e74015819f034a009433a82c089d3285c1a384e8858305cc24d8541142e03cc1ef88b10c4210541808649058207e4108814109f21ad431a81db0e0903ce50b8695068e03ca34aca17030e13fc079c0f30d0207da33dc1a3062e19ec100467180920cea324c5b707be18e632483be867b012419e4635818a126c31a863880ef031424d807687f302d420642b39042075c15981070d5e24b415380f8861b00f41fc830d05f9196e2ec89e300811146228827880ef01dc31cc56d060101de03c856d144201dc1df46358936153a319c25f0f050d2e1a5865b0ce218ca2a2c6710696196c2a245538cb618e2197c67106960cba10ac65b0c6a085201fc671007d154633885528797) (ReplayFast.packedGroup 6 0x19f423c8189034e35e46c3848101920f4c17f83211a7a363c1a58d9b1ce236c44eb864b0bce01dc0db866281930eec6948c130266048c22c868f171618dc2af868d18da117c64e813702ee0f1c4bf8a0d0592031c6dc86b90aba10142738565195206142b7847518e6168c652816f1a62174433e84790312069c6bc8d870902317c63381e501920eec3618db11b72179c0db82ab184a2e2c31b816b0a2e0abc1e38d291c8635e469e8d8f065d09e61dd84810556317c69e86b718e60b346948e1d1c8635e46c18d9d1b62179c0db84a7082a145c157838f07ea0e24320843f1b5a170413e8e291c7611341428251032a05d413c83d51c12182a20acd790d6e31cc34082cd171618dc70e83bb1c8607d42b98e711b1e15121c3c8b70ac5069e16486c4831334a46098133024611643478b8b0c6e157c3468c6d08be327409b8177078e25fc5078a0d0592031c6dc86b90aba10142738565195206142b7847518e6168c652816f1a62174433e8479080e0aac0f28c5f0d0230940b583bb1c8601fc544818907a60be417f8317007a01e41918329061212b430783bd022212c4259869101a6062c6c4848101a2043420b8517055e0e3c1fa83890c8236146ce8db10bce06dc0d381511ce2134c01986b50d15069e34c8e710829062603f8d29182604cc09184590d1e2e2c31b855f0d1a31b422f8c9d026e05dc1e3897f141e283416480c71b721ae42ae840509ce159465481850ade11d463985a3194a05bc69885d10cfa11e415581e518be0b34612816b1c3a0eec72180c90a2e0abc1c783f5071211943488d890902104c6bc8d831b3a19046d8843f0bce36b40db85c1094e09f47148e3b089a0a14128819502ea09e41ea83871c6e38947048e1082a3390c20a40d1941e28342738323080e183c0f2896d039e052427980330d6a054402e86290312069c12f878503461efc13140338a9208a401980d089e7101c0f2850d098213ca209c6b9080e079416482fd079213fc17c82ff062e01e419183210c1e0ffc12f8a590b32104a064cb8b0c6e15744bf82c9078e1a041668a0d1a5238741dd8e430a7a0f246bc80c9137239c469e8d8f0a8914f63558a0e857b0c2c19e85bb057910164b4896d12ba28343cb815307ba188c4e38785015e1efc3d8853d04c60c6445b8563139a1d2c08e40c792fe2834458840512ba203c0a986c90f7a031a364c1e512fe25744b18a0d11620b243408a0f0d561a040fa88b107920c2c19e85bb0c521abc2f546ab85f20bfc18b8329141a07d420b810d0b7e03640e7830b04be099220bc1f50976105c0804699847e047a063c80f141a02d42dd85eb06d61abc0634579814a1a620b1c34702c514f62bc8a0c85f325fc4ae86b905c20be229ac5d913c614d432f853d097618a449b86ab0d8f1fc41ac46c5868e0f2431c46c39b1e366a1ffc26509fe00e2074c0e903f90f5e2e783fe81af0d641eb80d68d8311f46cd83111b62179c1bdce1d1c120b341bd46bf8f92042a35ec2af0705105670e82cd094e382420a447f868e11fa35dc58f0df91a5e45885f30d2d0cf647d833c8d73123446b860486bb203c1ae46b793c61fcc47585ee882f1fc43f584168d4f157c34646a39aba1a42350c5f106191a7e1e483bc859f0b3c298467b839201ca334c669071119d65c58a0d1826283c5d0855904290e863dd83a08ce709f47144671871201dc334c4fd07e9198e157832e8aa72e2c60982af0aa519066948a111a7a0f1c10044659a521192031c063082518f66a283048c6b0aac648424d849a05e2317cca90309101e29283cf080d177e2da87bb0b4d175e223859e8ba71ee42da85a68b97203c453804c8b93310434642f785ee0be22dec961158625722dbc48d11be258a2d2c32109e116162f38dad0b3617042a8427384e630e2182cd5b0d210bde18282f6829b053425d43398672183a2bac16b055d07b60f481ed01f101263a080488adb1d0c2d3420d841a29641074567878a0f3c507856d038e09540d3455b855e31a2291c56d05fd0cfe5d08559067d13f6157838e89e7084412a840889cf1ee42d3875b11ae15844ae44d9870e13461ea8278898b34cc6a2446f8ce608a222ac5c11a6236b46a28d970897356c3488d82876f14641db4077986e30e40ec810d00ed10ee3dc85a6810b32940b74081810a020217ec043064e0bf21d4cb8b141a2e842ac83a8882b166c7148e3b089a0382206c48d12c5102616485d2880f097420a43df82221a4217fc30114720bfa1dcc96d0ac609dc4e7893487030e041c441438132050a1dbc0e90bbd0dee253859b09e6115219ec8fd05310cae71889431c650c363de83a5155e1e12160c02514190ace28684f90869080621c843a83fb278c2e685ee80131efc00441d381861032012c025056a283a0d2c5850cd2068a0cfca0f12de0fc20b4c7f10535054e316862281eb22042ad40bd8e8202f206ac10d0975031646b844a81770b041c2409d984a0312031c0bb040100960318025103e275c171402580c6009404e85f9023e1d1c11f87f308110276031881f0b4a018c237846908b611b450888df133a11c42a0864b004a11bc234845b08da018c46f84710a8225fc340809c804b018c4dc88df004a11a422d846f08e211b44bf8a1102e6150440f80f509ce1ef406a40f580c60094236846f0be2)) (q (ReplayFast.packedGroup 6 0xeec63d8c91010a34c46a2830504861204188821314220c8462f840b028e094c1dd821b007e0d6c27f86410bba19c2109c3e10cea0e3c31f86c30c8236c46c285e70b3615442e08dad1b1e365a077c14701de084c27c824684a713042858211048f091c122854e80bf027c02f40d38d42034a0a9c5fb1022203c0a940d39a52327418b82ab18e6304c099812318be31ac63f8c950c5e15bc005846304a207945078005151214944bf8e4300fe284469e84a509220f1c16482531a92309423b8d5f02a230b413180d312fe16f47218811101e0c2411f836e8613382403f8a11141e0b241cb82ff064e149424880d106420c8c69e8d29193a31cc60981330246002c155846304a20f1c23b8c5f18d631fc64a862f0ade35246af8263094a309461681e5077639c41968ba1092a04a412f816b07fe07dc6bc85a3045e02142408d311a8a0c146c18d9d1b62064c2a9838f0c7e190421f8dad036a166c2a881a91b1e10f2069c18f01a60ef40b583c503ee183c63383090996237c1b6896d12d20cba184ca1104a60c22197c7bd0be20e943c2899d04be1e4c085820f06320264185432d942212440f2851302b215240278421013e0a5c2cf4317862e1cc421d4317941e001417c8a890a4a25fc03f8a11094a124416487b903ca169c39f87410be20d0c3c287930f46094c0698151077a0f14307875b0eae042c345835f06da25a418c830b0b1202641ad820e817b17dc05e430998f638247388a1105920f1c2488d3d1b72327454485251a520eec03f80d3077a35e41e2822f049212046488311010a34c46a283051b0636746d885e70b3615442e08dad1b1e365a129c2c906120e3417f4249990e3224129824885f325fc2e585bc85c7073c10f403f9ce200fa139c273186d0b563268e3681db360c07642bd83f20cda159c3d303e60c2417f429f9ce20f2c0638e1084f30d442994151916205420cdc467033504de09b819a82ef119c0bb4251826e05da0cac25103290636128818c84c719f423c42438cfa3622117c67d1b0d048e091868e830b32ac0c241f798861a320e0caa30c2503c62f580f0834b069450641bf8566285a026c80f009906ee00884408317122c2034189891a18120bec73f11ba1ac4144416f8b1a1972074c9e301d1036e31480db06cd050e14f828a800b235c0028a1713ae0b8a01dc2d50075028604580a081370334040c09b0101031e06385c0822322e42d840ed9b62365c2c240539a92357a01dc17d00a500ce50680d706b21dec0d140078f461e4c13b4005800a25fc4ae4005942228342f8803309520b840dd81b1037e06e4507816f022203b46dc82e11a7a0f1c6948c130266048c22c868f171618dc2af868d18da117c62f8c670cc2119c0bb8477079235e414083c5079e0f4c4bf8681059a00cc24984a9141a06ec0d881bf038206e470e83bb141e390c35c855d03ca0bf40d082f1000a1ee435986790c521fdc47d821d07d21a6a002cc730b46183c655822f045a06146c7850d0ade11f420485671a92095400381491abe00ec704867d01fe0c446c38005094e366c6d885e70b3638a471d844d01c239c44dc84c703ee083c343814282df0bfc193832102de2834019897f0d6618a435b87b913c6283c17082ff03721ae42ae8343065a073c08684bb0ba61e1405887930e12030c2ec810b0cca22fc1dc416f83ca0b94117822d0a1a1ae450784070a9e0954003832d0076073a079c2ef01e503b64bf8681006612a450681b10372283c44c880f1022258c44f86b912d225b40d08317001203b420982bc8013277c004411185c228342f8811082a30f4c12181f2822325fc506879700661ae42ae83dd12da1e143df86f304c618a2076ca0d03ea0c643c98683080100ce07688d7006503b650b89d705c503ae64883aa806728342f8803281a70d1c34f403380662842068c33905c903262e080c79b5a01de6c78d968067031c6dc82c9078e0b346948c130266048c22c868f171618dc2af868d18da117c64e813702ee30940b58e1d0776283c4bf8e430d7225742ae80c90fe61adc0758c730aca34f46548477030a15bc6a48d5f0cfa11e4019896912da28342e1879707ba271c3c287bf0f62098c18c893710b627341c3403398be168c1558c67194a05bc08886911b1212040c483d305fe0c8403b8a0f05921ae417e82ff06420b94184832900f20be401e8317077634a46098133024611643478b8b0c6e157c3468c6d08be327409b8177078e25fc4ae8d3d08ee1adc2b28ca9030a15bc6a48d5f0cfa11e463985a3194a05bc08886911b12120415581e518be15746dc8681184a05ac03f8a89095a0ef425884b301a6062c068810d082e145c157838f07ea0e243208d851b3a36c42f381b702a239c44eb84d301da1ad40194077834e1b0c6bc8db10bce363c0db834b065e39c415789d70c9601da0c4c3c712fe34f46948b8b0c6e157c3468c130266048c3478c6d0d6e159465481850ade35246af867d18e6168c652816f02221a446c4845908be04dc0bb847708f2157450786b91b7209e4209852b034d03262ae897f12ba283c35c80c71b720b241e382cd1a52304c099812308b21a3c5c586370abe1a34636845f193a04dc0bb8c2502d6283470e83bb1c86101462f82ab09ce319c63985650b4632a4652818502de15bc69884750ba2) (ReplayFast.packedGroup 6 0x25fc308441582fe283a209c28f07c101d6509829109e201d41bc40659c3a0b3403241cb94220b7424e81ca81030f8404042ad87d20ab2204c785155e1e0218aca11094a016418a8608880f283c3ce8334880b1fdc18943fd839e091c1fac09104190f966128a0f18220f642ba428791da25fc143437f910a222451142a191ae0dfa146c28d05410df6221837c86d32844165826b07c904661b4811886070a4418143e594220b440e7858687c728440ac80ff039e0a8c3064307890a006400d830687bb20c429b41b18f621efc18c41af836206bc18943ab828e091c108431594f60c521bfc97f12c50dd6509859706e90b7e633856519020b7a1abc6b50d660892070ce3b089a038213cce0904f107660ec83d9141d057e07c835702be08b21b0ca1710620d82157ca1713ae0f8a077c637037a30b42e4816b055e03bc62f837f05560eaa1eac0190036007402743cf918e0fa427543cb89aa121423d43c390361a521dec7f706250ee60fc833e87530a0423e43a78f7a28343ce85f10f09091e1908327048d0e56138813486cf0a8c190831e86630b94198860e84971a744a08366848f092c123425791b6095a07ac9e301e90d063fb81ca82d307d40b4810084c312ec487802b04c10c062a78341060103162f580c4844308641108210871b1e741c64393836a166c71484b51c7603841cf8e370d2e38946dc861a871b15ac3c141f184d607c21c4c05105610ab61f083bc849f285c40f859c847708ec2a7424b849e092c07f416583d2057209ec165027a0ab21c3c5eb11510db62ea886e852b242414a82f480e301c4172414d927624f40a6435f8b26016432c4173890a05ca1a5c1ad07b21722102c2050ae10cfe1f48456867332440c24337942e1d0c4ec83e4865f357c13142c185820012076ce09045e366c241831101d90cb65088d3d078e18f20cac1f50e3e0c620bac19502e90c5e0f285a08147028c2bc43099b5a06d217cc7bd0d750bde2c18d4882771ee42c7813a8567275c28a8086853f0f842e342499b2e36c4124427f993a0212030c18100c109e612182630d8100ce160803284af1fa42b84249832636b412441ab86b626e40c340ad8d6602b20c6c18d0355094e01e830e849306d41bd42378d02230c314857909d612ea107c8c30a69076e2748a8d010d069e21684230865063e16485c6831304a40b541719abe08ba072cd8f0879038e1a383c90d1102be0fc81fa810f0d1c12b4033810e237c4bf80051422258c4b4896d141e16dc2de849109422834164803f031607940c4803309c6133c2f88253074a1d1c3a485eb034e18e41e9832e8067001450884a5141a079404388df12fe258c4b4896d141e16dc2de89b90a2600fc2d085dd0be21ef401984a50f7a17c40f289b911be164428985a1059209e42508491031606244bf854901ca0e943c286b505661d1c4ce87930d161624085831880670e943c2899d0f26042c18c846b0fd205c405780b101c600ca0c4c23704621022043c087000a108a043ca11077600fc0028d8f141a12940f284e91af234a460981330246002c5c58637035a06240cc81f718da117c33a8c6919020e9c0bb83c7184a283c2508491031e034419f818b010e092464881850ade11d4140847d1c1225fc2de87bd0ab22e847388e431a7a35246af822f1b3636c40c9820f077600fc0028d8f141a12940f284e91af234a460981330246002c5c58637035a06240cc81f718da117c33a8c6919020e9c0bb83c7184a283c2508491031e034419f818b010e092464881850ade11d4140847d1c1235246af822f1b3636c40c987bd0ab22e847388e4305f236e42f3859b0aa217046d68d971b060c146a28d3107560dfc0ed8c5e841f31cc1d483ab1a6235141828d831b2e36b40da859b0aa20a7c0d48db9087a203c40886410702083c62f4253941a17c4186421391c61cfc34986a504fd083e31683c283b71cc41e14189831200142114189942234a46098b8b0c6e06b45068005007e04cc091800b141e1294612816b03ee31b422f8c9d04a21a8464e83c7092212847388d290776390c62f81e5031e319c6c784e919020e9c6bc8e090c5e15bc23a828108fa06246dc831101a20abc07780851a6217441178d9b1b62179c2cd85510b8236b46cb8d83060a34f46a2418989420794248818f010e062c16482f903f6183c1c981890659063e164818b00f2153c291403f88da00fa0c4c32105fd03be62f8c67070618d2069cd9d1b61034661b81db187102de62f837f055618fa03fc4ff0b3d00fe01f8a0c80f3142c27c8436807f1a8405b82ab03ca00146398a0f12fe16f417080d3072a0bfc03c8a890a4a317c2d68e4300fe304c50884a50376063c1938c25035a05ac06881f718ce1ef43c2825f007e132c2db820f04220bdc01881470c3103961f0815f0a9102de50780d30b5a0d0c05e897f000a16f4170839505fe01e4544852500fe284425281bb064e0c840f287b908761e143c987a301a20ffc3ad87570dfa1c1405880b706be174c1b681890fd225a417b803d04260c8419383ff081603bc24c809907fa22040fa84bb01c9084e07c80310216083c18c835b08d50396072890a807f34f46948c9d182604cc091800b18be31ac22f825114220f1c23b8c81074e18bc2b78d491abe098c7388e09076636e45448525141e)))) (q (q (q (ReplayFast.packedGroup 6 0x28441f482e110360eec4618d8f1af2285c0f28e710bc6081c0ec86510ca604e47048c9d0b4e064c04280df07be360c6cb8dad036a0dec721846912b2076c1a0845881c32844089809f05c501ae0438d79171618dc0de812300160244636845f0aca31cc3cb85a3030a066c50b8c9d010a160c23982810a5e390c6dc83a3072e0ec4292852b14261e8c3c98e711a7a35242a1822f1b1e0eec6cd847d07be36c46c18d971b5a06d40db806b0a263874070406b9422284c50b81e5023201ac2c98059022e044c4bf87bd01f9038670482cd0b36038209ec59300b225fc30a87bd0bca0dac0ca85e28233206c0858a1703ca04642ed828310fe21ec2b182a08233206c46184e1045608a43e186b5054225a44bf86fd06321944103406b9422091c10f82ff043a01ac033813d02cd03f61ab86fc810f021c3cb825f1422285c6dc83970762235c0f2826509fe110c237897f0915021e5088a1703ca021c286851109d20b241f4825f0f2e079413284ff068e0c6c21a857b0422082c118818b0792110c0c7846f05fe03f42448118886b0f2414f431b83ca099427f80690792110c17f40659c3a129c03242dd8caa195c37e427b8a260c6a0a3ca170a5e07940c384350c4e051c0fc409181221e746094091812218dc5c541cb94220fa423c406d9422072c16e83e900b201b413d44b3984a0f6425944bd85be18ba10dc363151e086a010c019004200e222cc9e50a35027604e838e84eb1e4c3d18a22805309dc13a40278052009a20cc7f308310ade15b80ca849b11646d14165881605920e2c1c502920932239c4731a7a35220b5c63702d50af601d82bc881b25fc20644b5903616aa259cc2d0b910d3e408834e855f2364157446f85f613c402183fe8533138423740f19426206c14c40ab811e1f1407888c3015512c663f8c94804f009c18944ad91ae25fc49a44a98d5225ec38b87088703317c1558380894323bc4bf8423126d126e4bf8616892725bc4b1449192de258a0b7c2e1059616f20a6c4bb029a05ba245c48d090a258a110c265090a0c1c2d280fe828f0cec0a3822088f32844152860882231e8c08844758d520be21b6c83306d90e2628285e0815f02bc50b415b82b612f209ac49b02690a8e50881cf094a0e24128412d839e0a8c09643bd8b7e0ef209ac511026911b62548134879b158c1e643eb92da1e8c45a89b507d504864bc896912c5014e5088d3d0242014a233ca170e8e0aba1b0ca170e920d82232c66d117e197a231c7bd0145042e4ef87c112fa042a22cc37f1b49110e1908327007110ce4bf8680880b2844164844287af25fc4ae43d193ca275c21a43bd8cce22041eb43998b5a206c50688b1118600444544393918e17642fe437585262442095c81102550c06201830086d3121416586468697283c24281c50341038671484ab01c10196714806485af079c1b7418383060b5c298432d8bb2230c3dd86070cbd0c0624282cb0a810bd620881f884d3176c2ec822884a3153407f414f92fe053a124c3a702e6283a072c5c101ca36ba055c5d9015503660d180d90ad1027631b809c842b140410a8a0e840b03ec2c784de83b7012c1b441d990361a5a0e8c7430be9020600a8080837f02541024173859605ca043c087142d054e0ed8a1680132614004407980f2285a03fc07f142d050e24285b6826726bc50b412f85c2101206ec8c7077902f641080bc819704bc6d1409186961a9a023c04701220dd2061c3d1142d017e29782d301c500de011801f03b100c60188037041900460088a17101e20441c58a0c809312ec08087f10afd00460088a1307662044407836f03ce08fc27440118022283428983ad07662044407838b029501060ac83d500be013a008cc9d074e304c099812300162e2c31b86a718da117c69482511a7a28441e38477101e20440088a0d113e0eb444c88a3076616b42e5856502a618bc042856f1a6217441968263048607944bf8e1d07160e943de8e7109d211646c78d791c120eec2ee8d9b1b060b3446b869b08fa36c46cb868107c2064c6d6808306b2041c1c9858d01961992008c3a7171618dc3538c130266048c63685ad07660eb402485650016117c64e862f03362834507889f1132228c1cc82e1102234a45088d3d0ade0f1c23b8d491abe098c0a980851a620cb40088d29193a0e9c1d983ad0092054c0428d31065a2e2c31b86a7182604cc0918c6d0aca002c22f862f033628441e38d3d08ee15bc6a48d5f04c620440008a0f0866390c0f28699049100460f2801105260a3c0d5864505ea16ec2f580410002204434c40418d5e06ac46b897f0492390c004887b0c52255400380dd0f0500460c581e512fe005c008800105fe050c15388d7064e0c8c34c81ab05ca1a04124814b037e074472185150a22020c1808041125a030c134864882a731cc5c586370d4e28340a985a28093283445180010092118c2f5419d833a283a231c08d0bbd11660f3835b1332061a22bc8d907a1030e3de858d0cba030c0f742498486092215bc115056d0f964e089c31445027604e83e4849339c427481fb142635e46c78e090776360c6cd84810491110e0e784419422087451e831c88672844170817287171ef411f85a682f738dc737817a80cb3824032412f9b4a0e2c09743e78a5a0f9c1df40659c220192052c0a9014a) (ReplayFast.packedGroup 6 0x114217dce71096d0b3e7388452851b39c4228402191ae0082131c41901f5003600682ce844f089c50b40c38186285a0f4c52b051902ae16482628113022404680aa811f023c50641d5837a0752032c1e900c909de13b8a10837b06b40de429b925224ac14d413182621722173c97f12c50b8e46b896912ee2592170c28109010b6610980fa858f0b2434f42c185d20c7a087c52b0a22043a11dc23b039d02b64bf80ac80a3073c02880fe833b05240ce4239991208e4643408592ee25a4042407d82fe01f2157c03b03f10a9e35e822e853f02446c1429d860a081a14ac2c705590a3628783ed072909fe1e482c9053d09de17b8276839734c40e5427b8ab61af20e5c1fb039508562eb8a16811f02340478214844b2364112427998e60aac3344277878e05c2117c2ab0c3d08ae62f822e83931f0c3dc822a80e70eb46dc40518392014403941db9a62076a10dc59304350176699839a80b7017402d83f284eb1eec3004271837e16ca131c4a500b20fa41b34257941e05fc24284b880fb121403e4251878e2842105c1ad0966304a0fbc23507e9072e1058d3d1a89025618c811c8127024c04a87490719005e0a182fa802b284400b801505b2072a092ca13024a0c2a0d6c1ad0b9207dc301816a848727942898936846714bc24942318a1a14442a740c39076030a117c6bd0556187a0c8cba10321089e11380c2832315640c8422989fa152c0df42259372207c2bb421b80b21bf210ac56b0f3a0dc2108c8c306bd02be28981e5015d06260b584fc825304a42e481f70c06062209ec1bd0ab60f64609413788ba04da023ca130f021e1420481e704be011a098c13d0261082e6b0822e840f358412142059ac2098a0ffc58308e507ee2c18d4a83c315bc23941db8ade352a091c12318d5002e091800a83ab08541c141bf842a0e3a0dec21518d106b631b81ac836b18dc0de4129825206b20d3c08d012e024c4bf836a830317fc1024065830201920cac457142d061e1578a16830b0fa41c9418391be1242050c0cd014103b604780ec82cf086c50b415b83c2056a0a9c81d04ad051e46183af115104de22f84bd026d04f609481bc827331cc15584b0825f17ac4b3411b874e1052050c349014102ce05983f8823317c450641178f7215b2089c04b0545043e13883ef08d903f61be84d081e3207414e40ed812e089c0df40e18b1e1ef427640df942e17c42ab40af89fe14bc20184f481231a8c69e8438810f0a4c15340859276046a040c5b5074101f6169852f08f50196208833a80ab17ec2dc40538e8e0e92010c793079a09d2002c091171618dc0de812318da159463987970b460614005845f033601a4002802114220f1c69e8d8f1ce2285c2978c9d010a160c6a48d5f04c601f450882c9142e2a24292852b07d20794289815901c2020450882c907d2144c0f2815901c22a242648065043e043c02a8117008209ec0ea828d00a603e2040c437010e102c50882c907d2144c0f2815901c20f5402a8117088e0894040842104a1021e10f832506420cc4114842708420c4a03ece1d059a390c70483df0486366c2438311094e12dc0ba8451089a38ec714859b0a12179a029c1ff05cd008650883c701222e2c31b81bd024631b42b28c730f2e168c0c2800b08be066c0348d3d1b1e001450b81e50042144c0ac83e90592054c0708d7900a60a046a48d5f00fa28441f48a170a2607940ac82c901c20f540658c9d010a021c2668065043e015408b827b015d021e50b81e502a635e473886251c860f7c076407d86c607ec032821f022e10ac11240658a2628440f2832506460c8414b826f00810086508825f171618dc3cb87930f4631cc04885a3037a048c6368565030a00146c7800b08be066c034802104fe35e41408a13077611f41e38d3d00a635246af822f1b3636c42f381b7077639c470482cd0b3601942e08dad1b2e0f7c6c140538b063274042402194220b241f48a1703ca39c427f82650042110c27482b3068e0f241e080cf021e033464e82b1043a17a404283df0fee390c2c184a10216014c49d824d04f101ae211807c80d334f450883c708ed00160358db9010e284c4588d79171618dc0de812300160244636845f0aca31cc3cb85a3030a066c50b87a30f262a943ce8e7104be363c46183bb103622a40858a111a7a34a4170880f102204f41f483c70ade11dc6a482811abe11f41178d9b1b6200141d6835306a2327404283df1b06365c6d681b5036e01a45088a1703ca144c0ac821f039e08d42a48119085610bc1e5406980d20b0414980df1ce211a4721837a81bf0dec46b8e4312aa060c0a3836f06b60a52034ca171ce20dec72183cb03060c3a002ca1314220fa44618811101e042c09e82e1142e079400281fb034e01f2002ca1314220fa44618811101e042c09e82e1103622c450b81e5000a0e640a581870b8e27941ad88d701be235c509881b12fe0b0414982e901e2087443d806881bf04bc14d836d10fe21ec18c81d90ac609dc4bb80da80fb10a418940698fee01f2002c8ef142628441f488c31022203c085813d05c2206c50b81e501be21fc43d83190ac609dc4bb86290d6a03f4477818b14220fa417081e513ca144426189370fee04bc10e8469000a0ba41d58069053d03f626d8549122208cc11a8293039e0b0415840df9426)) (q (ReplayFast.packedGroup 6 0x8d4141842b04d10116509897f11ae2834219862903ea1abc0e9403f9c1200fc0c68c9d11ae25fc1198c131b7228341be80bf14220f1c69482ab171606d462f8123027231cc10584ef0672187c0ed800b0336078450983bb1af20f7c1538311059a2e84138805d0896034c2f3834905f605d4146831506761714320843e807f0634509881f141a046406880451422134c4dc811f13ae235c173896912da12341eb852b12fe08cc0c582c903ca042c18c846b05261fa447e82fd007e08fc05882f9013e1ad41f185490afe091c1d84045941a284c4dc85dd11ae0b9c4b4896d01ae042c34c83190089063605f8a111b72284c1dd8d7905562e2c0da8c5f024604e4639820b09de0ce4005819b1a5207841e382cd1c1206347048db914260eec6bc80bf05562e2c0da8c5f024604e4639820b09de0ce4005819b1a52078450883c712fe30944eb8183103e304c0b58d3d0c6209441538311193a187c290844b01a6179c6c78d970b8a0bbc19d81b3048210f470e86410c7e09e416a85170a0e07d428f829b05b9063664e861f03b60f7c15383111b1e02e42f3834905f606341468315067617146cb844b1a7a1482021c327008619ea009c013019a0af206bca0d0bf225fc3de858f08ea035a05fc6a1141902ce05980bf0e05025e70482e1012d08ee4bf8a0d11ae1a0405280d6845b0d2419d835682ab073c0aa823b04590d8e47e857e812f0c4404b43619c120b341a4864306af0bec18a832f851a05d2120ce09059a0902177c3571c120b341b882ee865b25fc46b837a81130a741608089062235ec25383bb06d50bc670482cd06920cec17842ef862a0c1417742678cce099a14fc05d053d0c6e19d832e840f0eec10340978172179c04b43019c120b34321834905e30bc418a831a812f38241668096850f0a1c0eb42418a3a38dc25782410659022614e844b040a0cc404440c99b72032433942ef85de38dc1808174865b0c041778174863f38dc18f42059b1e08120ddc5b5037507ce50980a701520f3c0f9807a8513029c05483cf00f60f4c1df4097894e0d8a044c3110bce0d82026c5f101120cb40268288811b19cc25782fb02ea0a341b68240810302f40ec808d012e02021b5c0b905f6179c19ac33502e904f662f813c86c3190c1a482cf062a0daa19ac643065f0c541464325871a285a12ec3db04ba0e22120ce3d04810c7e71e839e859f38ec16742859c760a1218ace3b04810c16708844483f734cc0fd43019c86136217dce4305f50bc6721831e85df390c22742c1865e0c92102c20506490a061408324856f0cbc23e42a7865e1202103c205090102460488206853302446c2422b860a361209ec13d054d01c60388a12845304f4115409d86c2285a007c22901390036007800c81870d1c06141e9894607a209ec13102790a262f985af0742188439f814684db0fa423f41e389aa0c020efce3b056d0676201824882bb284416483e900b2057400a803b043e03e4156854f01360bc41778255033a0a8a095c57d0b1604aa0e9c811142622c42f585bb02490726507879d066a0fc4041407b80f6284a0ddc28901f505861f482c907261a24252805903760a94160415f903e237c4dc8590817f02fc0e9408f811e075a0acca13093209b4041411382d6069460940d18f621e4c3c240c7986e30e406881de813f027c11a81c90531022e0ac811280a3032c063401d94220fa40b0803b002a0c5400e8425097d00761ea8a11007602ac00a82e502bd0066506801900360074193804300a219bc27686fb002d01c604581e300e10fb62f88a0c8267285c41b88e502650f7e69e8276879b164c06e41f183e203e21a2c28f068904c6098820a81fb382416680fc87831fdc220438f971628345d08559037d08ae11581cd071d0a26356828887631fdc3064377942e275c46c89b9103e04ca1a2c34505b5059e27b850d02cd0dce46b82e681cb10fc072433180ee0cc2038c20d06ee01c41b94365942622041b241bd982606f462f82a6875f230c27543658b7e0d92017c20d005e13821d6c09b01f10eae2f88238855f059415741a5941a17c43ce81a4874b1d1c3c1439b8f7615b2096ca11025a03fa1ccc7430f761e021cacb8b141a06b415a8c12869f08fc327834e871f317c60881d5071d0016002849487270b2401d83b8871f0aac30f438d8e861eec3c042398f3a16ba094c12918ce31ec11c861e858f0fa4163400b8246002a128c25102e1099e2e78266831330940c442d597160b54506436191d20d841eb84670bd506465c5819114190e0e02683d680f701ec080437d8be21ef4002878485ab2e842ac809c85770aac19c4189941e30441ec8188812b0aec04a42b7856e0b52138c2ab18e6317c5c5863f04e10d5e7098356854f08bc153853f03a90dee4b7896286e30d24166416385a6058a105c1b5041505ee71d8e111c4a0d240bd431b863605d21b1c6431c860d8a1b7c96f05410906721844c8477090411d43679c760e7a16ac39f06cd0ade19582b705a90db6704851c86cf0b3c1b3413f827e06a21b5c28d02e90d9e146818c826304a42a5813086c70bec71d818d089a0a3219dce11067506a66d681a884fb09f4255435784fa38aa1a4c59b09550cee2cd8e2a866336746d943259b36120a005c00b08bd0c8622e845e863f39bc25b431b9cde) (ReplayFast.packedGroup 6 0x42c19b8465136600840e84019971628342ac8ba1017e317c60981d5033206d4091813105be002c5088d3d00ba0aec0cd8069193a06f400e82f71b1e003c1668a0d009a36e400c403f8a5602fc0c583c909fe079401f4089941a003c3dd85d90be2119408589e311ae25fc09d809f0ba6001c3f9849a80bb28341cd800e80a32834509800f00a2363c69e80811b72284c50883c7141a0eec6bc8b8b0ab22e8405f8c5f1826075400785d913c606d4091813105be002c4bf87c50d7e17c41b9846512da25a4694834d02ee0ce423b8631075205c405c85e7036e02342e28d970896327400e40519426057c007404181aa126a00eca0d1716304c0cc80bf174215640de801c807f0ff417f401d9a52148200cc3c71c120222007c019013a0dbc5078a110592006400780bf11ae10340684019803225bc46b897f12c5006650883c7017e0aac5c581b518be048c09c8c73182606b427783391a5234f4318803f141e01041bb8d7b02e2002c0cd81e11b1e0b040078019014209ac00e8e1d1b72327430f852108960cc42f381b70601010669480bf05562e2c0da8c5f024604e46398c13035a13bc19c8a0f003200fc64e861f03b6003c27f803b0142002c0cd81e11b720b3402082151c3a363c5088d3d078e14847048088808302fc00784ff141e07940fb803f003209ac508826d0082134c1684041868e0f2416382c904da073c26e82ff02b6104a00cc0bf05562e2c0da8c5f024604e46398c13035a13bc19c800b033634a40f08db9071e03ac0ed80411af6072c00c8a111a7a0f1c290820508960cc42f381b705e203943208c9d0c7d006605f8c5f18e62e2c60981ad09de0aac1c780eb1a5206d40918139067201046bd81cb03b6002c0cd81e11b720b345088d3d078e3274290863f040a112c320833101ca179c0db8019008901061bb80bf1a520aac5c581b518be048c09c8c73182606b42778339071e03ac0ed800b033607846dc82cd077601046c78c9d0c7e017404882070172179c0db80450b8a365c320829880971ef411d40419422006650782c9017e079401f8a0d0be2003c1e4897f013e1ef400c814304be16941ff400f9426093c509804b14220f1c6bc80bf05562e2c0da8c5f024604e4639810f09de0ce46948d3d0c6205c46c783bb0172002c0bb81e10502003c01f8c9d0c3e14842258d97061206dc02880411c3a0d82020c26b1422079428980ab0081014650689b907ba1d1c3a481d8801f284c0258a11078e35e405f82ab171606d462f8123027231cc08784ef067234a469e863102e2002c0bb81e1141a17ec45882cd174201442ac800f01d61484103844b1b1e0eec1e18d9701a60c24408880f036e1a6402281a9087a190464e863e8097284c025837680a32e2c50681050331012e5c581b5017e317c0918139001634a40bb8d7914260aac63982cd0776012c04581e1193a28441e38d3d0c6205c4170810f09de187c6c78050821f2e2c0d68105865a304a045cc9d0c5d019e62f8b8b141a15645d0813109de0aac64e861e809707946948a13007e207c4eb810504d62844164805907d2043c09084dd09a6149402582d1011610140aa87f7056225fc0c1851b141e00cc35a803b02b6019c0f841219af2284c1dd8d29020a363c50883c7171606d405f8c5f024604e400581771a7a11dc1d483e9007e09ac6dc82ab18e6235c4bf837b141e304c64e8013003a06b43178e1d09de18c430f81710a4202e422585e71b2e06dc2e28673048104165098a11078e35e405f82ab171606d462f8123027231cc5068559174204c427783391a7a18c40b883bb1b1e02e4005817703c20adc6dc85e7036e235c4bf837b182632740948271053e08046cb843d0b8a06cc17740519b7218c40b880b90bce06dc22a804584fa0bec0ba8e09063500fe022809d141a00fc0f387bd0b4d00fe05f897f008a285c0c18a0f18be31cc5c5820b09de0aac0da812302720ce469488d71a7a18c41bb8d7b04a228441e3800b0336078401f816f05ce123432387bd1b1e0b040858a0d0be236e44b4896d193a1e1430f825f0f261484132824d0896014405c8e090bce0c4417840c78c8e079406340d18c8e07941e485a5018f125412f83fe808b00fc1e480bf14220b240f288d7065a0b9c507848d0c8e16941ff825f0089027e2f887bd0f0901161f68222807f00fc1bb8a12807f25fc46b803f0926283a01fc045007e284c1dd8d79054225b446b83d71022203c34c897f141a22c4090881b0bf607940c5889f0a560e8c0688009193a0c640e9833d0d5e3824314837d017e28441e382ab171606d462f8123027231cc10584ef067234a469e86310016066c0f08c2506de304c12882a70c3e148422580d3032625fc0b782cd141a2e842ac87bd04e2069c3208593087e01ac10f830900f20c8c11680c7027d0116022803f1426235c1eb8811101e1a640028a0c808b00fc46b83d7113e0024150896d141a17ec13387bd029a028c0228e09017e317c6398b8b041613bc15581b5024604e419c8d29007e34f43188d79184a0dbc609825114260eec50883c705aa03ac290844b01a6002c0cd81e1054e064c50685fb0f7a028c2ac88d707ae227c1338ba100120a844b68811101e1a6445881211036079416685131b1e365c184822d035210f432083811872141c139810502b2))) (q (q (ReplayFast.packedGroup 6 0x20403c84ff068e0f2400582d303ca01bc5078257090a07dc0388075002a03fa03ec3e71422284c1a383c900160b4c03e82b5141901f65078485011205ca037c8c3141a0fac418810b11b2284c1a383c9057225bc15f80930c56266422480c5070e25dc272837506f20dfc14182a9069d011e023808f1425011e509808109fe0d1c1e4800b05a6022c508849d011a283c242807d082202440058a0f090a095c50687bb1422176446b8a131186083c10889590b5e0d0c1d08047047a0ccc39f814701fe096c081806f03b902461f380888117235c509808109fe0d1c1e48e1d00160b4c506825908362794288846114220244044808b141a1e7424a408b877e231c4bf80550d02022a048cc9d171606d403c8c5f02462e84506855902620b7c3178d7b18e613bc155861f1a7a09dc6c7813703fe28441e382f7058238241668c11037e18fc02083310326129c0488a0f141a1e7424a40919b72179c32180430a3a1904072408f801613fc1a3841b081e104413f8a10811b0eac506408b84ce0122044c079142613fc0f281f704ba002c12b8071061e005401e83fd060603fa040c00b141a16b42fd816280f328342f8830c80d7002c297840f082200d202ec00b141a17c402f847f118e099a02cca0d0f7a0eba01ac00b05960cfc1dc86270069015650685f108c501463de8a0d01c2163c29d80f703dd013e1a3827e809b09bc09a4045898a0f1c14e4043859e0c7c02140339c120b34019400f859e365c007817480870a340ba4041898a0f1c225403f918617cc25a403782ce285a019c51d059e0c7c19740238656077a010c3bb01a5007e50685f31186002c4aa84b4803b086c189401b9c3a19cc70482cd02f500560058a0f02fe05cc129834a80271acc0058a11059602ec1db400f851a171429383668017002c1648a108017002c0098a168017002c05f8015003a003c50685fb00aa006c507401d9426002c00780811419006e0f2802300360d0c1ff400b941a003c00583ab141e00542f880bf001e07941a18264802728342f88399001d002e0078a0d075635e450983bb1b1e02fc00e8c9d171606d462f8123182606b409b801300d20ea469e852b1512283c0c5800f0016284402c822507d20f1c6dc81e51a52007c507806b00f2057200fce1d0111004e00e80150016283c509800f044a28441f480130065007600a8a13022a25fc00787b90a3207d44f18a0d093e03c42ef400b9426005408a800f11ae28342f889e3017a002c4b7879d02fa06940fa80f101f616040d186670041002e0078015022a2844509801d0016283c0288e1d002a055c252800f0f7628342f8805d0a720ef42c981c5083e0c4a00eca0d118e0614363865a8017003c3dd8a13141a25fc28c80bd009a00545088ba1142634f46128191001e1eec4bf8519171606d405f8c5f024628342ac813105be002c01b827b0576066c0348115058a08946bc83c7059a304c077827705c2363c64e801c80270abc34483c502ca055c0f4818b0076052400f802303d60ed400983e1088e052c285841d085a10c40bc828b048a0bcc17483f6802b283400780150bf6235c1c1401984f608ba00ac015001e0eac50640158032010c50b8015141e00fc0c580e30a5628441f48041017e13fc00788d703ca19e41fe83c080830d1c1e48165052900fe50880190086285c00a80e3141e00fc1488040802b363c6bc8a1307762e2c0da80bf18be048c60981ad05be00645078043142e011464e862f026e01a41d48d3d14220fa41e38db9059a0794694863102e202e42f381b7009e2a2400a8e1d094e0bec7048334809f285c6dc804f1c3a025a019c00f11ae19e43fb8341088206bc0dc80f30d120d5401982ed05d6068200ac03b02ca00541d682a2809f0abc0b28160808b006450883e9001e235c4bf86b30f72086c0228a131422006400787b90a0625fc359821b141a02f41f489e311ae087c19481cf021a105c25d821309361fcc09d80fa808b19e402280e88083003c3dc850312fe1acc37e89e311ae28344ae843b016215842e9804f0fe60102044c0bf18be2e2c60981ad036a048c16f862f059a18c40b880b90bce06dc25382fb02ea0a3418a8e090c8501163fb810d0585010e007839b1419006600c8a0d0be2003c3dd879d0f0900760da8c5f024604c416f862f1b72011405b84c4803300745088a0f001e176400c8e1d017e28340218a11001e17644f180191c3a235c50687bb0be2042c05e84650112231c0c2816d079e09d432d866b09761fc43f9892706b2084c07d80b112ca0b8c4b6856307ca0252044ca110112006470e84a50546043402e4089941a003c05e85f10f76278c00c8e1d11ae25fc051813b09f6164c046821f0652073c08684bb082e022c24d404394261eec2f88089094a0244463818506be19bc021808f0259024600c8e1d142602fc151808f89fe07940fb404584ee02e42f381b70896365c2e2804480bb283400787bb0bb217c4232810b13c6235c05184bb09361fdc3f883130202164c1af84a909da17b443083e500ba0702046c00f12fe04ec50680bd0be21eec46383cf0cb61734045c7f305b101763ba811c80330064506800f0f761e742f88784809b1eec4f188d7029e13ec0fa858f01e206ea010c1a5049609840b48841108a023a00eca17001e176450687bb0be2) (ReplayFast.packedGroup 6 0x21c23540118016017c509806b009a01e446c89d7141a00d41e58065091e009435a860f05d20e141068109098e0a5a001c00f000a0464506812b0026284c1a3800f000a0464506812b00f2002c203848500aa000c46c897f03ca275c50882d3079202842d285c707fe033c12f8633061e0e943a4823f002204bc3f9836301d9004e1ae8698801f001446c800d141a07944eb80a50866284400582d30092003c242801300ba284c40f89b903ea16fc23583fb05261fa4012869901ae01ac344862708f5004e03c818b00161214086897f02320b4c011805906d20f241a380a10442171c2d28255019e03fc187831704620bfc00b828f032e00b4027400f941a0ad45074005801a004c00287b90a0500160068005068e004c03c8a11001e28342038027020e002c03286b511ae25fc314893b002a25fc5098a0d0bf60d74458812b01f616ec05a812501661e8c0d840159b72284c28b83bb1af232745c581b518be048c10582df0c5e04dc0348d8f075234f46128e1d059a31cc15584ef0c3e09dc05c85e7036e129c7048643008614742e28d970082044c13c401391ae0034219897f000a0d1c509835106aa284400783e900160b4c64e8a0d0026235c2198347142607d44bf835500162834458802303ca020c18584bb00920d6c55b85bb0c522794357843703a6098c08182f4802700544f186790d6602b43dc85950fee01ec0f2821b01ba054410e801308d2116c23880250b5a0f841768145028208e402d40159b7201e446b8433068e284c0fa897f077635e45c581b518be048c10582df0c5e04dc0348d8f07520d4c1a88355142234f470e800b05a60b345068c7305560794277861f04ee02e42f381b7094e005431f818900d6009c1e58065004a1ad4149846b06b60b741e8851e802b36e450983bb1af234f470e82cd0082365c06485c50086382428e400580f2235c0068433003e284c1dd8d79141a284400582d30be2003c1f48c9d171606d462f8123041604dc0348d3d1c3a0b3415581e51c12007446b8433142628341ae8015005604ac2e98004802b235c219897f14262834507840712de008c0248ab9002900766dc8689076a151c06780cd1b1e0c3c1d481ab0622129c0178079059a38741dd8c9d171606d462f812305be18bc09b806907520c44253897f11ae34f41e3800b141a0a4c0128d290c6205c405c85e70c86010c28e85c51b2e112c290861f09de31cc33c86b30f721fdc00e402f86ca00bc3dc81fc805f382403c83bb171606d462f812304160b7c3178a11078e0b3463984ef0c3e09dc05c85e70c86010c28e85c51b2e112c69485208057284c40d8a0d1162008c02480310105008e509881b141a22c405380a900f5007e508800b05a6003c1e484ff0b8e033c066830f0835003e64e800d141a01542f887bd0066007c1a383551426003c02a88d7086607d44bf87bd141a17c446182371162178c3578386803f003450881e5005e007c01b802a801f01e41668e1d171606d462f812304160b7c3178a0d0ab22e846128191027a34f41a38d7904ee04dc0348a1307760b846c780b91b72179c0db84a71422002c1aa83c705a60aac00781f307220c1c69485210896365c0648e090045003e5c581b500f2317c091820b05be18bc5068559174230940c8813d04ee02e42f388d712fe284470e82cd01d231cc16a8e090c7e190c020800e806f284c3de8a0d0be20154508800b05a602a4133828901ae219c43482868057284c08588d7086625fc50685f100aa12ec08080490c5227944e686af09b600ac2ee896d00a2075a00fc05511ae10cc50981f512fe28342f88059003e00fc25d80db03a500be46b8433141a17c402a82b3005e01640244033941a1ef42f88a0f0f3a1e12018c9e509b500be159805d0091009e00586270cfd0036006800b05a6284403683e9074e092408d8587141e103c208803b03da0f8407c81f9031e026c0f580f2802b098425d824309b5003602383bb1c3a327403c82cd171606d462f8123141a2e842ac8131026e0b7c317800d023e057c3a3874918e6076450880671b720f1c1d381ff141e304c0e681991c1209e40fd8d3d098a01141038311094e19041158027001601e408f8a110492135c2678461074e095c507815f03ce0b4c1e481f70b4a0052013c0211af2179c21f86430b8a147418f8e37050a05d407e81b31b1e10f2006c07911ae32745c581b518be048c5068559174204c416f862f026e011c1dd8e1d059a002c5088d3d00d212741d382490236283c60981cd03323824114802f068e0bd46bc8d8f00ae09dc1d480b9001a064c039839d004e129c2f387f70c86010c28e85c51b2e010433c8278805f002c5088a0d00620b4c2f8849d0f7600ca00ac0ff05ca00bc00a403393c6235c506897f0bde08ec1e68534806332745c581b500f2317c0918a0d0ab22e8409882df0c5e34f40238a11074e304c0cc822905ee382450781cd026e01a470e82cd04f213140228207006235e402080210326129c6bc8e0907763874320843f0612190c01981a91b1e10f2018c07903ca002c50883a7141e062c12484610236127450685f105a60f2427f8259006e0acc288803100f20e9c50785a5018d00c60b18209038e068401e85e90062085c10c81c30b26012a023ca13068e0f2400582d3142201f40238a111426)) (q (ReplayFast.packedGroup 5 0xad450780030046284c1e48a11090a1ef42f8801700f200140008061068a169c00681e7000e1e1412f83690b4a004413280390c7604341ad81270042007c061858f055a13b402a861d001225540c040018002080a011c00106ed006e000801a80430004099401f8002089a006c001001900260008008800f000400340058002001200bc0170015007650685f100020c9200cc07918be00640008a0d01be31ca00cc39509dd005e1658a10802b000c6dc40139af6363c140401180f20882007c07918be2e2c0da8122801b014c50b40098aaa285a003c749142d001646c8a168003002c2978000800701e450882d3000614bc1d983970746285c1bb81870b52284c0f3819506b607dc110825f0929000e03c8a1105a6000450b837705ae20c4509819507920d6c0fb822104be1252000c00b0002000c1a883531422078c50782b51419000e0018119001600041698a11092e02bc509800700c2001402a83e9001228340958012801300d434482db054a0ba418e40058016000c002800105a602bc201811903ca14a41ad8a13103e001c0308a11092e235c004811f0e921d1c0ec8a0c801300241f480350d120b6c15282e90639002650685dd1426284400582d301ae1ef41c5828902a61fa4080895501cd001e50682b5141d0016000800b14220672001c00b0002100c001800706aa0d441a980051422078c50983bb00f2002c6c78d79171606d462f8123193a082c09b82df0c5e283c1ec8c25182205ac00c81ff075228343ce819f12de101c508849712fe0b4c46b82cd093238240e48261116234a46dc81cb062202e42f383490012278c35987b90b2a03d41e686fc801334a47048b8b02d60eec03c8d8f059a317c13c829f1b2e171419d8043060a06cc320843c800f002c00084030a26052a002c00b033a2842001c00b0002100c03f400180160b4c506800d142200144eb811912fe003c02a84070006017c0358a13103e26e4000835106a6009c1e58065004a1ad414984ad0a3611ac3f9886110f61a6400480070afa162c33b81a28003002c006800f00aa000c02f8d79171606d403c8c5f02463274105813705be18bc00282ab141a045c63984ef0c3e07fc50983bb1a52072c1708a11080e36e40c583e90a2e309470e82d3059a1a241da8547078a0334000879d182605ac13c829f1c12008418885e7094e190c320843f0b8a147418f8e37050a05d407e81b31b1e10f2000c3b500aa1a24005805f1426047c3a487471372207c506840700d604640f289d711b20294219811712fe1e1406080630f621efc04c801100021a642be858b01b2100426f80850d0a255408881b10052) (ReplayFast.packedGroup 2 0x141a1ef400081e70b4d0006000800b141a0ad45078023142601e462f800f0642007409c801905560ce40cd8c9d0c3e07fc6bd8d3d04ee004c50883c7002a1ef42f8878504be34a41b482650a42032c2258e0906620c442f3801b00ee1712000c00b141a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a0008050000800840080000000000000100840200004a0000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a0008050000800840080000000000000100840200004a0000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a0008050000800840080000000000000100840200004a0000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 55, 58, 77, 86, 91, 100, 159, 170, 175, 187, 204, 206, 215, 229, 231, 235, 250] 0x40008a0008050000800840080000000000000100840200004a0000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j9.mp hpred)

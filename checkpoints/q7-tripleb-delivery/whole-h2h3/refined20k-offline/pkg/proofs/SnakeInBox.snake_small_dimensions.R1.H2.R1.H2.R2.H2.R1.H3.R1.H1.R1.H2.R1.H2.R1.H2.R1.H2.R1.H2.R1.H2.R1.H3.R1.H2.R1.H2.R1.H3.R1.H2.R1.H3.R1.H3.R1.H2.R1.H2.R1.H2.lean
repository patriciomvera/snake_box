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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21f4214442f915e22ac511442d87a20edc215c35106a60a1a214c8810535109e1688286884b1abc479869088471c1c55687008843046c08e8296883f1fac49f890a883b207441082888837284c428825110a910661a48345050d0dae04480ee869f0b4c1b5434d869e0d34143441786420c9c14b44159d5a3af2187c30f19d5104e1878ce8881b0c3c67343ff861e33921fec30f19c50aee15d8c0287f70aec60043f985762ffa1fbc2bb17f90fbe15d8bfa857f0afc5fa43ed857e2fca1f2c2bf17e10f7e15f8bee87b30afc5f642c185822f5a1d8c2c117a90ebe1608bd2874f0b045e8439d85822f3a1cdc00b178d0e5618f8b7087230c7c5b7438f863e2db21c6c31f16d50e260b28b4e85e70bcc59f438785e62cf2186c30d16610cbe1868b2e85872c8419782c316250e061978b0e855728241554295940a0a52051ca0901450dae1e483b686cb1aa438243598cee19e4511435799fe1fdc680430f99be000467042f181120202177c8f511ee0a22174ca0f0dca2a6437140998b8a026450942c197960aa45e642bf97d22fac35a42bd97b2296c5ed42bb97ee0ac45fc4167976e2ed452a8b8c81fb03f45d0400b80162ec45d082bb00160bb418f8bb102ce2d845b88b8300160c7c0b28bb102ce2ecc5cc8b9b171a2dfc5b7835716bd0aee5ba8a5316ed059e5d08b5714922d62005c35902ce0c7c5b982ed16ca0c3c5aa82f3168a0afc15e82c105d20bbc15d800b1d763ae456a400b80162b8a15dc2bb15e10bbe1778afa85d30ba458442c185822c6215ec2bd16510afe1788b3682cf0c7c176816505e60c345c38b8916ee2dc45b08b6316b22d4459f8b3106ca0b0c15f8b1116262c34580816715fd0d96590864916390d6618f82ed02ca2e745cf8b8d06662e0c5b88b6306af2d3c5a38a4316910cce5c68b75149e2dda197c32f15fa0a7457f432f857e2c0218fcb67055a2da2176c165061e2d4a0b2c31f065e0bb416182bf16462c9458e8b1116262c34580816515fd0cbe1868b32863f0bcc5a0430f861e0c341788b34861f0bcc5a1430d9656000c59642f396720a8459d42f1857a0bb459342bd85820af458b42c185d20b0458342e985de0ba457c42ef85de0bc475c8eb715a50bc60058ae085df0aec57742ed857a0b0c58a42bd85820af458242c185d20b0457b42e985d20bb475b8eb515a10bb60058ade85d30aec57642c3857a0afc58142bd85820af457a42c185820b0c75a8eb3159d0b0e0058adc85830aec57542bf857a2bcc15f82c11d623abc56542c180162b6215fc2bb15cd0af615e82bf1d663ac456642bf80162b6a15ecae905772824572400b940a2b5a004c009152e002a15cc009152a002a15bc0091526002a15ac0091522002a159c0091516002a003c00914ea002a002c0051466001a158c0051462001a156c005145e001a001c005145a001a000c0011456000a154c0011452000a150c001144e000a14ec001144a000a14dca0b140e287a14bca09140a2872144ca071416286a143ca0514122862142c00b14060022141c00b14020022140c00b13fe002213ec00b13fa002213dc9f3001509e64f8800a84ef27bc0054275931e002a139c98b001509c64c4800a84d7261c005426591a6002a12fc8cf00150956405800684a7201c0034251900a001a126c801000d09263fe800684871f7c00142418fba000a11fc7db000508ee3ea800a844f1f44005421d8f9e002a10bc7cd0015081e364800684071b1c00341ff8d8a001a0fdc6c1000d07e635f800683ef1af400341f58d76001a0f9c68f000507ae3458002838317a400341bf8bce001a0dec5e5000d06ee2f18006836b178400341b38bbe001a0d6c5dd000d06962d88002833716bc00141978b5a000a0c5c5a5000d06262d1800682ef167c00341758b3a001a0b9c59b000d05c62cc800682df165c003416d8b2a001a0b5c577000505a62ba800282cf15cc00141658ae2000a0b1c0070ade00120abc0070ada00120a7c0070ad600120a6c0070ad2001209fc0070ace001209ec0070aca001209dc0030ac6000209cc0030ac2000209bc0030abe000209ac0030aba000208cc0030ab2000208bc0090aae002a089c0090aaa002a088c0090aa6002a087c0090a96002a086c5450011042e2a08008821314fc00441058a7a0022080c53b001103ee29a800881d7148400440e9896e0022073c4b50011034e1fe800881a30fe400440cd87ee002205dc2c3000902e615f8004816f0af400240b585760012059c2b9000902c615a8004815f0ac400240ad850e0002055c285000102a61408000814b09f4004409b84f6002204bc173000902160b7800480ff05b4002407d82d2001203dc167000901e60b2800480ef04f4000407582760002038c139000101be05d800480db02e4002406b816e0012034c0b50009019e059800480cb02c40024063815e0012030c0ad0009017e055800480bb02a4002405b80fe0002024c071000900ce0378004806301b4002402f80d60012016c067000900ae031800480530184002402780be0012012c02b0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x16e42db456f8e1615ba040c2a1010e02022b8c7bd0b31155e507870f0ae1028615080bf014202022a9c2330292154c2a84547855212da13dc2a104f514d62ab8a1689e3055429a4009801227e2212c2a90849126e1548424886f10dc50b41a3893600241f3852d0a8d068650781a114b2068a276ca1709e22a2427640bd855a02f2309c4f1142d13a62748a1689e713cc50b4611800e1f5a307c6e7141d0dce1b98a128c1b00043f1460b856a264215bc2b713d514e6002880c85730ae429c460990ae284a300c8531425028e2ed80a28517000414545fd90aa284a200c2a902810dc61b88a1286eb0dd4509437786ee284a1bdc37b14250ace159840086f30de450945f985621b2a2fac2a1010117b614e8034858b00141624179856205e20d3c1a7141d17ae0d08a0e80e7000c039419d833a283a2f4c2a90d2109fe003827e862b0c5450845e78dc6283a2f2c6e5141d178e36f8a0e8bc30ae44fa431d863a2842189c3131421177e4d68a168bbb00244fc45cd934a285a2e5c9af142d171e4d58a168b63269c50b44eb89d6285a1d7c2a10b6d0c360048546818b0ebc0628bbf17822edc5da816702462e845d28b91061a0e3e5ba80cb16ed03161c78ba10b8e16c4062830d17262de41c685730aea0e1c197859707022c2c51b8b0c8b8f0e3c5d085b1171a2e4418680c596ea03145bb45c59b46143c6d2419f833e283a2e1c2db05c60a1a2b5ca1713b21d0c2b545c1986e1c4c61c43658e160d922dfc42303ee1c3c14d45b580660a5a2cbc597163d0e3e1c78ba88af315e474045b38af239fa2d8c38f175515d62ba8b4a8ae715cc5ad45af92ee258a024c04300920bea2d6c2c9142116ae72d89811cb916a66a883291aa5022e15083490115169e643876f191116966d188831b49168e17c80b305f5168620c83cd0779167e66287c31985167664a8c97190e322463d8a7318e50ed61da8a4d077d166e3de87808b33181c3c0449f893e28422bdc301146a0bf2027ca1105920fa4027449590fe21ec5114435903e208c1f5c435142d0f0e118822c87370f0c1f183be872312740bf847a87130fa41f583378bb21962199c495142d0c7e35986fc8633052c28d42ed941e052c12d819e85830e144418a12857f164c15ec31914210aee14e857a8297052c3508a0e82cb20a4412828881fb354419b8d5280170af42cc82bb057e0bcc5f382c107220e24005816505da0c7c5e38bb517922dd419980fd16ea2ed45a380d481fb2d3c5b180fd16ee2edc31e8b5881fb2dc45af8b6f170a2e6407e8bac87130e245bf839b02ce2e521c8c39b02ce0e445cc8baf00162f222cccc05181d0af66118c210b32304415e8c128b330bcc5f183ed07f60ec66028c0c85e70ec42cc838f175e0bcc1c88b9a8b332f141c78ba917422f0c5db8a5717690e3e1798b97172a0ccc186c2c316f50bce161838917010b0e1c785990b360bcc18685970585166e2ba8b4c8b3315cc5ae4597963a164c58d459599a2001c669458b9a1a001468745879422346c1708d1c8b0737744638dde8afb15f472889751ca515f65078e51091a394a2bcce7d0a0239ea2bbce9d05723a7a1cacea500123a9a1c8c389170a0e542b982ed16c10e261c885770aea0e222bbc57316bd15d65a38095169115ce5ab85db16b1022e04580808ae31614373456f8d521c0a112c6b50bb61d8c1124343921a2adc48741f78dfa07dc380433d86860cf414b456d82b214d22b5ca17134a2af44d6456980de01a410644ef89de285a2b3c6070acb1ef432c404f9422105c14b804f0899158e50b89d711d226922b0c8e111c60a222afc6e1141d14064de8501142d157632e853d0ab719a414d455983c2078c1434557937223644d7455588fa12045104553948a08422a8c2330292084a2a7c0f301f21e742a6c045141d152e2108297008203e22a4c503046e083a13dc1e30101097e11981e1028a084a113c25f044e09ec51145458822103c14345439422231c18e4541937214da29fca1310aa2adc42b453d8cba06cc32c453b882e0bea29bc851142512be43c84af10dd14d6119822c8a630894115807d0a5308d414b4521812603ba28fce31128638ca28ec71b1445146e1068a3f0421113e41f844e8a171e7428545198e0a2a6c381450f9116221c14d450b8be21ef43c245098d3a244a283c4651349136e47688eb05110c5e18b8a1089ab30f462944d3990e08e464444c993ae20dc25fc7f3097b21e454f88728977216450944b9832e07ac14444b78d2e1a420dec1ad037a197a25ace65056a399a259c697051112be0dd8454895b230c21e44a79aea362a251cdeb056637b2250ce87094111b62368e90894311b47474499927a24ec511449589e629b427444938cbe2a6c33044918d3a0a6a23fca11093a0c6223ac4ff03ca13ba239c7370d2111c627f84ee88db3a2c15b8e8c88d71d243a3828888cb20e423244698f3a1ef42f8878488cb20dc14442ab85561fda22ec1c10535115e36f8a0e88ab095414d44518f7a1e12227c83d05111136508831b14f20c5a18dc31b1421112e3a18a16889313b450b42c7859a0b1c143442785ae109a223c86f049a21d2222c155045d110e15486950d2111063f9886e887b21dc55c8874887723c447982888873275c50b4437880610d628984e8886722f44608a228853)) (q (ReplayFast.packedGroup 6 0x1ca661b8729187100b6079802d01dd073661b81cd18711dc621484bd087a1fc42e7829a8edf1aa449a82070e091db644085cf10e91d967088e248eaf0c7c35987568ec7317c633476182560a5a3afc49510f11d7604f80bc8eb730dc38c8c38837721e40dd886e8eb31acc4bf831f0eaf05c43824755976e2ed43a9c129025e0a5a3a8cd9b1b61020e04185f48e9f33b41498cee8e97015c35d42a7854e0a2a39ec3cd076d05de2f181770bc91cd64bf831e8e5f38a471d472d87d20ed2393c2c1052d1c9634d863b08da190c1d884a107f51c8e3b6829a8e3f0eec54083b68e3b319c63d445d8bb221d4223845d0cbd07fe48481ff12211c6e3318a9f0cb91c4627f84ea8e1b17541d747038b1a1c04379c1890cb91bc6507800303ba1cb2376c7950f151bae06380c9050d0a4e3f6829314251ba6242804505f11b9e1148a5d045504ce15d8288826304cc0988a208dcb26e450b850103ca13ba371c181050d1b86511849912e2243236bc6db0dae0d0a36fc0390a411b763e185db0cb11b560a3815d82ba100235cc0c70d7106fe0a3817b080106d60da81bf0cbd094e487825312111b3e46d88dd05111b2e14385590281172649f8941053516662e485988d9326ec2d846c7941e072402181a08d8b13fc28085b08d8725bc4b3464b85a60324325452184b61482360c26704da288235fc7b30f221e1235ec28f05151aee01c80c902fa17b223aca1709fe07b427741f188ea285a0f7c1f103de0a1a35cc25b010e03ba35bc15b08011aae2058409050d1a960ce8a63033d1a8e0e281c9052d09ee043827a8d43283c12d8147033d193e50b89b911be16c2325c03b030e17b231ec5ff075d0b9617282e7050d18e647288e7051118de4598485008a0bea31ac08f01e518ce7068e26881b37fc6e9840c8c6336a46de462d9afe3662313cd7f1b2518966ab8d6c86af0d5c6a046219a5a35022cacd2d1a8d161e2ca85868c3f323465045b78b6e31da30ecc6318ed186e6318c7c8afb15f4629439d873a30ba2cfcc17185d162e1ce8c288b07305c61443fd8b060ff431c8e008b07160c70743fd87fa103431b8dd487fb0f9431a8dbe87cb0e343198daa871b0e343188d94871b0e343168d80871b0e343138d6e871b0e342cf8d58871b0d5c2c58d4286af0d5c1c683e507fa33d21abc3571a5d0e3630d838d0c4a32e230dc61b0c42328a30dc6170c3e323a30bc5b70c3a31e22dbc5b70c3631922dbc57d0c2e31522bec3ef0b6e30fa1f7c39d07de30aa178c2a100260d34178439d87b20e7460c4035801e003414e8055058e00d21f8c8c707e115de3de86030f0111ce46e82a90d5e1a6423944b78552239c3a384b68a671f2c39743f593da1eb21f9c3f507e5029e1fa80a6855f14cc15742c38586193a1c0c2c3174a0e042be8bbc87b30b0c1ec8577174d15e631e8578896b12d4325469b8c7a192a34ace2f1c811a4e7178e3e8d2338b471f468f9c0e386a346ce071c311a2e6e485728d1336846db46879b3e36da342cda11b691a0e6cf8db48d0335d46c6467f9a9a358a33ecd4f1ac519e66a78d648cdb0ffc69c430f995a0c3a335ccaf061d19a66428c988caf320c64c4655990a326a329cc5b18dd002e0058c4a8ca3002c624464f974a0f62161c64f05862df2327cb7917250e5674a839487f73a4c1ca43ed9d2a3a621d8ce931d3103160628c32870f0314618400b818a002c61a42f3870e306a062c64f07620fec1f680c505e62f92327c387183d19361c38c1c872b3a5c1ca446d9d1211b22bcce790af1192e73b85788b6739d42d946439ce616ca25ace4f096918f672684b48b2f392c2cb463b9c92165a2bace450ae9160e31c8dfc8ae7376c2b944139bb2104a251cdd70946160c6f244a3894637ca31cc6370c7237442c18de08c73128c6f746379b7618d66d386339b2218c66be862d9ad6189e6aa859f9a7e162e1ab8d2a87ff33f41ff43f999f60fe21fbccf707ed161e67983e486af0ff42c3858b19e20d5c681458b8b1634422c3c5871a3d0c3e660830e87bf32fc1ef43a799760e9a2caccb707190ff631283fd0b2a32d42cf8cc68b2b165466a4625993e1886645861f98ea1876630861b98a2185e61d85b7984e0fbe1ce8c1487b32eec1c0439d8afa16dc1f783d917ba2ee41ce45b7980a301a2becba30aef2de45c7432f961a0cba20acb0b065d0e5620a83950aee3a8a1cac3951d55105620a857d0aee3a822bec3951d5112d625a8e630afa396225ac4b51cd9165e2cb8e610afa395a2cbc4b51cd515d62ba8e5f0afa39522bac4b51cd115ce2b985831bd115ce2518df68827104c2c18de68827128c6fa440d881a160c6f1440d894637c21ffc3ff081a0d5c685440d8b1634621ffc5871a4d0fe61fc83ff06ae34221ffc58b1a2d0fe62c38d2487ef0fdc1fc83571a0d0fe62c58d1487ef161c69143e587ca0fdc1ab8d0487ef162c68943e58b0e3482187c30f07ca167c66743e58b2a33721efc41307be167c66643df8b2a336a1d3c40d074e167c66543a78b2a33621c6c3ff071a167c664438d8b2a335a1c3c38707f203145f083e4870f3014605438187020fdc1ef83a717bd0e066028c08865f0e342b98575070e0cbc1c08596831f373c1e98dcc812f063c0c880970a75147643f887b0a3a10a20a0c2a9030a056c0a045998542) (q (ReplayFast.packedGroup 6 0x2786214829b0fe221e22c8c591062527763ed85c893b30a4c18049d3879e28824e8c3c9077d273e3e2831e8fdb26e42e487f911261a743f649cd9c6e165a4e4c211148a084a1bdca1306f229141bd49c592fe259a4dfc7bb0f0119a64b7895e8cab19a432a8c87191231fc5398c728fcb14044dc88e08d1f17fc30182ee871f2e841c781668d1b15543f2418f831e1a3a2b9c5730d1d0fde2b9868c874f0e9c1fb4387870e3112413c0c5188d1a3e413868e8947209c70b43ff894636a46e143f987f21d3c1ff8d3a937b0fe469b482987f234d2251c4a31051104e6e384129263204448047a9827224c2004c9830011161609f85848dab03043d445bd8e7216f431e440582f61b52178c00d05e10b6e16d84048afb014c2be415d880e057214ac2930529167e326859e935b204440782889357275c2e549a982d20a224d3c28b050d269650b854509d5101620282a49337371420949919042175421e498f89160ae24c6c81f142d1a6634c85e8931723a450b45ef8b1e17ba498c135103a1fcc49849898fe21d6414d498787d20f024c0c18f0d1925d63dc881112a915f6060817d0f4d0e2e1f7857d09aa0734612406187161694509405d80ba018410749719b5a256e4148dc1094525564a68780929f008400c8529013e1b9a4a3c9471c6501a6034806f041d0196032806b041d0e06387838080ab015418d494d8e821cfc14447f5840e0a6a3aec021003e0064294875c8717368c1c58da48f97008400f87548d2b38247088e2b0d2a1a6c23687cb0942190c3fa863a9293270c2f049458f0a2acc3c149318ac21fa430646318c621032497c7b90f11248e45888a892431e045528788920725fc4768962920325fc4ae48ff8d3e25bc48442e185c2284247ec0b9052d23ee1058067042123e663d8c908f6b2e343da40098f9200223aec4210eb914a6119852891ef011412d80ec89eb0d1c27f84f48dbf0f3406486de91eb1a7448446a78e161a9c38248e392f2260c24a48e1942e144c0f284ec91ab20bc419828891a7275c29a48d1851e0c0a467c14703512336131845085fb0bf453b82fa805f00bc01980ec817f02fc06082868093168c0248296919736c471d8dc51c52104c464c8271c2923065078181112122f653b837682bb06140ae48bb8296241a45cc74313b626c245bc73b10ed22ce49b8aad1261224e4dc88d9111922465078485033d223e39d89bf136122364858aa91221222e3a189d91361067e022819e8a770b2c29d4877828a08cc28d486d80821f72435c7c304fd21a63f9860c90cf08b4523822890c3051c12d820a90b7215414b48599022203c235485784c6082a42ac34107ba010417d4853808e115a3d0c7a10f3a03b402048518fe221ca427c8d913ae26c21a7c52f069d2116022848905f121061e6834b0e3d0776077806501e1076661b8c3903b2077414b455b8cce156a03fc19f00fe17aa042c20b010a083a41fc2910601048608f81211441054e0a28153080120f6507869f12de178a23aca17107a104423a8544907b285c27f861309e607a41a64475869a11d23dac16707b21ed45d0482d88321cf2415c7c30f7208b23e6c2f714fe0bfa3cdc4ff06e5114630384508e4b284c3cd86008d1717ec3c145ab8b561c922bcc5ab0af1063e0c7868a881b1f340c7840c8aeb16ac2ba43fd882a1f340c7832f0e9e0ff471344a3831e128a326c4150c99161e3a7858687ef1d3c1fb43f98e9e0fe2336c74f0cd90e1e20a838685e71054179439d865e10541ce40c5882a03121abc32f082a1d3c1ab45b7882a0cbc2db4617882a0cbc30b438d865e1d3c20a838c8b170cbc20a858a8afb1054197857c87df105419783ee87b3105419783d882cf105419781668ca7002c329469b8b561a6a25ac5ab0969165e2d585968c7716ac31d468f8f9a1a3a346c7cd0d19104e0c784128ae7063c6e5857290531f3470148278f9a38120afc15f080120962bb87bd051217fc3c0480d82c208b22f7c5ef0575202e2698c94900f25a44b68a228b0b05342c6855c8aaf283c2ab85850e1e201a404c0b5052d183e507860f100f2aa42af480587a200ec0774803864e010417f4801859e0b5414345d18ba221ca3ffcbb70cde2ed23fec14b0d3e084a3fdc127024a15523fcc8d90b92243a3f7c29b0fde12ba328c6390ca20a220d9c881036621d23face3b0a3d1fb63f5829a8f6f38c43db8e328fcf0cbc20a83ef0b8213523f2c7e105f51f8e12d80ee8fc30c8c1928a2086df105c151831c81331fb41b780990a6d1f7e04980950a6d1f760788a3f01e91f6e2c4857f05751f66046823504251f5e02283dd0a411f563c287890c0611aa3e9ca110b52357a3e8c5a91ab51f1e236864309421f2a328c9b90fd22422005c4150ca21f4461287cf0f8e002a3e8c38700151f3e0e68c108f9b37e44778dfa882b2f640a58bda865f0cbc02384148f973a6c1ca47c785e603123dfc49708f501362e08c12806f013401b85ec8f6f253c4a6829a8c0b18142c782ba8f6b2edc0918bb48f5b0f341e047a980aa1e9e01c85ec8f4b197c0b786588f372a7425d404b806e012c2f642a5854a0a2a3c6c03d0bd919c6339867114451e2e38586a70e0d1de64eb87708eef144c27a4083813a020a1c0c70b05350b0e2ec886e82cf0b0c0b383808eeb356c3b9cd311a89) (ReplayFast.packedGroup 6 0x2bee2c184d495f307a40f68286861f31a418742c586420b1257bc743124116ae6af868314de26046c386911b3616aa57ac20d14b2083a2d9c4d518d10f161e28a388aeb135430e456b8ad6285a250c5750b661282579cd331a892bc6559822895df256c6988dad1a8a365c576cd5b15d72b3c6c147d18fa22b3a465c48b144116ae46585aa95d3365c4b843a7994a0e9a573c297082e0b12572c4d518d231ea571c48d12c52b8612e8a4295bf175c5674a39860228e417f488f8bb6124a397c69111921cbc2d5488b9c62250c719470b8e161a742f346998d621a622dec8d70b791d8613f8625824a1d822f6c5cf087900d601d80348b7b26e444544b1807617b21f0c26107c2290a255ca0306ad0fce14483f18baa16f21abc7bd0b362abc3c2410d86ae16a431240e991d2275c44740cd821a03a418480cd09560fc41f984b095bb143427c861295b71884312498993c626244f44ad9827a10a42e784ac95af0f4417c49138fd6244a221c6af08851d1634b89ac8bd31d1435685e895ab283c4b789ee95a7231c46183b48b7f0d9414d858d0b7d2b463e1822c95471fc425e45d1910217422ddc7410b752a8646b86c28eeb1a0c4c0404d984a01322ebcd3d142234a42d487748b77175c2dd404d8b16013254cc1970511054646481508adb165c2b64a6b8d6a052c2004707903e1c1a026c4d5009a0e2a3e8cd3d142234cc6a287d0939b23142ee4827846208ba3a7cd97133636b4464895b02a338a47088e3b1c4a27342b6414382a2050a390c7eb15011c6638c87210535057e0a3815e8b0b156c2c2858d0e232a7c3314701828e1002321c16f03121c0220aca17068e1c42206c5d913c621c21f2c64309410e2e54c8a6b07150cbe5508a6b1532209c206874f065e10541f28dbc861f2a84551830e8d2b2a8c34a47e7953229ac3f345ab954616aa1fecaa1153229ac41383fc8c4b2a84312468195421a02253caa1094d0e76535839c86af29ac54c83568b6f29ac54c85b68c2f29ac54c8616871b2a8454c8a6b104e0e322c5ca6b0b150fbe53583ee82cf29ac0b344d595321352329ca990ca5002e54c800b18b631c2236caa308d9128655184a0959f2a846b84acd95323162565ca9918ad29be5508d728f8f072c13f44f3942e13cc53784ea8e471aa44a089328dd31dac3914053807a014a36ec3d10dd115b655184b50f8d05660ac82330ada1b741144ac18e721bb255ec58d0e4213ea55cc96f12bd067e246896f033e283a55ac9b90126284a559c6b50df92aa62c986fc8ad723a42b54aa5891a257a53dca7b05ed23f6036803311f9050e0a1840095473a0c4f28e849543359c5508d67104635a2550ca13069635a254ecc810b3917f6509881b116217f254ccc4d03ce313a405cc7318fe202a54bc3d114d92a563de87d49527010c19382fc9523010c29d4a8b9146226425d4a87919238a2542c42f09752a0649f89108dc7060c3714a798aa629e253fc61f0b0d29f6313863094f314a414b8091042529de49f888c94eb317c2698c6711f129ce12d87d891670ef454283ba84ab1fc44598255097929c61f480c3077129b61f480c30779298e2fd8a628f6b0a2446a860c87b329ac1ec87b494d72dd40658b7694d320a46a447ff8fe222cc0ab814d0b911ce639b87390511091e20b82470fc10f663ff83d894c71e743c24865812a024c30048638852218c43287a4926724cc55c893494c3052c4844a5f830a061c2154a5d8306060421549f98d3a0d0a4e9ca17080623821e2c3c513a50cf66a8833d1aa50f7e1d38c9119490e9e41383a6861f209c32a8c81061e32543368ca90cfe0f7c25388290d0635244c08d5f0d2235cc4fc85aa8b0f209c2c34a5b904e0f7a335c8270cd5295e413830e86af209c1ab4a558a02172a27dc7bd0e01033e1ee8a1280a7033c02985ec887f13dc27d81ca82c3058421f4a539a961f4a528ca17106217323b1cc950b3a169c3b14a4f8a0226ec1054a4b8d521c543824a49890e0d0a425c84b15822902523cc370e5630e2522c4d319211fd60bb87f50bc9290e27e82b8909721344258906948321344258908947f1f1435987668e0f26e4427449f8e0e1c142c9849f062528ee3c8879f144528de5178318946b023407c4a098e8628223aec08d0eb9273e2c789ce946717243f8893688ff284420b847e94631ad44334a2f846e08c45104a2d802e00442154a2b846605644334a298d6217a2070c0e101be0bfa513c97f08b6258a246c48d12de283a413ccb304c632c2062c827018a289461640c5818a3112512cc37187229a46124a1f8a5e1cf61a3873c943b241c56089088ceb14044dc8376880f19d433d829a82bf0784203815e9437024c12d8a19841628565358208805700ac01381a6941b237c3624a0b8bb21e921e3c3c107aa0f1c5104a098f721e021b5c2870dd60daa41eca0f0f2a20f2503ca17069a1c42502c1830da9280e2ff860305112806508805907d20c4a0e5c1cb038e28824ffc8df08d626c22ddc5bb075d21c64378abb10e127f614b8529012227ee032806900ba02f24fccd871c76366c7148db1133623224fbcc130b3e283c6208c43039a30942c149d1859227424fac837088127ce2d28dac93e325fc1c0870893df283c385869d0bc927b646189eb918e0ee24f4c6b312fe24b24f3c0930415)))) (q (q (ReplayFast.packedGroup 6 0x235c48489c70fca29d470e83a70d2234c45298acb1b3636c44cd88c91c5238ec25a83b107ca165c71b8e251c22256c6d68d9705b2360a0e7c1cf02f11b8622282670d1917762e489f908b910be217841101561bac477829300ae151421582dd0a5e0f441e081ed010e17d42ed881b095a21ec43f861f16aa231c1508607093a02742ee87b30f821b8442488ab1151177602c87a50b9210a444682b10dca105c28a85dc91571a5c4d64849915e212457e46e18dc225cc37089c31211177615e8870885f015c278852f03ca0d8c461881b0c0e0a4c2ee87b30f82235c21788d712de0794461852f0c0e204440788ab1382270c1fd835306a210ac36582a902962e144d648ab9132206c4468a8b170624ec49e887b16ed10be4548aa1115622bc2174b7f8baa21ba2eec05709e214bc0f283631186206c303829311ae1e143cf8791170e181c3c287910f3e235c4b7878103ca230c40d852f113220444078959170614044e083fb09da0d4c1a8842b0a2a1b2c15485dd02962e145bf4b8791522a84455897d085f25dc24c842f138222325c2c6e110f626425c1c909097214da5bfc9ad15421e14454897d11562dfa57ec49911190db649d893d15f901662c980590cb10af63fb82bc86c70db41b184ea97031fdc23f41618a260582406c513101902ce3ca87390f0502be05780b30a852dfe3cf8791093225bc46b89ad12ce22344bb89c1147523e663388f9074d2df6242839087c312041f04b7b8b3e17045834b798f760cda5bbca3b0f05213e0a781630d3a1fd4483464b830a0a1a278c4f1103e0a4c44986070d7e24ec49e87a911be181c4618b3d10221b0c454897d085d13c61e884f10a5e02ac27184110c9513c616e852f103e26e446f88b903ca25bc1498909029623d447f8057028210ac278464b8dd61c7a02bc0570c9513c60f289b9152e0f4440f83b50e3e231c06586eb00020a344eb884f167a1dc42c480030afe14a428d84c70dce176c3d286610f861dec0c484f10abe29cc14b4b7591be22e25b9c6eb08592dc639d879516dd14264f085c90a112b2651d860e8b8f171c56485b096df1e0c553878896db324452d4b5190522d425b5c66f01f12c3e2f88b0e96d301141e880f096cf357c3404b19891a242219cc24306710fb6507825b11210b665088d3d0b522c62152c2d905490e561f6839483b7076c13f44f583ca13d22c2c13f0b092d966d6841296c7030c4c346fd8f7a1bf25b0c9bd1a912d7e0e0849296bb079420885450856028218fc7b90b1e0c7a090c4fd02411d5e0c08700849b093414d447193ae145423846cf8b921b3c49a47158d661d5c38287150535057e0c0815e96672b343408b3296b71fa443446dd85a61b7211bc231046d0fee28089b909d50ec61d883fa96b3164c3d34b57840e241a38bcbb7080e2ed238ac7150e2e288a546c415151a11c25aac2c9130d1aee35d842c96a7059c2c14b519a922cbe6af8aca934f10ac4d34b279b1e189a57fc42b07d511c61a3847095bb2c9c6c14a6f808a0f4407746179422283c02283d115fe2cba2fbc4ff0126083a090c4f902410f1621583c0846f08dc12383c4867f317c30b84d314fd0ce60b5894c848f28bc19f8338848b091c12287e08b7717dc2dd4719986e1c6461c466b89461a52152c35105490fe633583f894af295c1fc466d8cd619b2236ca570cd90fb623683ec876311b41d8468194de1a02566ca6f1b112b2e5378d86870f0e1c56640c5818a2b3252dccab14b5289e6218aca8a9f098c2a7470b8e16283a45bcadd142d204e0f388b68f57098c3d5469985c2204a1e7c8dd0d31030624583ce806b030401a46b1891a289a2dbc73f11ba1ac42a345878b6e161a525c95b0c5a36b23d8c7b114952d3e2c6865c969b13fc50d4305860a0c241da40a1810e0282591cbb7176a2c8c3aa471193c61c425a5c347079a1c7a3c3c7bb0f0d182624a860885ab1454438405385aa014a5a4ca0f02f61a825a3c17d02f60a1a54bc2c907a22a5c5a2ca8914e12d0e0a4819c80a705f40294b418f461e4c24c4339867214a259fcd8f1b2d2cb621485c9165a0a6a59ec46b0e0d2cee0a5820a8b0b05342c24b39853600142944b378aa613fc4fe4b358b5a2c1458447118ede26222aec55b0e221572428c9e30dd210a44284b338d06366c4c08db113361cbe70e8e090a3e1cba56cc2a710e11f263e489cc89ab135430d461f829e2b622dbc5b709a6187a598c34713a11bf62c786fc965f123446b8a268f53203c3d449e993c61fcc47589e8965b1fc43f5853893ef27dc5654b2b8f122a9c3c14acf9aba2b3a594c5f106ad2c9e6988b1895d720043c645d78bae2baa592c41714712c065db8bb516021d524dfca03137d1cce3998586964700142034b21834e052c4844b1f894638a2399c5750c3d1a663998698963b34a45088d3d0b522b6a58dc2c914212c666a28b02962f1eec58ac0cb0f011b5627084cb04150c3e26a830e871f0e3c36a43c384ce0f0a589cca914b52c4671889431c652c3e39887970f0d0f3e29283cf15c12c364a687bb12412c2e3dc894d12412c260228ad692eb203c4ba4159945605624bac8a712e92c1e6208aca95ff2bfc17c4ac392c22b0c4ae4b05891a237c4b1483f864220fa581cd5b159d2c06158840695ff0c1417b4afd86b2172219cc339145d) (q (ReplayFast.packedGroup 6 0x206c303861f01c21c1c3f68747135a23645ad87db1679038606b860703ca206c30f849d0a5e235c07082a9030a1adc4d6847b02962d6c52489dd051103862d28d8f0a5e035c30381e5082a35e469e85a91a5212744b788c31036235c1468c7300b21b7460882f3018a002c2698657193a11b433f84a70d0627ec738861f0a3e015c1e88e0908560a945b183fb11a638745d0872102ce1c5c5bd8c6d10162c4c4148d491abe2b2c6cd8db107ee1a4407081770e8a12ca070c16716f634a43ce8795171a317c53a87e7074e18746988a7f05b22c746c186271b2e36b420983ff02a1035e0da849d0a5e079454b896f00b21b741e888d713f60adc06b89b9085e275c38385bd0e421d1c07081850d6e11ec0a581451492194449d893d0786231445f8a3b0671035e24e852f12de235c4fd81b500b21b7460882f3018a002c54b8ba102ce2dec636865503ca36e428f8d2907a216946c785a91c1239c420a8d7901ae0adc46b81b5093a14bc0f28a9712de015c02c87bb0b6e17644f181cf156e231c46288bf151606143c2879f0f22126436b815d12ee256424a8b5b097a0a243fb82ba81af31cc40584d3116e19b464e8b13105219f425386831302035c0c286b708f6052c0a28a49127e250c38b81531c3a058206bc52f116e25bc1e8880307c2015c2158a8b076a0ccc14583e307ce145414f83010a52095c13380d687871db43b887f50afe16243bd86f30bcd03861e8880300ae14bc2158a8b0aaa0ed4455828b060e176c14f87cd01c214a40728aa3041d058634881610673178c3fa8047055a105c3e6416182ce2dec3ce8795171a317c53a87e7074e18746988a7f14a616545658b030e9d054e24e852f030a11ec0ad83d110060f84289891d02c2145c48f83c302a612f418087e10ff6220c42b42bb8b220aea15bc8d7036a016436e8c1105e603140058a971742059c5bd8c6d0caa127429781e51b7225bc69483d10b4a363c2d48e090196180c5a58555077235e41548185118e280c14687e918e6202c21886b70cda29d469e8c9d0296296c33f86511052129c3ba8848836b14bc0f28a9712de01641f0805707a20d5440f83b707f60ed419984eb0196231c1f183e70a2a13e446b8301000e044c12b86e111ae032c55d87bb0bb22de458b840d0f4a1e1432f833909221e7c55081b50ce625dc4be8917056d1b86517826701ae0aa40ad841d0b1e1b842ed87bd0cb1035e29783b507f60f441db86dd0dd622ac14585cf060e12443e680e1008e035c3fe827f0e56179a152c52f00ae0a9457c842b086d1d3e6cd8d831b621d3a55bc01706a222ac28a83329547131c3734a8b8a5e1bac2aa4a5f8f4a117204ec09d0dcd0cc62948331145d2856502828694031bac1db47298e52291c14d44b396b605dc3ed84b293f71a744a083428533079447788d3092217242668ab7138e0d0c14c89f996720c62125c24b0489073e3dd81ce928f1fdc2a148db91b62d6a361c2630d8508be3d98494835713cc19981e509f228bc28a8a210d82095c153828b053e21c42ed85d9035608ba2e8c9e30ba1234e2e4849106861b9434e85150ec310a4551829a8aab0b7402b842c88031fa447f415d8686052c0ae84010d6a24ca0a9c15305460a5a248c5c9121e1c8424841ab888a06ac3b043018fc2155418048ab876a10b44638ad90dd50836294820c8cc326b455040df8a52037c14b422184320884108465b8cc22a9c32d412d8a5204b4517485787c60aca02cc0590bb9209e02883168e5b25bc46f89088dc3099c4134127824e04b414b46c3942a215a325c6eb0779177650b881f11a5157e5108a2f04ae083a28bc51704da068a284c79d0be21e12278c96b12cd11fe37583d1078110c64b789c70d3e2872217c73b0e0d1016463843c856f0adc51143f3883a0fca1b1c1870c95093e3ca87888497093c1258296857b151423d42af83d210120f6c9471c6102060f6808085570b7439642998d3a25044864295935a22a2057c3e70771016602c842f05ba14bc2788293093a015c054896f057a0d1c1a8835514be10ac23d81e911ae0bac1468543015e0a5414c82af055610c40ae861302960d8a15ec96f152e0f444f185b70bb21eec14983b50e3e231c065887116f20af420e816b03ca235c1fd888d122e1b0a1b1c50112110af62ec87a513c61db422e85c90d3a241c28084f2851b278c2db85d90f7621c422087f7140628040e7c5d90f4a278c3b685dc81bf02344fd4059885e0b7402b80a90f7a0162054c52f015610445b9405998e6134c2178a971742059c32680c50016195c02b852f0b5232740f28e0905ba16946c78db909e20a4c1b18b7d1af230445bd8c6d10162c4c1fc896f00b20d4c1a886cb029634a4414867d094e1a0c4c0884880b3127421782dd0a5e25bc54b8b7d09e2079445b805707a20f841498333076a1c7c1fd85150a22231c1f180cb018e235c44689430a12242440e882102961a5c14486cb01520a3402c869f029605ac0b486590a7a19742ed85c90312000c2af852904c61ff43ec80df0dc20a5a02cc7db0b920ab42e7805910e20af423f87e1048a05540e745098eda032c14985091212000c3d2814b0d3e1a5c2ed85d50d96000414682890a521f6c0b485890cba06242af82630ffa1f6406f86e1052d21265d0816716f638242d28e710a3e) (ReplayFast.packedGroup 6 0x32c0cb84f30a02285c27f8a130a7e21ec43f897d12ee28ec2f082a70f0906d64f182c2832f203c408846b11e902ce4078811015a0eb44518399019623bc0cb846b01661e043c187c312de06d427284d703e608943868547135906d623588ef036a193c2808ab506e61b0c05580770dd512e615885c485d31a7417443eb9382270c51143af92fe258a18dc91710dd07ce065880f102202cc4778a11015a0eb4451839905c20ebc3c189ad04c60aa406480c70dd61514055896310061a5c2a38919068606f646e8a12832f285c25c85bc815b1b940cb831b142e02b425c89ad120502b618d8a17015a1b940f383b3075a13a428a889f0196204440781f307d61ffc4bf87bd037916f64b783748973104420786ea809b01342de431b8dca065c3a389ac837b030c0de40ad815a079c45181e50ac502b637280ad113e0eb445183b306360ecc0568197123a284c20a874713590c6e408880f08d612e40f98a170666105428a8a1312de258c1a18a4112c102b618d80ad032e1cdc4d6431b815a1e540658782815b02b437281e711de025444f83ad11460e6406580c30192031c2a288cd08a2285c508828b0636284c50b87bd03ce163c32e89d70b96140445e812f11a50c6e23580010dd601dc52789d70b9502b6372819703ce23bc04a83a505c228444d682a906361be41318213046a08cc05686ea8df3032c3c286f912de258a372c0cb123d0c6e04a83a505c2032c408880f1422252418d89491022203c508814b012a227c1d688a307660e644ee896f13ce23bc14586e5109a0d0c4b9896293cf0dcc05586ea93bb23bc04a83ad07660e644b7890f12120a4c1b9828b1482258c4b984ef16790c6e50b846b0f06098c042820f0dd608d4056c0ad082e0c6a4b9c51512c3245c43c49499022203c50888ef114614040da84ff12de284c145896312fd06d60da8a168637284418d8a3d063906f60de85be928f25bc24845c78b8e285a1b3c29306ce2cec484490392de240a48fc7bd0f01247648e8a1083e707cc54c491d87660b845be828b141d23d63de8b1491bb13fc0f288bc91a7024c3ca826307ba1e8445eca1301260dcc1bb8085016a037a457cd8f14f922ae3de846b124115b671b8e6f0ad9215e16e874e9097284c049837311be19b20e2c29306e505e611981c502f12126297851309e91fee1498a608e4f369403087268a5b14b41f383be8ff31a743fc47f582ae05344bf8a328acb163c30185648fc705fc50740b981720dea3edc28f06e5149e0a582088573149c15c4775890a0bf23b1c785155e1e02217c42f12c11d3e1e68a6c8e8b079c39d85508e5725bc0228a0e8de7032c2fd87d68247196409186648dc31bac40282868daf237c55c4557941e1e742ab445591ea115448840d7882e035c35bc09115e919f66ce868913021a4434d839507ca18ec71d8e291192266c339cb3f1b6519b628084ff0bbd170e28089bb09e516f66128a0f1822170457d459d90ea251c439437591ae0dd22ccc5a51af501e629482970a3601e443344258e8e1092078c041023a03c22c8c2630126082a181c2910605018e00c80630a6115fe461844086830a2c508433b91620262123c233046a091c19d8341052d01be048806f15e915ee242801900362a42195c32b145d155612d89e680cf019c0374517882e18da287c5c3142912ce158850e88ff17ec06587e288631254542429f84b614a406f81490a3506c64b9829e835f06c40d783128423051c06b8210885f2b1c4af437592fe258a037ca1300de22f41ba43ff98ce202c640876286eb01bc03383748777231c46183ba87c301142f543c39c122cca19cc3cd16c50c5650781c9007e2c82180c599053502762ac852901390b562ff87808577284418a8a83063507660ec85c1141d0ade3a185cc8557285c4188562854f1ecc51142a5942e275c528429f915e2522027c01900360074027429981961e12146c6e3090a11ea145c2dd00b1095e29782aa84971fdc18942459186297a0e7c7eb14ed06d623585b08357096c537405980b217720c2c96f11ae27ea0b0c4a70d05057623e83250af5054e29183e082a31a5c46e8908823325ec51d40e187a210ac5b140d786420c9c125405981ae103c2088a8b1036015c21585450dd602042ed84ad10f614bc23f83e707c6187c461860707a22d8c0438af911de016440186dd07c2020c08c848708fa0a6451787a50f661f04070869f0ffa0c6412b84f90601046629783d116c615ec20b82b108521ef43d240e1890e29240bb879f0931035e02c852f00ae035c15085d50272046424e85ff03ca2cf407088c302a225bc41084ad10f621fc36e88d713f610a40a981850a5e015c21583330a2222dc4b786dd07c2119c56b857b008e0c9419182450fc206ac12b8287010e1ff438785e682a711ec35b814b1492212c0bb893b0e1a1dec51d897d13be27320a8c42b050e0ccc15382d481c314bc06b81e50272046402c849d167a10546bc8e710a3e1b7460882f3018a002c41083f118be31ac32a85d5054225bc694805707a216946c785a91c1236e454b8ab715162e841b1816711ae11ec5bd89fb18ce32042ce866d01c217fc41087bb0e82073c58a89ea81c331cc26988b70d9629d464e814b028a296c5248829127e250c33e871702a6129c70e86831302058206bc96f01ae))) (q (ReplayFast.packedGroup 6 0x4860b280390d860b7c1c78c25185a2c1c61b818d032230dc61c81df0a2a07940b38ba10186098c1e88121011a01220b2c2c904c61a84317862b0132285c3ce86290f261e8c083852f0bde0aa40b38ba1152e18141cb82110a0213fc50981650a6e0a4c53b837484231a8404c8a170f3a283c3178263020e14bc0f286290f261e8c2f7816717422a5c02283970a4a14ac10882fb091a0dd2090c20b024203e2304c3d10a9d17be50b86a102ce2e8454b82870a5e283c35081671742030c1cb82ef0f82206c1ba8a7712d20a4c147860885df284c0de8093054f047401f80f8820f1a840b38ba101860b241e889868133026440f8a13107220dc41d88ab0d4218ac30c81671742166c3a3813314220b843a7409991561a8408380990f3a283c0b38ba10c5e18a413181031422024c06182dd05c6215c50f8559123a065a081ca131372285204cc6a102ce2e843ce8a1107d2283c3cb87a30f260a9c061862f0c52098c17782e107a2011446f810301262ad4509853f0132238c59a41038a9e154457d811b0206105c54285a285df18ac3de89210e9217bc17788ec854f079c153470d87a20b2453842a78f7a2482083c6a10c5e18a416783d11156059c5d080c30f3a1e4c3d18107141e284c15382cf16121c344bc8983092a14fa083c0170022024c2d081070a9d2bee131854f0aa21082455c831118618ac30286190c5e22a440788aa946b046c51a46059022181250aca150a6d2a66022848507a20b4c2d1457d941e059c5d082e10afa0a1c0bd88d7153102fe1ee809314ce0a4414780bf0a952bc661285c115612b8e1ff8b1295b305a42f34ac7903620d450984ff151f13bc5478448958b006401089fc809b013430e4a3d947a2adc4868a9289af23bc4f284d70dc9259e4bf89668f6b1fcc3da44b989721a922c0ca0f0b02183a157c40b055d2aee1e68a008cf319e469e8d488b070f642c14ab98a4a14ac51045ab905219fc6a484a70b552ade4bf8ae2948b29141d349239036248a558cc2d160d2abe1f48a1094ab2004527c3d1140124764dc8a4f1426051c20c44bb8126083c2fb8a54854b236415243d389760f4c48e45f5811217d23fdc48d0ff5048e3738af081e7048c07941df83be1c4c5074601942a1802555cc7f19290cde3e28336926b235c4bf89348f671ecc32f45df8e86177a1b9c501156a0dca552c96f12c52a8e4b789629533283c54584e4921b0b841658ac29177052c45d8ac512192a462e4836d169d17b621485ed05352a3614982fe94ef1cac2468a7691a7234c50b4a8b891a12144b14a858d620c5a541c553090a15ec41f829694fb1c040a38220848b1eec2ec824494f725fc330412f825e03b253bca7b14bd29be35486fc906720cc5bf4a6b883207ca4c7c505131d1bee57f8a168d7b0b241e48419051e1af44e88307147106fe0ad81be8deb1bec37a85c91265209e4778461154912965088417094a209c1b744a98a2212a41864a6782922c9205eca1300d2024403380bc945f0c845174a5f891a1cac17c49b59426024c27f81f2916b25b43d188b5136a178252dca170e8e0a921e1ca170e920aaa16cca110b52357c6dc8e7105b20f0a4efc911155624321e1cd8f078527361488a388f83277c3e0897d139925ce4b98a1694a725fc3914a5180f606a2476c97f12b91cde0ab814d02c6278c3b044438e6e23b42214a41942e23a42de49ab880626aa51ec48505962a4a519c5c911b2242a517c29105fd25560f385708f1b1ee44aa44e589ca283a16bc18305ae1e3250ac2930db923fe46b88fe940b163438784229083207c4208a1281b7036c06a837293d7079428d457f8bb2278c2bf424f8e62093a057c2c9015d279e474897f12c527761dc89c3918e10324b9c8df12e527062e280030d4926be507817f07d926ae24282cb0f7d25ce4dd86f892c30b4c1464951882210aa4a4c5010996177a48dce1d1235247e16083708b870d1c29785c2923b1804392809501dd24662ed85d904510dbe1b78296920725fc1b248f585161d2c50747f98ff20a6a22ac09501262ad4432884908a9237602f86e691a7275c2de8ab10b99227e4ad884f964e36ba426c52f05ba0d1c19c47e784c61e12026c3d900990e2e3f3838b141d2126509813d029e10a440f8600902f055c0a7871682670a242c78132870f0e1c61b80c505e6304c6088a671871114e5088329102d10c64a1845286d310c4509436786d20d9a04ec0150139038616480e09043100c42447db909e283a3c3c0cb0f0d018e01080628b231e542c8415d859605723a5c2cb16f91c9e5468a168e1b121458240cd92fe0332074c81f01d11be650b85df157e16c2372c9af142d092e463824a8d870b7c3a540a183c60282171c2e3140916ee41085ba87e320841f846a58e4e368a350cb7b13ed16f64d58a168a0f04d409d8a1713ae141a2a0c01d0032076228ac023003e0762272c0450d41106e02282b68733283c5a486b9050d0b0e28089bb156a218215bc6a5141d0a9e149828f0a82284a112c90f14d624d20f9c7db1425065e46c89aa8167079c28a899d09d102b615b8a1680b3228c44c80ad1022203c05981971422227c170805908d623d202cc3ad076613cc2808a1712de0ccc0f284150a2a284c20d876d11ae258c02c87bd0b7d065e4a880b3015a0eb444c88a30766) (q (ReplayFast.packedGroup 6 0x1e4e14d85c912251a5658387cf02cd19ce23288d2866b15d43e7861c86570cac19a8528866308743d5432b86560cc22fcc6ab10150e9e23680c51c1235ec63981670b3e18744058c7b074e2c4c5b08d31165e35146cd8b030d12360c4c086731336232434a895b0a562b6c2698a7e847308e42fc478b82da1d0c3c0416782ce2c1c5138a2516a51dbe2368c2d144e2bc46098b528bff194c2ff46178c361aac32a880b0c2d0e76236839c8ed73584565474f9ac22b3239ecd5f159919e64de86788e5f26f46a54719905219e2381c8291a950e9e64983a6870f0e1c6354701870e31b2005c387001503160628c6a8d570314636461b818a002a1c5c38b0c3518761c5861c8b3f0e2c63443d987b2167a326c3d90c99059e0b3859e86df0dbc50846a18ed62142340cac7142d04ce5018132813b006404e430d85920c320c8c1810321065e0cb8a168cc7007c56242a5854a285a1b9c9b906e5192646f8aa28c7f20c442041158f86176c08a86628c7b2a3c50b45d38ba61d0431e41bf83c206fa317c8c3106518ae06587e68c4334a412746198c7e1e2a2ffc6550bfd185e5898a568bff2b8c52b451d98e6134c32b446d82ce1932127cc9d08da185c005851d0bfe19546358c5f0f762c3c5c683d9049e27da30bc0c505e6193460983d9171a1ef42f8879d0f09183e63984d31555182e08d808f01f118262ec89e3147d17fe639800b09a6195a28ec00b18da1952211c42101f110162c689f084e70a2c3f141ad829628720b6c0cb04e614bc50880cd0c0e2d2c3838a12819b09cc20280cd0c0e06b2066c747142209cc20280cb02da280c00086070dc614bc16e84850e1a1d2c2f78045135625841e880cc82db1d1c5018a1104e60b2c4eb82730a5e28443be877f133205b406586070e7906b6208851c819b033417d416d8fe6283c46c8a130516073c3f4888d128206b4387860f02da108a25bc6af096d17f646388a10bdf0f4416983b88a3b14bc20784e314a906b640f829b085221240d6887289bb024c27f827689932ad416180cf050d09de0f4886084e723a44eb80cb0be2180c30385ff154e17bc14484650fe613241e88a11059209cc30383d10c0617bc2ff8289080a032c16484dd04ee0004361828703d206fa13bc5fd141d09ce26f88c711da25fc4fa81bb047e258c324842303ee1824139897f0f8221f428e85bf136e09dc50787df03551826509896f0fae283a2fec96f13cd137e1de84df0771137626e84e3076d17be154813b0c0e180c2f88405019620041e885ef02762cf22f7ca130e7a17bc5b880930bf917be3eb8a0e880b004c0068607080a032c2f782e1085917be30185ef1426207c4eb89b911b627fa302c2d3085917be20280cb0c0e2d2c50844058be217bc5078b710a5e17bc50786d70bde137c06580810bb6021c009800d13ae0b84453840514260f342d088c713ea17f626f80cb154e1f54131802d0379101650784df019602042ed881f114e0b8426f80cb07a217f41de887f080917f640f88a705c214bc47485af09be275c06583d1077a231c220887510f62a9c3e08a3b0fa916be4b585ae8bdf032c04381aa8afb024c43045538c5a27ca090c26302961b6409044bf903a12fa2a8c2930db9152650b881f13b61b9229fc047008a178a295cd7b0c5a213a20dc58f08271ef438d43cb83f6081c1a1438f9076285a196cacf1a7a1882186c3d116c5041e0838a1285df284c0838af8819f033c0f942df8ede1c0c14d42b9810e06aa15ac93b0c1508de282825d07960ae20efc2d30a5e11ea0c8c4110e01063612d855082cb024c2a441218836283a05fc0cb0f0102860b58422812f34f450885a90cfd015604b819c809f0f4450b862f01861e5c131812114220fa40b280c10592134c6398c5f0ca6195c04c879d18260bcc0628c6d1016327458983f914ea0e9c4de86791a7a35243e9868103ca18a4050883506a60d1c1d58d8f1af216943418acb15be366c6c18db11b2e36b42098573009e140426281910a6e28ac149818d0c2e08da027ca110592011450b81e51ce202fc50882c907d2285c0f285131456013c02a40bf817e0c9c19080df0a52084205fc2fb03be1cba050ca110c5e285c061879704c604841f481650592079431480a1017e144c515804f0322015205fca171422030c3cb82630242059416489870a5603040f280bf0a02130427f818c817f098c50b87970f3a284406181210592261c297851f1c12387472184d318e6317c32986570132304c17980c518da202c64e8b1307f229d41d389bd0cf234f46a487d30d02079473885a515be2b343428d8f1b3636c41fb86910d360e541f2863b1c7638a446484131b5a365c6c18d790126154c2aa8ac510c202fa11bc26f061908460a489ea83bf1214721405591c2037c35582a3064201520c8c81b0a0213fc2fe853711060a4c3ae8b24831b235c3d187930c5e18a440d87c10bfa14dc43d849505262d0415a8977046e28c4499416594222a5c50b412194260f341a382ee820f0f744da409981321e7460940ff865a0caa04cc79714220bcc3508099142e1e7431786190f461e4c3148167174203fc1aa835115120d1c1a98a130e1a230c454853f11c6220443e8719160e30b4612857c81ff1a840b38ba105e6026450b879d141e041c29581210186020404380ff0c11) (ReplayFast.packedGroup 6 0x1da181c321060507160e2890e861f0f244e641ed801614720b7c1ed074e0d640b742ef8ac2100216ccc7b0b3e1ebc2d941cd87a20a3c1b541cb8c7215220b9ca170e7625ca0b8ca1303d20d34177407783ca01da0b7ce311c6607b43db894b0ce101de377858d11ba01dc64e8787142203a473885a51b1e188469e85a90cfe073446b851f11c22e846dc89c71a522e34326816f02e2102c2088e091c3a1e3c72186950bf213bc5898d7914d22cc416c88c71a62185c37a8c13030a22ac47f84290b9e210c21e417182de237403b8c9d0f0e284416480e90b4a188469e85a90cfe1b0c0e688d711c22e841e889c71a522e3432685930812238c35d878f0002103c05580cb0d2a390c52f8a390bf21c841908b13160229a416c8d310c2e0fbc60986f70b5505be46e80770f0e284407485a51a7a235c4708ba111ea390c0df8c9d1ce2363c36185a90a3e36e46948b8d0c9a10244718e1d0f1e1af434a8d791c1213ba03bc8dd14220b243e083d10f0e0f3c4f1807702de05cc0b885890c221bea03bc8dd0f0e28441648c9d0e62169c0748e710b4a363c36185a91a7a01140e688d70a3e23845d083d11b7234a45c6864d0c361e641f9817b0816104403b8e091c3a1e3c72186950d56072c2ec83550d4218220e5c71f077e1da41f383e304c61e5415b81a71826122c0e586f51af20c3a1f9c9e30bb21eec1e7873111ae0f444e3842b11c60efc000840f0156231c1f98a5f081a05ac39089650dd224943b34799837e28443c388dd079e1b0c47180010b1e0fca37dc2b507e61fcc25f89dd092a1e643b4440987a210ac20486fa91c70f4421587d291c32a5c50842b592ee25a415a48dd8c0e0d5a377ca0f0f2a1a7c4b786ee8f5f145459146f5971a1bd41f747878f0e284c5088b4b01960d5a3c7cb8d073a1bd640b86f48f0f181c1ab44098812102c3e947698e621e1a308c78f0f5e1da430848db85ba0ce20efc17f03bd1f4e3e98a00847b08f413f48d3865a360a468cc2d0d291f5639d8a168c2f31cc3ea45ab8b1e2b02277c5f90c2e2c4c2d5443f8be223420e5c43f0396143427748d18dee1d8a455c8d7128d1bbe37785e49143285c201852f0df50e4616e8390911b35ec597474f96061d3a0e2c9df0a020712445c6eb169521ce5b0882890c334c40d548518fa610b23eac5b30fa913562d984d483571cbc0d5484f8b522d42420c2c9142120e624283c911a120ce40f89b0905b0524528473398e6134c39948298b522cba3edc4d311f11f5663d879b89a60f7a295c52b12b51dfe50287608edf181c1ab476b81261e6a115c7c30f7208aa39ec021003e0064131879501bd1c0e1d68db880d701ac46e46ed83921b2602880728d8f34c438146b794520a222cacd330b291a2616983d10cf9154e39d86ec8a57154c295467d8a5e2802335c8c30c0e14fe3dd8a0a8a6b0a2c3618a0e89671b2450b44af941e05fc24286c6874f38c44a58e3283bf12140ef4371818e20b219ec4cb09a20ed218ac3d915e2304a066c5f101990bae2e08b530ae90ae611a86b681fb30943b740cd81fa1dfc3be87d5106e032c4eb80cd0a6a284c3eb896f141d06ae3b58d3d1a8903f63bf877d0faa20dc06580fd008a1f9c50989d7019a14d207ec68f0efe1df43ea883701fa03342de40fd8d1e28442d48c9d0e861cec62f8b8d0c9a03143078b131a5234f453484d318e630441ec8c6718f60f7c56f873d0ca614741fc871916ce1dfc3be87d512be08fc17089630c0e0f4407e8db903ce390c28089991cde0ae44c989990a021a3c50885a9193a1d0c39d8c5f171a1934062860f162634a469e8a6909a631cc60883d918ce31ec1ef8adf0e7a194c28e83f90e322d9c4b1877f0efa1f544af823f04820b8441b86030c0e0f4407e80cb0e921d1c0f38e43035614fc17a83190a5212f416089b91426024c1b841ab9cde14042698c5f171a30441ec8c6718f60f7c56f8a1107a21f740d582eb064214a418c81770ca20f44509809306e212f425988fc835714041e88db905fe38244dc8a131af60a446c185290a36147c0d588ba857326e45098d7b107e360c294851b1c1222ec44581ab923619f207ec6071b7232743be877f01961d0c39d8c5f0ca614742698c731c86000c00c801b003a150407e8c25070e183c58983f90be22e343aa864d185a2c1c6338c7b07be19e4694833d00820f4469887dd0e5e00a408e803316ce2e843ea868f0b1620dc2d68575142234f456f880305f629fc39e8293091a1ac47048b1d12be0c5c6c28241118e363c6ce8d970d1236cc4c0899b035630441d341ab8fce06ac5098ab510ca07fc21440fd8be201043bf877d0e86032c3038a110faa20dc000868f0e76317c5c6864d018a183c329851d193a2c4c1fc8097003a006c3aa805101fa34f42a080031b72134c6398e431a520c9c1e882c914d21f7440182fb16ce382408e8293091a1ac45d0895f062e0e741208d8f118e2c1c6338c7b07be2b7c39e8d9b0d12260415c84550356304430e8a7f15b636146cb8db313360e9a15cca0f04b60ae40d58b47156a0c521d3c4af133226e473783a6895f006c00187db122227042578dad133a256c737866a903b1ef42df47e7879a14821ecc3d9160e289c51285828fc70b2450847d3859228423d5c9e50a2624da3d1c52f15491e5e28685110fc1))))) (q (q (q (ReplayFast.packedGroup 6 0x284c6bc8a1105920f442d4835701960ee4463863b03690b5e16483b906160c2416b854512c10fc66c78d290b2a234c6cb89710a3a102c1ca84090ace18cc3188b1d0c4d0bbe507844312fe02f441e8aa102d20d1c50983f105de12aa1a7ca8d12110b662b386ec847b2d946c78d96817b1dbc1e88a11059229b43de85a9096602f43b180cb077a231c31d8a0f069e35e40dac5a50c4201dc3de87630c0634f433f8d8f02c234a464e8c25174207cc07e8b29171a304c5a9823d162603a4239851f095610743f981b505b20a12177c9c705dd12ce1ab876f05a60f4406583b7017a14bc50b873b09651bb6204839485b301dc6128c1317422d4c07e8c9d05b11ba64f287708a4314bc18640bd94260f7405e804506ae2ca4065852085b331cc16c434f808a0f741ab8b290196148205ec0bd141e18ea05eca130ede0d3c5088a130ede1cec23988d90dd214bc2bb80bc8dd30f7439d871f0196166a1a7ca17069e14bc06380c90a8a284c50b84ff09e509164f182448dcb2bcc35ec5a915d919de2c685850cee1c6a122c607048919de33d8b688ce30ac420b8a3905f60a4c24681fe8cab1ad428c4635885219dc24a45f3918617cc49143398672284a27bc7bd0efd0d6627b8a168673106419c40f58ce20d62047c08f0c6a03d4131885282df05bc32a87b685d7283c60882ea8d77206c30f46b79b1e1a945744427884e0122356cb5309a90b6616c8a44847b16cc11e85150eb62c8a16cc2d90eb62b922bac97f0add01362c5804c85b32e840b382d8809b2e842ba87af009907460e882968c2f387458f8e090a3e185a005c701001507ce1fe87008123024403781f315f1135626a879a8d5725fc4e745978ea213bc2d28596876336e44cd857307610a166dc8a69165e1d444cd857315de128c21f83951c120a121d8c4a3087e0ec4204857f1c1214722fcce09015217e234fc5350a3a1a7a219ce1d086517e64c085f88d43382428f8535150e1a7e21f857f08120e5231dc97f11ae18ea245ce090a3e14d428e848a8ccf199c32a42858a3a0a122fcc751133610ca0d9c1b313c1122e245857f0bf115be2b78a9b06c910ce704851f08651a6e45189008d2b283c4b782e88b2f35ec57642e9941e0e04174829a8acf38dc2cb4547929a151a219c6910acd0f6e6948adc850b15fc204427d84fa0a14219425d87b609744c74371801a0dc21fec0fd08da2342197c32f1c260ff22cbce3d0b2d102e71d840a8aff38ec2bf46339c2218ca349cd330e5d128672184a0887f390c21f448b9c86122a2bcce430af113265b384c8894f129c264468396ce1a0a11ec23d153916ce2d98a9c865b0cb46c2410d821a28421e7c3d10fa5072e0e58a16866b25341e7404d866a01321ddc00f077518464628610813b008404e45cb891228822a3c547051108ae50b89b31396172a091c22b024510ce21988ad11511a1e50b883711ca1b9219bc58f066d0b6e14782da873b0e7418a44af895e0a5a259ca1711be207c25945478d5a151a0bcc15502f1152650b89b90a91166650b89d711b226e440f86e485b70d1416d425192e21664316424984a2092425e44f789ee143431e468591ae0e9a316c62d113d13be59f84ee82f305240bc404f961a013c3c246818b261c6a0fdc1fb16ad0836280820c89e325dc278426798be30441338680880b1acc3e284048d03134c1ef467383b21cca021c32700861bb2334c8590ae1195e6c187330fa119562e78492835734cc0d546538ba217220e5c9b9039515b671d856c8c9b382428e45619c26158231dc96f12c50c5632683148c371c0440546179c763844712856d8a6a15b2308c9d5001117e61f283948acf2a1c72185668b8725bc1ba435986b20a6a2bfce430c750c6e48a831a878f20bc2bf411182220f8c1e342f1870a0bc22d5c3d110020f022d3c9ad0cd1167e6bc8aec873b059c3e7839c8acf10fc71d83b10c76102228ece110a39128e25186928ac3128c715453591921a4a28ec8c91c5513be6ce8db28993366c34344b59b3636ca254c6530cad002e0058654891739bc34d43e59cde0f9221fce710d35102e73884b4881339c41f244018a0226e426443f38f6a0a221e7c4db0d6d0f260f08a7c8777003457542d185a220e21b8c01306e102f63398a1680bb017403280bc873309b4254432b8ed6284a07fc0ff06550e2e4188680813b003404e4267847a0e2a11bc483046d06460f4819084b321cc508423d87b2167a0e3c1c704b2099c092823c811324a449584bc80ef2ca4044807712de284402283d1091a1b0c23984ab00020e6203bc07711ae0e9a1cec39d160d0e9e4bf896285e3221c58041ef968a29b20e2c0330fc60bea054c4a70d09022603b8a0f107a25bc3ca842f02d22cac39c823f0e9a23fa03bc0770a5e05ca03bc077079228441458a0f0a6a0b7436e81730ede02a203bc1731422284c1e683c9074e01dc2078411068e222c37583bb01121b0c2a281ef05e2176c2b34089874e0f2420784110dd6284c1e68347077601dc5088a0f0d3e1e5447780570a8a07bc04482f10bb6196c4b781c5127e25042ad840701ea011c2f143c9879223d450843c987921d2c50843c982e6283c34f8a130b860d1c4b783d1143a0a4c3b543a782e60f241d38a108793284c0b9834711b628421d3c53511ea10440704077887e) (q (ReplayFast.packedGroup 6 0xade03c8a1701c2140429784f2849b03842808079142e14bc061815f0bb6060c52e80810a8a13ca070c079142e096c29780c303422a6424283d1008a06942108a1105c614840708a5d0579070602283d111361f7c23f41a58dba011419d8b6880f301e40d2859880f3070426c84d109ce0e4c3b7825b01862a640228a35057601e42bd8a10838314bc0e483d116c628420d2ca13034a213450841a5834207240d283ab054a079c50882e3067106960d081a51426030c12d83cd01260a9c0e08745049a0114305424d95320a5a0e0c25b1426024c06183cd054e070428086751436052424182968383068446f85b0834b1cec4dd85c6834320c40d080c3106a072450b852f1036284c55787ac83430684452859a83431ef4452889d106a07240f388310ede069415481a11036284a0d2c8d502be069441881e70f7a228c452889d106a04d414e858f02661e1432e80470c46070450b852f079a13fc35c89a48383206c50941a184b6285c29784ff082a068410d840f0cba269437186eb16b1057e0af8a1706060e5c3a381c1113a159422741c182be285c1cb873b04b60adc3a28095057205240f382330a36140430082b10e920c0c3de86070aa2040c44c88950aca1e9432f846b0c720704126860c888f052c51942b782be285c1cb873b04b6079c1818a110f7a181c46185650cbe11ac24283d1008a000429d808d14e604a415b42b9872e057c50b873b03ce096c1e68749060628440e488c30aca18e42de850105722a0a1cbc7bd0c0e1e02181c447072e057c50b80c3008a0c0c24181e70e7629cc52c8a348907030c022848302361a2c3ee448384c628d2181c447072e030c0af81c90906284412d8093008a121450b83030a961d14152448382be284c2cc433b867603e2223c15f142e20c40e48a1105c60aac0f383398bba149c19c438b91ae173215ec82d03210aee41887430f720f4402288df11722ad423f878082bf0af43de860703ca0aec4f2838b0a5e111c0e488c30f7a181c15e86590b260b440f282bb13ca0e2c1a3842b1426057c256897f10c6235c3914447888e23bc2018471095a284c5298862888f02cc2b842d1830603243d342bd94220aec0e482e316ba030c0f2825b0a5e12141e8804501c20af417d8a350286105a15ec9e50a5e297419989d685770af41a38a1306a60d4452e839f106a079430387bd118621bc43a87f711060aec15e8835068e00641a98351073e072450888c30f7a181c16887a50b1a062428781910d6a25fc37f42d19426230c43a886f0fee111c3de84290bd2164c189849705a10aee24986651422143c3ae85930822050c20b82ba857b1dbc0f2852f057a181c3de88c30f4a197c2b28483118620c4437857108d61fca241c4370342284c40d8875088e0b460e0829b0d52172449a41a183ca096c29783cd082a13fc0d0821b0a89046608c881c857b148450841c985ba28420d6c48315c106a607c866f01dd069e1e681a1819200e412d809316d61b7a00cc01903ca079c152417f84b605fc0d081491121068654c84ae803328440d3807704b60064508804507a21214361825b02fe06a40228485153205fc351850b034106a635c8a990d4606a40d088cf02920a2c143841705a2284a0d3c50104b605fc15e801f09fe1bbc50981c9007e154414581a1034e121c0d646ef8df6052454c8296857b140424e86c305ba01dc12d817f0fb2051c0418485003e14bc15e4083818e020c1a4842b0b32284a00fc6ef142d006600c801f0042037a10dca17010e0d4c0638081041e086c31e46fb808a2a6405e825b090a05fc0d486a312aa1f622bbca1711be15da0c3c96f030d041e509834d020d19d633a80b506e503ae5098503041e03ac1bb46f7816a0caa37ac831142d1bbe418819683770ab45c081ba8ddb230c2c685d90cc905460a8828880d30ddc0168069101101365d0804c8d5b2cb41948a108d1f1f8c4d34583891a160a33fc3d103f61dc4321c35510361c7a0ffc87b117e10f20fdc3d103f32c6c4f641f583f607fc4ab851903f207d4483463f92de27ea309c5c913f627e41a145e992fe07da2c2c8650a022ad430943818f7a17c42c242ed8e421cac390841f090e0bb211cc5c907020a6c35482388bbf15d414d45cd92de259a202c513145504f609e84048aef285c4ed80ac89cb139450b4527942e0b0c0cb44e593b6177a232ca0f090a1392221c0bd0e861ee404989db0f162c5c22185770d1e17344ed863f08ca25242f486430466149a321c263125d188624686d70e562d0c50745b591b219b22cac48d0b0725bc39580548acf34a42d4824f0cfd14260b38c250b821ab2259c2630f11110e3dc8780856f051c37580f8825f188c0974187941e096c246872b056d012e173818700950f661ec871d15ca317c221858289572da40ee85b4825f00fc09743d78fba0f5c3ef4473941e1214022819c80ff01fc18a444380ee3092205c58300ff14245c64055941e0bec20b814900fe0154109435794260f3419541d381260984282820e83a3074c0e841b5950e06d2177c8c70ccd0bae69e825885b316a434142d7984a0baa0dac40b0eca0b6205ec0bd036a285c39d883b0ac506d650880bd0ede2a5c5448347036a02f43b78a1106a20d4c54482c907a20bbc022848505f60b5c065835686131634321871a836b) (ReplayFast.packedGroup 6 0x79440f832701c214a426384d1099613f427c80a5142626e4408880f08d601ec45885fb0a6e18a43c1407b808a096c0ee80ef082e1f7c1028897033a1e0403d882a814b07041e083e7118e1f8449187dd0956029431040ff85262c6207bca110b5234f469484d307be1dcc5768c5f0e662c742d28a4a81d3363c2d28ae881bf00e406f8a0f0cd21b5a06fc76f01d2237c4dc8b4d07ba079412d84ff0cc603dc04980ff01be2844099829314c20b242c1413387ba0b2440140ff8ede2d340f2825b09fe198c1488a1107ba0b2453340f78ede024c27f81e5010903a60748a1080df024c27f825b010a09dc02c80cf00de011414b86eb038a03e2074c1e50ede00e433486d7141e096c1a3809309fe237c4af848d0e560f7403782c900a9036647488ec816b14d42b086330afe38dc2bc84a1072902264dc88df1065016637b8376807328441e882d3011205b40748039141e1ef42a981e50f0a1e7c50286bf01b202d440f805911b214bc4eb821904aa177c0a782ad0b9e1db433f81ff118e2b4c0648499067a10ac43b841713b2224a074c039016a283c1458a1081b300e450780b514220a2c4eb82dd090e207c46c816d04321afc3de87850f3e03644bd8aad092a12f43fb8917140a27ec1a187790d9a231c24f40d98a5e01645088039141e02d4145808902da1ef40f287850f3e281446c89d7103e1afc10c82dd090e03644dc87230ef2231c45f8ad307a2126451684df0dd6119c1124039816a207c29780e9017a0f44022848505f600e429780d90e96284201cc97f0f7a284401c80e1140a0d9426889d715a61dc2074c2dd1421036602c840f0822138c344403980b22a5c04489d7016a236401c8411032206fc35a897f0dfa24b43f98b3c8073096c16e80b50aa226e440f808911b205b406c8a2d14ba10ac37582ed05a200e42c987bd12fe1c6c39184070ab60f5c07b40d987a202d4297805905ba2b4c38f8a01018e103c07480b50a5e207c04489d70eda096c0f28551137205b406c8779088e0ac4539824a81b3275c2a889b911b2053406c8a7302fe03960a687bd12fe0b7a06cca61090a254c1c887bd05bd02d602c852f016a283c50880bd14260d1c26e8357051e222a05aca1303a2284c049852f00b20d1c1e688d902da079427f835706ee284416e8b4b073614b44b780b51332166a05ac0b5052601dc1b3890904c20364072814b063228dc2b4852901fe04ca0e8ca110112275c1a383cd00b223640b6852f05ba21345a583bf118e1ef410a8785140a154c315825503ca13fc2fb8591029608e42e78220826707443644069801e00441738aba80b30f4402c801f141e0934383874714f50166509801f141e1dbc27f834706ae07940348a13068e0d5c149809309fe0ddc1268831003e283c46c816d00b221a425b84510f7a04cc36d829480d3284c04988cd0a1601a214ac76f14260d1c1ab81e50f0218ac4cc8366849b05b43a487bd0f0101a604280688497121402284731182109a070c1e5064e0c84070422196be21d210ac9a30b35046e0bf8a0e811f1d7408d823506b60c6404741b38e861ee43c0408983ca144c201852f042a08840448a0f0365085627a8a128367284424b840305ba14bc4eb816d103e25fc3de88f5152e08444b08309000228b459e8ad3083629bc0d94089903e284416e849712de0a2c3de8215049a275c440876d097a02244938aa904950856473821511ca280a110c2210a5e007c5078a111042284c145881f12de0b7430387bd0ae208544ce8ad30eda09364dc81cf140a1fe2110c01f141e28444108a13103e25bc16e860707260eb42858215119a08840018803005a0a4c22a42219042007c5078a1105ba284c1458571103e230c4ce876d09a2114439e839f092e0dbc15884f68433275c4c287c8842b26842cd4211801a004c06386048393007c50741a58cd62b443d241a3945a26d20d0c68710f2140448f419b942e284c0b8841482bf30441ec8b8d0aae0ba20a1c8d713f5047618c81768207285c21d85bc816711ac50b4079823a21b200fc079054a28441e8857b017a2a6403c81e7053e140400f407d84b605243a286c5143501e6508807d0a021dbc03c84dd142615442088147030215c40f3825b03420724059876f00fa13f403c84dd14260644154815f0ae2066c30381a103922a7c10c8215034603fc31b82948167084c0a18a730a2e1f7a03ec07908221dbc26e8191028e15c40f3825b04ee23ec28d807d0166088427640b3812a284c0d081c90a2e040a03cc15f0ae2079c297801900f21ef430381a5018e03241d685450166173c54f821100f2057c2b881a5018e03241d685cf0336006429785450166079c3de8607034213fc509824d02be15c40d28a4d0dd6176400081e70bb6131c235858f153215ec294812312fd0936450897f06121d843548a6f0d9d08464d2877713421ffc4bf82de834b15c40f3807902be2a7c3b7825b0a5e1ef430381a103921b7454c848507a201140a98677052615ec17d8b3706460c9450980e10a0213e41e981a508520ac414b8129024a1974510859307ce0b441e240e18a52096c10880de80f301e450b82b900f20384280824d056e285c3b7825b03ca0aec1718a10857710ac4a883c909d90ae6509884d14210ade03c8a170186057c2ed8081056e103c208850f1421))) (q (ReplayFast.packedGroup 6 0x7c1e882d3001a004416880c9051a0c441dc40d387ca002420440cd8012285c50885210a5e0b4c0668a0f01a6103c2088545149e0a842db83c70c0e230c19b828881a7285c5088521019a14bc16983d1033613a4069406d80da285a038c071142d02260448a168607110c50b421b8012086a0dac009036906ce0d98a1685db276c50b42e9801210ca161c00906b10af6004843e857700241d842b980121a7a142c00905090ade00485f8854b0024350404f8012013a14ec611142d0a5600488a084ef100450b426f801218f2135c8bb142d09a626b8a1684a72dd450b424d86e6285a125c8b5142d09261618a16845b2a5450b42299096285a113caf7142d08963a28a168447109450b422180121c9a10fc9b9142d08660048414842b2ad450b420b8012274a103c00909e507c60048a0683bb282450b41db801226920e8c00908e907164098a16838300240f841bd80120cca0d1c00909d906464eb8a1683130024274417f93b6285a0b6c837142d057e4788a1682b32afc50b413f932a285a099c993142d04c63a48a168253237c50b41259376285a08ac00909d503be004844881cb23cc50b40e38e8e285a06ac009086d034e50789e515a617642b280d50c0e034a06ac28b15a617642b287bb0e3e032c29f897f0d4e16dc20e845c81a70f1c3c640cd942e14bc0a98a110a421eec16983d1003e096c108852d0e3e0efc2a289a50196231c1f1874b033613a427c89e30bb20e2432f88710fee0334297801f05a60f441df88c70a4217642b2871f01960844182896100021e32066c2bf12fe123c51081310d66146410f822303b502d603b8c5e81370c9c298826f04d21f8204cc28b135d025618a8b8d0132114203dc7bd081501b654a859b00da280a038c0090b3101b624d86af0d9a1462035c61f09ed011e5768d3d0ee500e6046806b01f1002601c806d13420024507896f075d00260368a11008e024c0048095142601ec164899d13321cec4d183d10eda21244638293067a038451c4009942216a401c8047012635e469e807b193a01b43a1873b18be2a5c5d0846d018a183c5898d2914d22cbc5888a131c12134c63984a914ae025c16483d11b72363c2d284a70ea226044cd8009118e137c07180d5171a2ed41ce871d07be1dcc5768d9712e202d43188627163a29fc30e8c1312fe1922004c047013600e40238093142616946c7808d162235e40438e0900f6284454b8ba1059216a403687430e76317c066899d1342079c1e88c9d1b7204fc0a6871700120a4c3f48a5f08d60a742c480711472105c07084c7099e0cf40ac830701ca06fc34740098126284c4cc89a30fbe219443f80d3027e00e4066899d12d225b400487bd0b1a18d432e40d3934226644888039019a26744d080090f7a16344b187850cba09ac113409b81a6011c0498a13011a2844164806d134226644d183d1008a19c40778429013503be02380931426023450882c900da26744d089990e76268c0f383d1008a28e433880e1053610a426384cf099609242c240d3941e25bc0498a13141e1fb204dc29310c901c60a68d3d08da03143078b131a5229a459787511336134c63984a914ae025c2538981141e3044394815f07be1dcc5768d9712e202d43188627163a29fc30e85571719011e50882c900da268439d81e702520f4402387d90b2a00e41d3404780da00e44d080470e560eba023c06d008e01ec50882c9133a266439d89a303ce04a41e8809b06460c9c19283210a5217dc1078a13098e133c27e84f9067a231c1f383070eda2884003807112d225b453b858305260494076872500121252038c06d03ce04a439d80390bee284c0a580c701921d0c3a380cd0e9226844cc8909121e1944149868f12be051c03885c902d62b6411682290312045204dc9a113320bec3fd82fe808f284416489a113321cec0f3812907a2034c0a5809b00f600e40228a0f0dae1cac0238a1105920f4426f88c7152e03344d089990e5a243c07785e704a608fc103877b0a9e11ac203816b0cb9026e07c809b010a019420b8583069d034e03d873b03ce04a41e8820b0daa134438f409b80f61344265871e80db02f4036406f8a4a290a036c06d13722ad4509834702520f443de8921017e00b40de406d80da1c1a024c049033901b603688df03ca04a41e88a130d8a0d1c049837706ae04cc1b38a0f091a01ba036c06d05922842036c81f1426024c03d835507a213fc1bb8129132e267c1ab8133141e01140d184dd0dd603e403680d305220edc2708af501d60d9c042809b1572123442d413392de07941b341298072098c5b780cd0f7a1e12077cb6f13321d243a380390e5a25bc36b823f1352178a06fc5cf1102167206cca1105c20f4444c87df0b0501ee2b8803900f607ac3a489ad01b101ee01c80df0fc601ea06fca0f0cd21b5a03dc03900f6123446f866912bd01ee06f8a13137200e446f804507a20be4149872d0ede096c0f2881f00f6051c3ec819d009206343ef889911d901ee01c80df1426237c4dc83d1008a1dbc17c807b14220a4c484825b03ca207c06186eb000203bc06f8a1307a201ec065808d0cd215c42f9846b11ee04a420d40ef8b061f7c44c88ec814b0c9419186c1073201ac3e387e080f7284406f8a13137200e446f804507a20be414989090e5a0bec2d1876f04b6) (q (ReplayFast.packedGroup 6 0x36c27e84f903ca1ef4529897f0fea26242df819d121a2a2c16f820505f6015404f809a800f02dc50880db0ede07944f286bb11861f041e880ef01ce140427e84ff098a130446b8053011a29cc0a5841f010e036c3b781e514e6052c02288d710362844051848d14ee25b44b48293121624f41b480070f2e1f8c17d40a3942223d41ba40878f7a25fc18682de80a7036c05b876f01ce235c26084fd0a0203bc05887c11036230c35d850d0a222794508852903ca0a5c15889e1029a0454029811502960ac446b83d11036096c022818d010e06740df81870d4605e4163894312220a4c4228a3908620c8c3f084590d8209fc053811f014609142224053941e25bc27b869705162a942d785a70baa26440ff831b10fe244451d88470bc2125407a87b311ae23d41868053141e25fc552408d81b6023446b80b10f82206c46186bb142214a40f28a0f030a13dc14585af01761ff434b82630b4e1e140d8822f1321067640d88c30d76278427b819c822b206c46186bb0562278446b80bb04b601140a481d10562235c4b7811509ed07460ae819d92fe2af4545819c82bb052446b8187022b0d0c4a181788177278446b87c1141e25bc27b817706860a2c3cf8791127602ec55240e7816e02c406d881b11861aec4f28a110ede14a40f2829f0632039c06d876f03ca02c414f8a0f0a520c6405b86bb0e7a235c4b781770c25039e14b88d701cd03be06d80b11036230c35d89e514221dbc29481e511de130c14f8319141e039c14b873d141e23bc4b781770c25039e50787c10562278427b828b12de16bc552817706861e7c3c880bb922e1d7a05bc0b101b61dbc29481e5142623342fb40599426024c27f8347079a0162058ca110176283c02280b1064202dc1e882fb091a0dd205dc5c3016302c400f8a0e816328440588a1301762564002828b0f7a1aec2df40bb8176007c507838a817725fc56140b785922842058c0db09fe024c1e680b1017602dc1a3837c8163085c06d8a11079a1dbc0f283210522085450780b102ba1f34165803b107e118423180ef03a207c416289e505521fdc1c5862f135902c606d876f1422008c1e6821701ce0c841488215141e0084164883f091a08ac08a80db079a13fc049829101620d1c1be411595ce150c18e82c1022a23bc4b188ef01b6123440d81e5132226b41d1826910f21a5c48b8342822b0d7c27f81e507460452115c48d085d08561488321012613fc26e804514720bdc17082cd0912209c1a680ef06f9039e50883cd042a085c06d8a11079a1dbc04984ff05c228bc41f82f501ce1ac447780ef068e0df210ac97f042a2b0a077c09309fe07941bf838306be0454077810101f6157a10bc0db079a024c27f834700b1085622d846f107d03661e880c311ae25fc12d829f008a2a2c00f8b090a0228d456183a705260362072ca6b0ab1036e10b86f5055629040f3850101ca096c2ee82150492284c1e680da81cb0f0c07289ad0716283a10bc98b078603944d68217003e23b210bc6f5078603944d6827d131608ac520824b141e1e744b7866109e225f451182bd042e298a15ec5e50b0224141f942839a522c741968d97096a266c543856d04a21d92140ca0f04b6051c46040db808a284c3eb86df11ee07341d680da80a7014c0df842a83d3304c17941a187aa068208bc52f06e214bc1a384ff00d2076a040c0c701010446009834709fe14bc0f481da80fb024c03e8a16821f045c087811084fb0a04141827c820f004400b81068013369400483f081ef02f407b4055817a0152048c091142508a61958228856f1f14376428d8c862632134c4710871099e27f85b5142d094e16c8a108407032c2fe41ad89fe283450b41a18a4606b20c7c2e705a103960728a5a82bf057c283417f83ca002445b41458d7a28420a0c6e5142104f603b8145028221dc28082688233284c14881a081ff0bf407f82fe81a717fc04b40ad815a0d4422583451426072c32740ad815a0d1c12940ad84a6016e509828d0752032c381805b0396032437582a90e6e28440698545015a23d4507811902fd034e0618a130e6e278c3dd86eb05523274065818f1742363c6bc8a130b4a34f4508873701a611b405e8c5f018a16a42b38d29055e387415b8b2f14d22c4c1ff81670c76304a069ca0f01a61fcc2e8813d0405034e5d0846d017a317c0628d8f1af2284c2d28d3d1422159c0b085a91a520aa4608816707fe2c4c5348b2f0ea2034c0748aed0ee62e8450787370f76061438b8267171a16ec2ae858f0511063e0bf86b312fe23ac3f989390eb2194a069c99b031e147c25182bd072a034c326857e8407061414d417f84061acc4bf86fd1299046650888f50bb207fc39b89e30fe605fc25f85d1118a21fc08c894484071eec30486b312fe0c7c38287590512080c180430798221422150c691057a15fc0698394851b094c1a881e90dd5094e0e58576843f07a421541cb86aa0e3a0bfc9e3088102b60e588ef043e208c0e582d30f7602b44a882d10d86164c39a40ad91de05fc056421f94260d1c1a5817f0159072e0cd82d307a2007c53885d903960d1c1a584190492094a0e5ca131046087c14682a1018e08440fd856503950a360cd874b0f720b4c24282870dc60aa43df897f13d20c7c46b82890e2216e42e9421f90460d4410f82528337) (ReplayFast.packedGroup 6 0x13fc00381fd046a0122003c0610d8235e44068b2f1c3a363c253875107ee0a84543899b1b72181c00340678b3200a2032c0290ad625fc0328a1105921ee4359897f00ce1aac301858f0f0a1c24131807d0fee0e240d7808304c606dc03d4083862606e403d407d8052019c3dc86030f0a1acc4bf858f0e1210343e088bf11ae278c10e86b312fe0e9c49c8279093101ee342848d0da215342f5406794220f443dc806712fe00a426d895d00f60a24120807d01961e14033807b051200040148a1107a225fc26d895d048201f43758243074e09e43dc86b312fe00a42e8840d0e6e278c3e089e9117e12fc49c887f04e21c5451d82af141d01f616489dd1512270c1de407b80ce136c1d3848d017a25fc4ae86b302761cfc19a8b0b0d322dbc40a82790db204841fa83310a31019e09c81370e8226fa032c9751585018e6bc8063158625fa031c3dd141e137417080630d0a29dc14786ea80c70f74022809304b613fc0f2806300ca1654342406381260f7407c405f9b2e094202ec6830992169444640559af6363c2534053941e304403d404398e61f6a019cd7b0c5a2c7439985410a2a1ada015c1e101c900a60158a0f12de1a12013c029004e03b2015ca111426014c02280bd01260f7412d808301f2032447b805500fa0b2402f805d0252021413b802b07c60f9c03382311392051c1438001051e0be452f819910d6021a015c05300ba284c094805f0086011404983dd04b6020c07c80c90592021413b84e5076a02345098053008a02f404983dd04b6020c07c80c911ee00cc02a805d00be0b24517812907520404082810b04ee00ac509814b028e03fc1438417051e018c1bc402b94e629e420b846900560c5a046c05f00ba284c029804501260f7412d808301f20324164808504ee23dc02a807d006604a4046814b028e03fc143841706460004147823500ce0be452f819904fe1f0c043408d87ba011451780bd04b6024c0cf8555042629e42828231048e200c03383670565021e06586f90166257c0b582990c461c6a042c3dd008a28bc05e825b010e1062041ca13008a02f412d805500a6010c03e83dd059228bc02f805d00661d4c093862501060264509805300aa0174164808307ba0114517805f017a04a412d809301920e841d480dd04ee0214509814b028e03fc0e68090810b15540468505010902663eb85f100ce0f9c04683bd028e0d1414383bb0b26104a033c3dd008a28bc05e825b02ca019c54982fd0a52074c3f0409191fa0de2046c10504b629cc53c841700520c5a041c04307ba011451780bd04b6097404180c901ba02141f389d1010e1062041c0bd04ba0f740228a2f0c4a049c021825b015e020c17e816500cd021e2be814706c2200c53c408587ba01145178625024e02f412d808305fa28e403381cd0a0615f2041c7e10a06035a02fc05300ba284c02a8043002b005400980bd04b6284c04983dd008a0b241a480c7145e17d4075864b01f2017c06883e7082e0a5c17e812b00cf1224465405d83c6079c029825b1426024c033814700ba1b843de892080fb024c1ee82c9018628bc211406780a6284c09480bd00ce140450d406783ce1be202eca1301260f741478345019e08a40ac81ac80ab014c05e825b1426024c0a481291436089428086f880a7079405e8a1309fe096c2fb8053068e019a029c0bd1426096c04983dd14220b242ca8684806700cc1648a10806702f4509803309ba041c27f825b01260f7402283470dd60ddc07c81e5010a155447e819305f900ce5098033019617c43eb40339426010c64e8db9017a317c0198c25070e024c694824f07ba01146bd81dd18e6183c2698b131c121c6409485ad00a601545d0859b01fa079c5088d3d0e3a16a453483df1052363c3b984a715da165c4c08d971336017403089710915017650880bd04b616541d74055817a096c04983dd008a030c153860b0a9614a40a4807d044a08240ac866c80a70f745178a1080871bcc06d403382fa02f412d8a13012600cc0a480870252089404686f8806705ec0be80bd00a6284c20c825b01260f740228055108210e402e8033142605ec0be841907ba0a3c02181e7045100ce2ac82870dd62aec32580eb010603e408482970066034409582fd01f6172a046c5011435021e509809309fe05c4042405d94260a4405c830e808705ec0be80bd1426106412d83dd051e0b3c1bd8b091472064c47e8a11008629e202aca13083202f412d809307ba011427f810702e2016404885550dd60a5c0c980f900662c6c17e405382fa05ec05e8a130de6036c27f834d02e215540c98195017a284c049825b0de6036c1ee84ff008a017450882c900a900e607b81b4800f036c058852903ca001c05b8a110d76230c1e8804500a6278c01c87bd14a625fc4868a8b05f61ab4184858d1566219a029c0db0ede0794058829f04b602dc02283d1000e284402980870162284405b800701b61dbc12d81e5053e14041e8804500a629cc0a587c11036230c35d87bd14a625fc4f0890d15160be41498909121625b41b68a91056e253a043c2970292061c04c83748073011440d876f03ca0a7c27e84f904b614a437385db087a21f4043829714e6027401c8147058e1b0c21586eb074a0ecc0528189015628e2043c6e70bb60ac40aa829b10ce0692029c8c30d76)))) (q (q (ReplayFast.packedGroup 6 0x284c0f28116801b1dbc0f2800d079a0014297821908be01bc04983470382144427f82c305ba104420786eb021e157c089868d004a076c466821a801b284c00f8a0f000a09cc00681e51036230c3de8a05001d004e0b1869d0471003e002847700b1003600f8005142609cc5078a130f7a281435d88aa800b004c2078411001e284c002800d0a5e01941e7400d800a004c208840f0a5e0034507801f079d00662b28150801b2844009800f1426103c20888ef0a5e18fc00c801311de003c509852f0c7e0014208840f0dd600340108501039e0f442d5828d118e008a010c0130822103c37582dd11de003c509852f0c7e00140f2826f13ca00341e884b10b560a34185831101be13da00cc28700c6176c3de8a0508520134108400583ca004c208840f0dd623bc0078a13000a14bc0e5835312a213341728019000a01dc025829f00b5006605e83d1142200ec01b8529053e1ef40fd8319141e18fc502807d08521fac3f8893f0a720ca452482fa802728440078a13003225fc3de8013140a2af4507825b090a0f82009cd29049e02f462f8c25070e0b74297897f03ca134c28f8e09001e284c2d28d791b1e327403580c901862e8407e83ff16261c640b0802115a634f4056842b0e0629a40098c7300860a044c0882905ae15bc3a88a7f0852266c29a8008804302f403580c900f6003c50985a51af2363c694824f193a317c612838701862e8407e83ff16261c640b080cb03ca235c28f8e09000a14bc01081cb103610d41fd80cd1b723874529872118e6010c4c0869105362c0438e8861055a199c3a881d9171a266c2c58038804301ac064807b0f7a25fc0f2800f14260164010407b87a20b74297848712de1cac23d8a0f08ca0bec00f842b060901ae1e887bd0a5e25fc0f2800f142607ec1468059004225bc5078465003e066c428402191ae01ac39085510042283a035c8d703ea2874540814b00fa0fb202cc8d70a021f940d18a530dd1003e00789e50a5e0d1c0e0400f868e14bc007840f09fe081a007c059001e044202cca1100b20b741a3852f11161bac00f87ad141e0f9c1f181e5043223bc03d881b0c7e01aa03dc3470ede14bc0f282190586024c27f860714220b741e6846100de157c42a80b680df098403740598a5e28441a3807703ca0b0c16e82190822103c375810f022e181c0e0851100b2024c27f81530abe11f442a80b680cb007c02dc341141d0166297821914221044207828b0392222a00cc2d30a5e0a2c0328a0f05021bac00c86c30859013640d84ac80471ef403e40218ade01f200bc307141d001600b852f1422363c16e8d3d003a2c4403d8c251b72008c3528005193a0f441088a9717421ef407e81f3017a317c02c83ff01a62c4c010871f15a6032c0648545037a279402680210a5e005c10883d114221c7c06485450a2606f2026ce1d03ca134c08b80cd1c1235e4639804302c209644c087510d22266c0da88d712fe294c07482df16460504333804d14fd008603d807f08560a040e5805914221ef40118021082e0b74002805b092e0a8c15f85430bd201f202dc01d1622005c2978a111b1e008c3528c9d00f62a5c5d080fd184a07cc05e8c5f07fe2c4c1a38d791a7a01fc215828106a2254410f80131822142412c875101a605846dc899b0ae638743488b530b82072c02c87bd07a2001446b8a5300fa07e402d8733028203a470481b480270a044bf801280ff2a6403d8a0f0aea14bc508807b141e0b741e880c913da072c02c87bd000a01f650285ec80f7284402c828b0042046a00bc607003a02c2009c0170026096c24280450dc6233c3ab87130ca901b6059806c80cf1ef403f4065881e127414581df141d018e2158081050d01762cc8028809b2e34026404f90c202a2024cd8f00b9001e05e804900ce00a446b8a11000e170c35d88c3141e013c1ba848d12da1cac1648ad707a215c414982fb0f7a1f0430381eb01c22a44280890a809f001c46180290f52013a003ca11005216946c7851f1c12001c612806500922e8407e861b03da134c6398c5f0e3a2db41fc806703ca36e464e80430cf234f45b082531302018c69485a90ee61d3c3a8899b05760ba407482210b3d018e6c780290b4a001c612806500922e8407e861b03da134c6398c5f0e3a2db41fc8067193a010c33c8d3d16c2094c508851f11ae25fc3d18d2900c616a4142404f92fe012400387bd14060c243e088d70052013c2c7841d051217544c881ff10fe10a435487b10a32201c1e5404f92fe012400380670f7a280c18487c111ae01940f2802909f607dc38d853d0cb208ec14d85c9165a176c00287f10f5609d4132812308a60fac2948819115614cc3784049817a34a4024806703ca235c50880291b72030c164869b06ea170c4988ab711da1ea43958a0f114e0f4412d87bd009e03c42d180d8809332740038c2518be0e1c0328c7309a62aac0f68b1307f2025c03381e5005216946c7851f11ae34f4508897f14d218ec507825b152e16a404a868300861dcc3a78751133615cc70482a50572387420280e915da35e427f83dd147a08544fe4007942234f4033806500ee079462f802911ae23b41d38d290ace0b8424685a91c12147c0c3863b0e56052c5078c1304b6057417980c50c1e0f440608c9d05f62c4c0708417064e0c941918a6909f2) (q (ReplayFast.packedGroup 6 0x304417980c500522e840b383ff1626009402180ab0bae13bc4cd8d8f1b2e38242d485ff1a5200444c08a1301260b745db8bb50f96191c32286410cf602bc25c8971012a0b6c252825f00d1003e30e8a7f163a003c313851d00fe18cc3188da509721a9442e823300d612ec28082630239006604f847906e20d8a004c0b500ee317c26980451822363c02e8c9d141e0a2c5098d7b00522e8402b802b004a31cc70485a905e603140b383ff162617fc6948043002226042eb8d97015613bc4cd8b8d0a3e028c0f3896f0042024c00c80b500ba01dc62f80451822363c64e8a0f0516284c6bd80291742015c015802518e638242d482f3018a059c1ff8b130bfe34a40218011130202ac3e0851f1a7a1dcc0f38da31b4a12e43528889070a221c4428a470466055458083ef0012029c70e82db0f7a1c3c2c6803b141e062c0ba82b5159100ee32d871b0bb6217c48c80cb0116027200cc971012a147416d807f0c6618c43138b1d14fe18745db8bb5102e259c33d85c9003208fc3f9803b010e01d410640198f7a00640498049140605a40b580af00d21c2c12f8b22807700ec02e8045141e0a2c5098093079a026c025402b804201dc5098093079a017c5b7850104c600ac45e804d010901160228a13010101a604f8093079a106414386eb04f6176c0584001813e079c04782dd01260f3412d803f00d2000401d809108320a1c375836b0c9609ec0d485f1118e223a034c0191406012420d812f00c501161e686c3008a156414781e1083201a40f3802100bd011603b8093031a0114003809f00ee096c0b28237079a0b74361841706460c940e38a731442051c20c852c808b017402282c90ee901860128d8f0ea213bc6d18da500c201bc1c28672811f027c171885706920d140268559016d008e01182d480f3363c129406f9a7a0502014c081142600a401ac09f05ba0f34538846308f2215c02683450692030c1f4807b0172079c05b8a0f12de01bc280883f006a168402c850b011e01e414b40b9813e215c0268084811f030c3ae835d011d02de048850e80131ccc0048586816b027c6dc40b38c66147c03f40898112284a058c8b3118e03ca057c2630f0902b650785c118be32740298732815734f412c409d813a0a1a04fc607013d02a603f86310c650176002805c814f001414140a5800a06ca051c0050871027e00280da80e30014038409d800a04f204dc005023102260028088813300141814097800a040a04ac0050c2d02460028526811b00141764087800a1a1a042c0050ac5020e0028548810300142cc407f800a15b203ec005053901ee002817280eb0014135406f800a065a035c005148101a6002824c80cb00140af4063800a08b202fc0050df1016e002822280b300140e2404d800a0e3a025c0050321012600280b2807700140b64039800a04fa01bc00502650096002844a804700140984021800a04a200fc0050249006600280e2802700143ea40118e321b1c024400d942234f4006400f95b60cb402f400d9a52213a005cc5f002e218402384ee800b00140034009816a3092002ca1100160d1c6bc8a130b4a363c006800f184a006460882f3141e17045588701193a072c3de80bd18be17fc1ff8b13000a053c0ab807d012e058469e88810a3e36e416e852f07a238240f789ed13022e840568b530a121ccc12c81410ea208f429a8008800b00640058347141e003400787bd140a284c00285011155001600c800d001e283c00581cb068e00143de8a05017a0794509801113d6004c3b089e5006d002e00682dd0a5e002c03483710a8a13fc103400b942616946bc800d001e309400c8c1105e6283c2e08ab100163274380825717422d4c2d98b1307f200143de8a0505ba14bc1da88c71b72363c70480bd0a3e317c0f284d501aa19e470e816108ee25bc48188d705d626041fd81bd085212443a8869113ca26442e7899b036a12fc2b280e90a8e195a00cc00508ee007c000800514ba14bc1038501001a003c16e897f04ae1ef41da83e307ce231c0c1818114ca00440f281170342096c0bf8a130aa202f453983d110a2011429d82fb01961a3415881d7061210a4356847312de26442e78018803f14bc0028181001a29741e74011817a235c01c801113ca00140f28021006d00460088263000a01d41a88a5d08561bac507879d0046082c10288048023003416e81e5022e284c0028075029614bc008840301aa082c3f2829506a60d4452e8201040a0324507896f028605dc3c984570bde1c34370861505dd004628f800d001e309462f838705ba079408b8a130b4a35e46dc8d8f193a387400f801106a2095c7048ba101fa34f406983ff02c22c4c4c086910b52033402182590ea2266c012401f800a01d43758023003d00e628f800d001e309462f838705ba079408b8a130b4a35e400280751b72363c2978c9d04ae03547048ba11c3a03f41ff8b1307a219f400885a9019a010c69e80d316c2096412987511302266c3488024806f11dc0d14021800a01d41a886eb004100960da83db01d1008e0028a5d141e072c00682dd03ca045c509800f0a5e17bc46387bd04aa15d403e4021800a297450780750856003416e81e5022e284c2978501040208140e785ef0e1a201446383810be2199c34a401f8a5e00340028075079d003e16e800504e6) (ReplayFast.packedGroup 5 0xb42c5826304b612cc56a8a0f1822005c01285c5003202ac030898118e634f457981451336043429586270a3a18c405940118f0202bc016850b141e004c000400f800e002c0008a0e800b01ec62f8009001a002c3de8c9d0a82309426a804300a60234052800f000a089a007c025007e032c3f38088801b002c2a08009184a019c0f48ab0801702d40408d7b1426002428f800700421ef464e8e09184a003c01a8c5f1742024c1c383fd07fe17fc589801103ce009402186791a5216a4430800d00aa06344c08a0f015a002c5028047163a266c25c852b0a3a01fc4578632801b02d46c78e09193a00840078c5f001230941c380070102284c01a8ba107fa0ffc58985ff0022009402186791af61a94694804f1302218428f85d709de266c6cb8971012a1474054809f0042003c00480070102284c01a800d1af61ef461281e7004a0b6c3758d8f0c4e2c74056801500260a1a008c0a30022166a006c0b5010235ec509800912fe147c00380210f7a32747048c251a5202f42d48c5f09a6024c14083870b82142c033896f120628144e28b8d07fe2c4c69e800d01a601544c0801f004a31cc02185d709de266c01a84b9174200ac05a8009000e0204509803517421ef405e8281140a12e464e8c5f184a0e1c03383ff162635ec011800d003e009402185d709de266c6398e0901a601544c08d3d0a162e344b78021138a240c2e081e109a616a4694851f026a090c04b80910a023044029805900662c8c28e8d8f065e01fa015c0630056098c050825f0da62c8c608810d071a14ac318851d0c6601fa015c00500d9007e15480651049005e64e8009184a0ff40f98c5f07fe2c4c2ff80170cf2304400f8da31b4a16941788d7b00aa0cfc0d5401f9b1e0024612807902c21a4c6bd80830159006660880090a162e342e087bd193a3094056833f01322edc30c8b22802700f400985f10fcd004e0c781a70d0100460328b6f04c6024c3be8a0304ce016c0a58a18801f004c00f805e8013027c03b805d008a283c1458a1301260f3424e82dd004225bc02b80090006006c00e8051100601041938293051e0bec2ac801908fa118c230848106e21b2c143814b00ea056c07f8501001e283c0ea80310f421792007c1c300e61f0c136812d041e098c25980af00c627bc01c8037040606ec3f74009808a283c28580b500ba0114507828b1af6015c0158c9d00ee317c60882f3018a00a45d0816707fe2c4c01280430156175c277899b1a5234f43b98d8f1c1216a42ff8011130231cc0f3896f0042284c2698b8d0146147c004800f016a0024463805d008a283c1458d7b00ae00ac64e807718be))) (q (ReplayFast.packedGroup 2 0x162c12c873300aa2bcc0a2898109de266c03e80011822043429580950a3a363c3138027089a231c0b7807f0c6618c448185c48023284c04983cd00161ef40038029002202d450980291742363c04983cd1af6134c64e800d0012309438083ff16260014010800b0f7a006c00e87550a82000c70485f1171a) (q (ReplayFast.packedGroup 1 0x2c4c33c800b0f7a001c16e801b003a1d542a080031c12284c6bd83cd0126004406480c3019602fc14c862b17420294639800f0a161e7c5c6802f1a7a) (ReplayFast.packedGroup 0 0xa1100f6317c03880b509a6001464e8009184a003438085ff07fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a0008050000800840080000000000000100840200004a0000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a0008050000800840080000000000000100840200004a0000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a0008050000800840080000000000000100840200004a0000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 55, 58, 77, 86, 91, 100, 159, 170, 175, 187, 204, 206, 215, 229, 231, 235, 250] 0x40008a0008050000800840080000000000000100840200004a0000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

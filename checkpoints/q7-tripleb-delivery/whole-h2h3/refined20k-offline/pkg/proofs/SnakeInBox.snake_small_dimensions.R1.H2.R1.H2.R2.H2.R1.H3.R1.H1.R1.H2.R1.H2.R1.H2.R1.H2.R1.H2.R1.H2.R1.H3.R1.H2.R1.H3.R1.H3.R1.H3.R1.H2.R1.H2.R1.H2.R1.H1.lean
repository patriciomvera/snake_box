import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc5a839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x15222414809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021f43a86d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc56891) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842e859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c45682d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6d66234)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2d84f) (leaf 0xced96242))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe618c29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x10d1a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde1a433863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc4782f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x104147) (leaf 0x6a054)) (.fork (leaf 0x14227c48821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xba16c2681d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16626c49883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22844c889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10c145) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c23827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234467891)) (.fork (leaf 0x108a0f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc357f2fc)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2a84d) (leaf 0x120810))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16625449883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45683d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2b44682d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c6588f)) (.fork (leaf 0xe21b42682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x202384688a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb8d6a236)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1722a453889) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee1a433847) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762744d81b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2102202402803004)) (.fork (leaf 0x1422744c821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f62f45d89b)) (.fork (leaf 0xba1542681d) (leaf 0x121892))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc31833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0xf61b435863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043e861) (leaf 0x11762726c))) (.fork (.fork (leaf 0x101153) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc5382f) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x4e01c)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10f18d) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbdd742e6)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x10aa13) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x720dc1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be2844f89b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744d895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61cc3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c436869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x1c629c51883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f80e)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45a839)) (.fork (leaf 0xc21742d84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239464869)) (.fork (leaf 0x1a22c448889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc56831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0x124818))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba15426845)) (.fork (leaf 0x1622b44682d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x116a2b)) (.fork (leaf 0x19623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x122814))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x12622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc728e3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xde1a433847) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x109147) (leaf 0x73066)) (.fork (leaf 0x1c22844f821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a62cc49883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc29833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d452825) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d232463889)) (.fork (leaf 0x104169) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23746d89d)) (.fork (leaf 0x2022043f879) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e22c457831) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e6394718a3)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x125643484))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbcd722e2)) (leaf 0x1722dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10815f) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c658c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c632c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc4581300)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16625c49883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822c457891) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722644a889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ee35c63897)) (.fork (leaf 0x108175) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b42682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2d81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744a815) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678c9)) (.fork (leaf 0x10416f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc2d7e23c)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfa1742a81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043c861) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc588af) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x5602c)) (.fork (leaf 0x1c22844f899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11d88a)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f85d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b45288d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b43584d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c6785f)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5d64234)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744d81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x102a03) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c428831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12222408809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc658523e)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742d855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x1a228448889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ae35469853)) (.fork (leaf 0xee1d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x19222424809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021f43a83d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x104151) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc678af)) (.fork (leaf 0x13225c4a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d42a835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1da2c45688d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623c45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11b806)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1161a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220430841) (leaf 0x13783e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c31827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43a839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c45782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x107147) (leaf 0x72064)) (.fork (leaf 0x1822844f821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a626c49883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b232463889)) (.fork (leaf 0x102169) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba16c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbc5712e0)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x10115f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c234467851)) (.fork (leaf 0x10a16f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc3d802fe)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742d855) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3b47586b)) (.fork (leaf 0x13625c49883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2844e895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422644a889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x102175) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x102145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1101f7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xde19c31827) (leaf 0x12689c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0x10116f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e891) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e88c)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec39863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3182b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2744a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2022043e841) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1622b448831) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2c45788f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x4f01e)) (.fork (leaf 0x1822844f899) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e63ac71863)) (.fork (leaf 0x11518d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x11d80a)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10c15f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc758db)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb5563234)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744d88d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x1c62cc51883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224446889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11f88e)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239454869)) (.fork (leaf 0x13625449883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2744d81d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023846c8a1)) (.fork (leaf 0x19626c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb8569236)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0x122894))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x10e1dd)) (.fork (leaf 0x14622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc758e3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde1a433827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e434839) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10c147) (leaf 0x79072)) (.fork (leaf 0x1c22844e899) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc157b2f4)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5989b)) (.fork (leaf 0xc21742681d) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f841) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1c61cc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbd5732e4)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10915f) (leaf 0x123896))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439835) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22e454889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4d897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0xfa1742d84d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a625c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822c457831) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722844c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x107145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d6394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba56d236)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ec35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18e31461883)) (.fork (leaf 0xee1bc33827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a233c64851)) (.fork (leaf 0x10716f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e821) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394628a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc357f23c)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xfa1742681d) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043c841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x10a163) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e2744d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x17e2c45782f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x101147) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbf57723a)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2c45688d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6565234)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6985b)) (.fork (leaf 0x104a07) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1322240c809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14f429643378efe1e0c57943279ed606f47b64305860a2b6a17ecadb0bde0bf2191c7bd0f76064217cc91905f10c8655b8ace863720945c8882a860b1b0c5bc86c485fb2b6c42e865b0d850bee3dc87b70321025641e885d0cb62b1441240198032025217cc91703210bde54e8aa115e50bd644588dc85e7255c5d0895085e305ec0ca42ef957a20a20bac17515c10bb642e882485d71ed457342e98e262b8a172c52b15cd021e043862f15c10b860b3847285bb112c16cc5590a4d0ae64af82b88593265c4c98af2858310441fb82bb87220e4c0c7417582ea24cc15cc96303290ade59f87d0856b23f4480819082eb2b84497817512650ace1568419031e0b0c19542af87120e140c742ad883201e603c80d285570e3c1c6818e85530d7c1b28192854b3e347ce42038406372a151c2031b910a7e1018dc6853b080c6e242998406370a0e3c1c719c50a5e0e38ce08523071c66f4287838e3372142c1c719b5076e0ed8cd48503076c669427d83b6334213dc1db199d09e60ed8ccc83c3078465b427783c232d213ac1e1196509c60f08cb084db0784657426b8016329a12ec207189d096e1038c4c849b081c625424b840e3122124c1e3185907b60f68c1c848f07b460d41f183e2303a105c1f11819077e5ff820b03be2fc211ec20b17d908ee56a82dc84732b44164414f95a2053a049cad50125016e56a805a8453220c571421f88120fda108c77916da1dda104c77d0e161d42101cdbf000237020f5c9d713b206420f4c32b005a0cca044c62d01122b820f0ccab034232b20edccc9199605a60b48ae4839732e45958cba838f335c0d38cd88383325c64a8b2518d5002e0058c9118fd002e10881cb040e31441028c43040630cc0f68c2303d6071c0ed81e103d207040058f9b1f322eca005c00b178107060e08bce83d307a45ec41e183c22f9a0edc1db17ed071e0e38c0683d707ac60a41cb840e08140f181ed03e231946338c55189e30fc6208c37185e3074607820903be072c5f78bf117d62f7c07e8bdc84132ffc5fd82088423081c10281e318f631f4635820d18c2313c6208c2d184a2c4c613420d98d6314c58f8c548417082c5ed819b17b9082e0e58bde84131aec56d4207988a0694623420583c6080c61841e3840a081c0f181df039630046018bfb17de2fc45f58bdf01f62f72103c1f1182108160f68c1e8407080c0f881eb1825080e0f68c2083e330240018c0a83db305c0ce8c1883d7071c0f18c04838f076c0e38bf483b707840ed8be483c307a40f08bd683d307a40f58f991f2e2ec20f5c00b177d07a60e08bcc83c7071c0ef8bf2838f076c0e38be283b707840ed8bd483c307840f18f971f2a2eba0f1c00b177907860e08bca83bf071c0e58be0838f076c0e38bd283b7076c0ef8f951f262eb20efc00b1775076e0e08bc88397071c5e881cb03b63e447c78ba883b7002c5db41cb83822f120e3c1c703963e4c7c88baa8397002c5dc41c7978e070656a8bc280172b445da400980122d9400541bf80122d8c00541bd80122d8400541ad80122d7c00541a980122d64005400780122d0c0054005800a2c0c00341a7800a2c0400341a5800a2bfc0034003800a2bf4003400180022bec00141a180022be4001419d80022bdc001419b80022bd4001419595ae2b4c577419395aa2b44576419195a62b5c575418f95a22b54574417f94a6002a0bec9c9001505ee450800682f3227c00341779136001a0bac899000d05ce44a800682e32244003416f90ee000a0b6c873000505ae39a800682bb1cc4003414d8e5a001a0a3c727000d04f637c800282771bdc00141398de6000a09bc653000d049e3288006824b193c00341238c9a001a090c64b000d047e3248006823b191c003411b8c8a001a08cc643000d045e3088002822b183c00141138c1a000a088c6070005043e3028006821b180c003410b8c02001a084c5fd000d041e2fd8006820b17dc00341038bea001a080c5f3000d03fe2e0800281fb16fc00140fb8b7a000a07cc0070b76001207bc0070b72001207ac0070b6e0012079c0070b6a0012078c0070b660012077c0070b620012076c0030b5e0002075c0030b5a0002074c0030b560002073c0030b520002072c0030b4e0002071c0030b4a0002070c0090b3a002a06fc0090b32002a067c58b001103362c18008819715a400440c78ac20022062c4fb0011030e27a8008817f111c00440bd888a002205ac43f001102ce17d800481630be400240af85ea0012055c2f3000902a61788004814f0bbc00240a585d60012051c2e90009028615d8000813f0adc000409d856a000204dc2b3000102661578008812305f4002408f82f60012046c179000901fe0bb800480e305d4002406f82e60012036c171000901ae0b7800480d305ac0024067826e0002032c0ab0009018e054800480c3029c002405f814a001202cc0a300090156050800480a7027c0024051813a0012026c09b0009012e04c8004808f01c4000404580d60012017c069000900b603380048057018c002402980c20012013c05f000900960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3b5214fc29f094a3b1214fc3531da50a7614e84a51d810a761a98ece85230a4414e84871bd10a762548df68523129c7024287850e0a442438de6852312a46fa4287894e380a13ec27d050e121c6f24287895237ca13ec4a71c0109ee13d827d090e378a13ec4a91be109ee2538dfe8407080c13d84d31b5d09ee2558dbc84e30a8c13884d31b5909c62558dba84970a7c12584d31b55092e2558db8848f0a7412384d31b51091e2558db6847b08f414881f1198209f211ecce519d5082e105828704f609c465f420b99ca33a20ccc24b08fe1254123820b047a12b20cbcead08263aaa046c197033202341e8413f8342062c0b0813e80e7067403b80728b0b217425f446f95ba1e04237452f95ba28d4389875088a32afc25f440384c2052420183f087bb066c228439b83420e6a1e4c19d07b9056e0ad83c8864326ec56d400980120c8226ecae5154a0b82104c20915b90b7616e8ae6836b137400484250aee1642049c0470702024a0d9cadd03662ca40da452b95ce14bc5ab852a815b069405645838a5e2b9a293c52715cd14c62988ae688e711cc57245818ea62b721dec3bd15c115fe00088788ae727d457141bd837a2aba0dfc1bf0b0915ae49a8ae08ad324c457045678702024a15ec001057915964998ae08ac706a44e54561834204fa1dfc3bf15c10f061e08ae0889306a42244553834e1ce22a5c19d00e500c60cd80308a8f11d4572447d88fa2b9223dc47b15c911e623c8ae4837306e456e454183662b720d7c1af15b906de0db8adc8563068437e4007800e0ac229fc9f915c514e63a78adc8a6b1d4456e452d8e962b72294c9fb15c514960df8aca8a4329d4573451d94f22b9a28cc009159d14565388ae68a2327c4571450f94f62b9a283ca7715cd14065398ae689ff14a457344fd8d922b6a27dc19d0c2d13e63668ada89ef1b0c56d44f58d962b6a279c6c515b509d63638ada849b00242c841f184ea093464f8ca1038231fc6428c6f03e2314c05d8c54849b093463f43b19d020ec474141b183622b72277cd170f0a3462276c045032512b62568bfc849b0934644449b89363d82275c49b1ebd125624a8c2888ff11fc61c438986160c3c5248a2286cf38bc1b38e3080f706741c4807a89d335a44008d6a89c73a044b28e8281530cac054832c89c321742f1877889b71e4c0f78195000a064a269cda510c2368a268cd771af235a46b58d5d168235521fac3f5163a0ffa267c85d104112fe33888208973059c23d44b586662c1c19744b3857614ca23bca3508c910a61fd8b4907e90f36524834587b6288a174c96112ba2bca16cc8ff120609ae16c8ae684b7036c58380d68493097c12c420d89be061425d420788522b6c102c63f0d85078e1a28ae683c3052c1da41db879a259457041cb88ee2b920e3c19b0b91052e0a582e915b90306572847b08e6029c446823a8017072c25981c703b607b466381e104b6092400581e3040a081c6538ca9041a09ac6298c95184a0302135cc2d188209ac62a8c97186e1adc56d426b989e30f46268c6318ee31fc64642498492317413581c118e5096e13581c104b631dc647800b195112ce6728cee8397340c68084b319e2072c67944b383da330c140829704ef339467641ed84ee12cc1268c8f03da096c63c44b3994a09346448c7e849b07b463a8c73041a07c60ef8c5883db077c1248c5e83bf093425984b503da07c425681de896b125461544b388fe30ea256cbf90be22fea255cdb1000e36ca254cdeb000a37b2253cdf9061e37ea252cadb1d76270475e44a389462b8c7998a3d1e69128e56e8f33099a3cd224dcae31eba109c7ad44979efa06fc7bf425d9f0a00247c3425b8492318c12e847f040a30fa124c25b092e1254124449788fe30f224acc25010a309a243cddd111a377a23fcc35070230da03dc07b00e511c60ca81a5032511be2e8875288db04a40c9446b91d6118a232ca2b17322892231c8f10329118651a8a2888a319642e785c882f32b8c44089fb02e605e446f4447915222bc1fb44459e221214789410f8ee6051c0878194824f2b8c4fb8b9313f1047e56d811f024e1b120a3c76f028e1dca221c37f06ea064a220c8650e3a1dba21fc15f079110f62138ae2887714b4573443395b619c4217c85d0d8510b64e789d1032110ae3a68adc884f2a1c2a08ae688472b6c363811b083b1b4c0ca441b83e607d40c74417897a13045784415906e20d441d8add00820352201cb1504690fc61308149046d0fb606b80dd107a0fae0208adc87d3150c132823287bf059412843dd83ea01ca1edc8a7115a06421ebc45b08b2063a1eacae112662e4c49a411b95b61b1c08d86c287a30aa419643cf925e2b821e5c9f315c50e3e4ac838f129d0f261308258878f098c0c943c5907a210420c83c38106034a1ddc97112ea06521dac231161e08d21d9c47d165e11da1d7c83d075d0ec64b6896903290ebe32d885d06350eb668e8d32874b35a41338d6a87472dac36643a192b22dd44a9439f926e2b821cec95916ee255a1cdc7070df906b67a281ad1e8d0e3e08f82f0870729d45c88a7a8703190456d435b9ca639a21a9cec903523b2a1a3cf67068d0d36225852686972d5429742e389e20b8a193c3271ee10d1e1938f6e868b14c459d852686871b245b486ca867f14f40fb852c8677)) (q (ReplayFast.packedGroup 6 0x1ac65b8839e8d5f2b6c0ca85e50845012652485ef021d00ce019804900611ab626c84ba8d5729242f788dc8d470b5c15e46a1807200c2182cadb0c7e0c1234dc6dd0db62bca08fc119023d1a663be871b04211a562ac853280eb022c03a411d823a0494279468595421a12105c77d0329077e3bf877282432a8c31f894e8233048408c84f28383077c0e0820a8d23383c711468f9a2e1e6468c40d79e22281c789402b81ae00ac06941dd9a2e077468c468d95ca072c5a3847a8d17258c31a89548d133bc478246879aba0eee6a08d48826f3a041dd8e82824704dc0918564825f04bc0c94685948a0022340c8e1172a238a33fcd170f16346233ec55f15c919ee37f82b08cf3141c5d385208cbf1fe432f46778bde2b6a08fc11f0ac9021e043862901a519be64b8c950cd304b409881928ccb0ac40c8465f8ffe2bca2a5ce791d1d01d603a854a8cb337341638dce8caf015c2fc4101820e040427946378c6e0ae44aa463796ee18dc3244655881a0fda084c52d021214d2329cf091e39076e0ed81928ca316942d183270b4e09dc1a382968c9f1ff40ca464d82d211ca1fdc3fb169a0fda325cd491ab9191e56d89bb0c8d192615c819511122562323cadb0c7e17bc27b415d87960574294464589f22dd413a464395b61b4431a84fc8c8314f427f463391ee23cc5794631906a20aa317c0b70172063a163c229058e2b82231c463101220343174463900a2034407880908c62bca317c8f5032918b62628041065518ae12a8b2d04ad188e05b80b90bbd18760e381908c37291428c4619906a20b209acadd015207542a04133826a04cc5784617830e063a30aca430f061dca087c8dd11c205c408746138e7a1d0c1e54611806a0f0a307c18f0836181a22bc9db15ce115c572460d90c20e0427b460b828a18260b185608beb02dc2fa4607828a06042b046059492288a0bbc53f02ee0f2a301c18f083604fa300ca850a0117fe56e81d9007e06ca213c53d084e14022feca351459167e18580b90b3d0f0e14683c28bf7214c418831a8bf300d405c818300610ab641d8837016e0ab219fc33f15cd17de10081ff031d17d6146807701a517ce43088208bbf1154229818e8b5b06bc59981b083ab07540ec819287670ecc57243c980ee0f22213c42715c516865738a83139a14022cfc037031a00c22cec66b09f5166e18e831f031d16664e989d50321165e4e98595911615fa2c9c99b098a01041964591906a20a206dc0db162203522c7ceed1e010a7676e8eb1053916367438e9a8b17397473b45899cba39c22c3ce351c9515f67058e1e8957382c71244a78956129a278cd6f1b05136e6b78d8889a710c46ac44ad9a8a3562254cd451abd0a161428d3284db09b468744a599ee343a251c26d1a11126e67b8d08892f125c78b85a11dfd125e24385a11e05121e24b84870b3e3b7a24bc4a51ddd121e243829d0b3a3aca243c2990b363a7214cc2990b323a2214cc2990b2e39ca14cc2990b2a397a14cc27b0b26393213dc24709a638da123c24709523882123c487048e09ec14c8dd4890f121c7064247892e091c2c88d9a892f125c2c78d84892f11c42c68d7088e310c42c58d5a886310c42c48d4688630a142c38d34850b09e42568d1e84f309b41428d0a84db09e41368cf886ff26f4218437586fe23bc47c837508e110e63c581e709b50a9e42e866d1041054e1538152812f0a9c04b405d854e017221bc439086d0b3e27882ce892715f424942cb8afa0b2a0a8c57d02a1077e0ef85ac8417077c642820b0946327213cc1df04f2125c64341ad835a126a2d4c1ad0b5116962d285a88bb73c3479145d99e1e3c822ebcf0d1e4117567728efa8ba73b9477c45c99d4e0a8a2e3ce7d1d29171673f8e928b8739f474945c19ca639aa2dfce2d1c8116f67168e428b770a4470b42039b1e080a2dccd91040516de6b38d7a8b6b35946bd45b39ace35f22d8cd3b1aa1002e0058d2a8b5f002c69445ad990a09e20efc5ad03be316a2d6cc5718e109767ba825c852f3dcc12e42819eea3de213bcf731ef107b60f68d12847b07b4688400b83da002c68a41f1847a33ea0f6c5ad04ee0a5c14081f103da33122d6c23d19fd16ae11e8cfc84bb3ddc12e43279ed20c9a24dcf59093516a67ab849a89d73d5427545a79ea613aa0d6cf310359169679781ac892b3cb424a45a39e56125223fcf2908fd168677584a58b3e3b6a151ceb905450a7e75b829e86a73ad41a984a51d850d4e1a98ed08b3f16742cf8eaf094a3afa2cfc3531d99167674c859b9d0a166673785979cb6165672485939c66134e70e84a9890e3822148cddb05210a1e6ec828684fb375c13e44a79ba609ea243c299094e12a46e884871bc112a62548dee894f129c6fe42039b42080a138cd9f04e1092e6ce824a8957366412342998b220a642558d9709a6369a255c4ab1b6916466c0858f9ada16366ab858b9a86162669885879a3612b6683828584da33d213ccc9b041509b625184ad050a09e465e8c9904d912b66728ce68947320c24bcc5718d906665f58198854b2fa40cc425d854a097424b8f8284bb09747c542a5854a128c24b8f80894709747c441ad835a3d0c2518f3a835b06b47a64495892a3d042518f38892b06b47a5447f88fe3cfc2518f3688ff06b47a442a38546129476342a386a6) (q (ReplayFast.packedGroup 6 0x21b65248a2c90d726cc4de83f890d322043584867881e2bc2182cadb13760c1242aca830ba916de42c8820837b2a340de45b38b6e16cc6b48d6b1ac22d046aa484f91662892426c31b104a15ec5734827887a2a0c3e545d595ce14045c7850e83d719ac33681ea8ba702ec41142a38546175213ec2a30ba5092e125827c847b08f4692472b83da349a2eac72b0ba90a463958ef6850f0a1c32c82911c311f9e1438e148f8b0a1c709473581d61f9a2d7c5af15c51c4e32d87128013291c004473190ba1cc2391caa30cfa1c8a373c6e715cd108e07884228b2f245c2cb46218f4e18842ce460b8302182a25ccae50ab212e22a4c43d0a910c5618a882685ff114c17f468591de110c47c8734888b3c4478984450f891826227860888eb26e434240a595ca02940588474909715ec21e8a57087508e61638238894b16ac2524849916622c40c8484795c62a0c0bb48459546141a420c44d089e063a41dc7a90a0120ce57383d709fd20b65418ae6904f1134351429f9d460a7a40dc5ef0edd036601b80d890272734541850e902323fc573480f8e120ac2406c6dd06651dd63c087748faf042c08187788cf71c5c33d45cb8fae2b8a2e4c5cb038d0df62e485d286f30de41be8af0901709e414283ad03ba34121e9c3d309c62b82404c99915c1012e02580510465096e03e825a8e5b3a2c1a9c72d1d3e0d4a403c83d0fd520163ff8820900727fc789405f80be0194119405580aa0184119420b8f02082a400c83d105a1ffe3d987b103211fe60b5819487a73a041e98e828fef008c010866e8fe3216456d47ef8d6e049a292ca910a491fae4128b8d10450df6717837d1c611f9e216887f0afd0de671883791c5d1f867178b511c6116362c6829c8fbf215c41447db936e17bc47041b995b626dc27b41b795ba06e458581b68fb320845bd88288faf1c4451a83ca8fa708bc02c823483b335746b941bb807607640dd400990ce00221e3c261078d1f3e020828d01a111ce1c3853d0a65029e23980a708f5184620680b90c211f36571870d07951f2e573855903ee14aa1c6c90f1226064217fc38d05860bfc35147c9957e0644191867310410d0e1a18ada8f8f0b0c19a47c589162bc23e1c29505d91c6e6b4871b1ad50cbe1978b4506591f06016804501a11efe3958ef48f732b740c381b08f472d141e047a182ca1a323ccc62503291e5657284d908e51e3e57284d908f51e362468ae48c13062c30447778cea1dda3c2c14b0a211e0e3da8aa314f91dc63b88ae283632b7426281b08eff1adc00181928eef20d441147718ae62e0c29441b1808206c23b6c03d07a30c0c1e8476b80fe072a3b4c145051a08ba3b3c4190c591d763ae81928ecb1ea441a88228ec30a54117475d86f6106401e832c8eb7210441e80d100791d6601e81928ea7215c2c847519c3638ec703857c8e9f156433e851c8e9b0104264832a8e97034c02a80d483bf21540ef45419a2e34640f381ef03251076368841c80df06c4037854080e308bc03882328e930b1419947478bde09d20acc14302b215823a1cadd0e2228d4296473f838231fa39ec2af0ca91ce61948b4b06611cde29e83bc85db19c41764735834e0652399c57b10511ac657086b10ad11cc632d882a8ca30a943284487832e1b1436181990cb2121c78045c9832e172214ec6c5032e0a72397c6c30d8a065c0cc8659090e3c1a1a9c19706a516ae36185aa894f1964253427d8cb209f2143c659050d16ee32c85ba847b1b0c11e41f18d8607c2136c1990d8609b20f6c6c303d9091e36186590332091a269c6c30332134a238c6c3033211c213dc1990d86196413d8e4a8947066436184a2850b1b0c0cc828484f31b0c0cc827883831b0c0cc81c088631b0c0cc84311abd16c600585b08b4b0a942d241ad854a06b22d4c2a50b51125615284948b470a942d145d58d8a17522e9c6c50ba50a7e0cb829e8547065c75482a28e5b1b14770472b8d8a3b8a394c6610cc60642393c1650ac11c4e41b8712854f0a9c42e81910cd62082392c41100551c8e572872182ce096238fcd7707491c165178a3315e5108e56d80f30bc6108a237cadd08de17443c087048e37203440481948e2b1b742248af08e272174416470f8156064a385cadd0b021c165c1842a86eb38bc1ba8e308e03104401b80d28dff35a41418d6a85b70b6c4ac46fd86ca00f419846fb860e0c340c746f995ce1ed455185148def2af430246f582961c4411b46f3825604a420b46f18f6a216441046ef90ba1de21c7c195110e0e3a2d7c5990b5e0642376cadd0b9e211429646eb9e221adc78946e983321b0c13c84ef07591b9e4e68abb0a1d1b761b0836315e108a64d88990811308a41dc8089079d1b6e0418085079d1b5e06a8b0f01b117762ee85cd038d1b5603e8263046d1b4e020841907851b3641288290cda0c8a360c3270b4e0d1c36046cb8af62082364c57b157a2b9a35fc48f15c916be5718a8310fe0f2a005c6c30b5e1b2468286c70d7e002a364c23d00151b1e0ee8cf08d8b3b5c22b8ed88d8732e40a58cba854b292479e41998332010c15246c19ef6097235fc1f103d91af626b84ba8d7713bc67946b989ae11ca35bca07140a065235acabb139a29f2082c035006103f6082810b09e503ee07e80fb09ed1ace27e810309ed19e65738aa30cf1) (ReplayFast.packedGroup 6 0xaa23b9cd171a3215040d28772933739d43964995950629f2125cd870495260e1d68d4b1ab92036180880c916f0a3c45b465386662c2c198434387020d0a23fc5d70f7e194c23f469990ae1a624c0cf110c1a3c4a3bec77d0e1a14e22fecabd139a17f24bdc877032217ac0e3412f825204ba018c0370061107e149841f116d25e6477858892ef21dc49949358322188631d8620926721742678b8b104924be0d0804995b601242f789bb114115462a889058a6e160a477c57d0b0d23b6208832a918b14ec578483b95ce2a2441d42739ad209cc6b54633957a1ea441144fd95b626ec31f84fc880b38bc3198e3083d3099412f840503d1221e38e82b08c9326ec324461f937a26cc1fa45d18f66187a215cadd0f02174421545199a0a1462312c71d101d187e31e861e8a33128c28c43d5857218941ea463791f618da405c7b10f660f6c3ff842d0ff5165643f89cf0b291fee43f85948d8312543604799957a133a28cc3ad0d760a62114c9bf0a31055e47d82288283055c0a0478b90d21e623b9c78b0f260652374cadb0dd204ec462472b828a221a2cbc87f0b2d13e633e85590a1d108e56d885d0c8509fe6b4827f1ad5107620e84230bc62dd427c45e1909226cc4c845c98bc217240c846e995b626ec2f784f7022601261ed8048821705142b041038206042c3b9464195ce0e1c32046c5834a0652361ca1f14421402024c5ef1376046c024465f8bde110232cc88d0579194647781948b4f10145788333016a100224bc7fd0ff6197c4768194853b169c1a34299925e2414405419992662414497872b053a19640cc86c305323a6a243c92f120a1ba223fc9350ca10a964998905125e1cac2434197926624bc482872b054a1b0c36281970cb2066424b847e8e5f24cc49789050e561cba2c3c9330b0d170649985c086b724cc1ad426d920a09b2269c905125e134a238c905125e11c2251c90509450a16482892f050909e64828278838324140e043ad925e0eb2218c92f120a10c22d8c92f0b61002e497800b1a76354a193c935064d0d1e49a834692eb24cc7274973925e34e24b8c92f1a6d25be4998e5083d30ccc0f480b1078d08a6454822887470e8c27e496d937617ac46e453195ce14c459e84fe92d717a43b7480d880a2032327c7fb0c9d1abe4dd86aa8453266456086670451190e56d865b1376190c357427b882218b2123c92f126624141238587126e09ea360c9350b521b02306c78d034a1ada21fc15f04c210fc306825492d300f406849678bc61e4c4674965829615cc5d1878492b32a0c0418ae092a317bc08d810e929717bc524877289b7136c125494582d21dba4a1c04301a124fe5738a851075225e2838ba5112d24f656d89b70e8d24ee05989398122064a0a0c1410ac124de3f08e1a926b2b947b1855f1ec924ce72289331c8a240c723493395c20e2c72344d19ac61342141c1690abe1a3213fc28304fe064a498c57b104524be69681f91a5d1c7e6aa8d610e3d24b601f832c91a33c1474588d092572174366492990c22092493c03f07a124963b0831a92471efc78448ab914a22ac0c8491f85920e7a30bc1890c2d242e201890a923b15f4489c4f1094d243e2c4858c92170f1c0c98081046d09be6b4826f1ad5242614686d48dc7325c64a86e50dc62bca39fc73f120b314c05d8c5491f3352c6ae88ba91ef1f1471348f58f4a1e9c0c848f3826609d2478c085010615a2474c2b91282252435948e794562e6c51448e382960f2a470c18b031a0aea203c421080e0fe246dc189030e0aea433cae708961f2a202c40510cd036e02280da91b320dc41144439c5e110c71848d7849635cc6c348d39c5e1a1471848d186a63bc2125c72b0495129e39584a684e31cac13845b98e5616e2101c72b0405091e395824684f71cac13d48cf90ba1dca466c41915c1111e1c38409088d1c5e38b82b1029a1dea465c9b7021d036e01d80da9193292451148c58bde1dba407c9d1101d0eee6bb84d109d20eea461c9d108ed1e363c686bf03251dd62f38774898f131c093479b9a2e1e6c68c48c19112257c1ce48bf8bde21740a348bd9c5e23e471848bb9ae60e9245cc4c70a211dfe35f877e8ff304243fc85348c8f191c4328ada916f14ec0df48b5924a248c28846498d161922457c831107e2bca451c5e70f021dca3ccc79915c11dfe3c6877e80db2b9435c84d700da11f2450c63b09ed1e663cc817490d32b844af88688d731ae4572489381ca03a4383871d1125227e57281670f292276132825f15e1226e00b801105751dae572815f0ed51ebe417885110511eb63d687af0321226657284e505c1225e573891b0a2913362668ae3146a2b72395cd95052a364a0f6c72b03da225468641ed83da349244acd171a322cdc68248938b32199232ac3870ca9224621e8a830781223e36f86e10329221e0f9844f0e4d220e55e87d890fb020c146822f045b2ce41164879939a2b8a3d5c63f0d6501e60c7862f00f10b4e16982bc869b1ea43d58ae70ab20e1c2bc834c8e872b7441a874285c32b942ac82e090ef19ac336819090eb27341918a7c8c3f187c27d40ad929e2e744a8405583260f1c040804b80aa017c02580ac90e739e47848e8f053e1efa0eeccf3094a2b746908d2303ba341424d456588261592438c8590cb613f2437c4e31d15)))) (q (q (ReplayFast.packedGroup 6 0xb7a09fcac110922642080c42507f102b64dd8ae5089615e418b80ad072a2b8c51a83250c7e216409f82c700ae083415d81fb02c618240a581010ab22b8c2c187950f1e10f44468785073a258c35b4101820203f429c43b78ffe16da056cae50896165418b8579064a18fc09f81e307ea156c4de80ad08220fec05d88d50409012e03e804a864b165418b8057076e217419243b78af2027c22d8a94864b015c208857903ee2b8c18b813f058e137c2a883b7146a202c1c9839111c20aec30184bb0342052c1928ae5113215644338827014608841128217079608e4390862b139e287416682a110ee209400c883d155a024a405c579027e07dc16e8ae48b2b16542258ae48b2b2b04571892910b223ec25f87b10f662124405859514d124a65608057082207dc2bc83170ce204fc57288990f960b7404d839311c20fbc30186ad042e08941928721155e24a2558c55b07411db63b683c6955f0a5441e80d2955b1bcc06843b7876e0e9c27f4aab8ab2059c12847218ab21c82554c83511ea208a0eccd4903b2092a106c4c50419107e260841e954f129427789dc840b21641024aa5911a253a54cc3810be629944a748c58316063a09fc13f08962b9209fc057062e15e416384df027e0e4c1c888e1097613345718a83139a0f2c0a58602827f0b1c5718a83139a28d41e58ae302962a0c16389cd0ee22a6420883170af22b6c3388abf09be07dc09f86f1118a18bc04d8898918b1004212842115ca12e42ac81670d2a031c242824911892a662088a990af2027c291845b15352a662bc8ae3150627340fb8a35058e0f2c0a58057027e0aec54c4a9b8c5e0fea02bc0570b3d2a6620883fb0c5e026c44c4783939a1e0a54ac62f05812a4e3d4883502dd2a462bd8abd15cd05be4118b7d105105b60b7816d145109c66b9827094ab1f1452a4a8f8db203724fcc65b13f12a3656d885914d10356020841101a923ae71e85c0892f23ac24b479181de04da331c2b90f220ba2189c3130cc52a2e5418ae28cef19dc0dc4a87956620e44144281850209724aac955172a254a23fc5c308fd2a060fc87a90a4d29ee21e8a890a61110656d85ef0c8e110443b4a79834218ba239c1f708e528062628a0094ef17bc08d4a018082280220ec0f10839197642e865c8e57061c3954a7583fe0b72539c06f032509ee185827a94e31e7432787d084ef09dc14b4a6f8be20412081c10303291e2664b888f19291e1e3c3878915e529a656d863f137603ec4bd4a638c822d6c19d4a6196b613fa307c307061a183a05fc0bf15e129662fc82c08ff7273c3fd4731906e1cc252bc1c1093529567138a539c7a23f2528ce6d0b11293e15d826a86770e1c19d49f193e23982525c0410822034a099cc9702663252482c2bb08011c662a789048e0727443d887030e320ac2182cadb0bde21941824a479dce163a4f5cd411a9212a44f54a459cf63a3a114caa70451271e6a08471074a244a30dcaa70c3525ce29e87ca92e3276c4e388ad085923464b1895686ef153c29b852a86e322741bb83708c1f177c307466184aa0e0417e45d18cc2174221cc4391a2d224e4688f188f6f3c443bf8f128d6b2a8c35a466387221a8a2e4c66301c617222dcc0ed0f6e224a143c5b9050d080e10182868b7716e42dd496f840616ea140c327050109de19382768b8325bc2e0496592de399a47ec96f1cc908f611e897283db07b44b942719b1a09c244bcd2312e121d655e887487db0a541f6477d8efa2b723fdc8fd0ff515462a88ae690e3225c573479f90e22b6a39ac0e70e69117622b845c881f132c20746258f3e189249dc96515c5016e2f8805a829f052c0a7423b911a08ea278c0651275129e27884a693ef325c64a89f70cdd290e1c3840d07f51fc63f8882a94833a3c7368e78840307fc10086fa9343268429249fd830606040c7405184a2014412c48f9870e27f2274c4e911f10dc61b883c6947f39b473a4a3d95b62174024487b829608ba20ecadb01e6107210fc387043d15ae43d856a93f31e744fc447f9cf211fa201c4030a7a015251bc3ad095113c626984f1074919762f4876e8bc3266432e85e09463223c36b4a27958216120eec1dd12e124c63998b7d126125d671d8974882b10544144a238cb624ca504c673109127c670789f089d313a46b94a0188220cd24fec40907f9272664b8c95139219ba4fdc79d0b6f21dc2db49f9906e20aa274c4e91aa91f863f084a693ef001444749f582960f2a4e3ca2b138e276a4f9cac1117b22a44ed44bf90b212fa148c2911e111f8627584f08ca338bc71888bd0ca11d464ba87e10ea127c671189ca93df1fc44f6c0bb104127ae1d28d7293d302ec4104249853609224f3cd8b04e12796788878d1e25103e2b7840f116d278e2ef87ca93c3215c3ff87d891db010447649df885a28aa4eecd2112e1276e5138ba3144527662168a2a90f3133443c8a2a8e930d7c3a4485595ce273442a4439887234624e5ce3912e927260d3888e938f0c3c26688ec86e30dc444e49c589360eb24e1c1fb03fa063a4e0cb3904a511fe747837d053e11fa118c231165208ca4dac3ad1a9526be1c0862a923b217440d44eb875a12b21a3c4eb068d161e48e8586935715f44698586935338447114945928a09524d3ce75134b38e44ba8e609347132c578499d8292) (ReplayFast.packedGroup 6 0xcd401e841f0325154e5738ae30b3214040fc8ae509f2059c26f8a35135a1e3c56283390969107e3c689fe85bb0d6c2e14229897a0d8c25a41638ada107a029c05315b5056642c89a680a7014c2258ae480a702b411480df15c607dc335819d08221bf402b84df15ca0c4c0c7816300a6240407580e315061ef443a855b014e17cc2a9405389be15e40ce8ae50626200c25d84bd00ae063c304816308221bf420f871905ba0b842ac855d0f96056412482170de60ccc315842100a61c522a9c3c70e450b7607580e90f6616da114c4df082202b437e805715c6037c57283131386283c114867113660b7454185cd0f6a1ad216ec229015a2b9450780570626270c26f857908221bf406f87190aa606840c586090bc212ec170855d0f960b740ac822107de172a2e6cae505c2156444682d5078e1c8454c862a8b971bcc12d45538af2015c18989c305760b72114c0ad15ca015c18989c309be15e45718a3508221bf413d85cb031612ec1148a83139a1732114c0ad04f62b9402b83131386172c304814b09be15e40c584bb02c606845078ae3146a104437e841f01be1c64538822915c6209c57242298b9a273c50f842d142e177417084b90ab215743e5888d02b2183410b81a50de622e444081950dba216411485b7104a1f543f287e9107e20c42a9879707411b76124862b06661b7402980ae8b9b2b94304814b03422b8c26383cb10fe064425c860d0b9a1e0429c4a7195ca015c05683131386172c304814b03422b8c3368877085a21fc41383ca941f015c18989c30af20b622e5c5790c5e172a4ffc2d50a8d27d6045862a935f07e442e8820935b2b94573889f09ba13e428387bd0b310db61e3836d113907560ea81d2934f1ecc41049578c5e0fda492c60d13fe22bc0844867906a1c4429a48558c4e1f42422c62714e11dee105877a902b035c1ea86ea8edb2a9c39f422d852a08b2394c3c7008e18aa06fc0df157a2b9a06fcadb157a037a359c8611055037e06f844b15c9172e18b8057058114be43f85ca81bf015c20883171522083439484df015a1db41c888e107260aec4e184bb143a283c57188450c0614bc5718ab9156a137c18b80ad1062206440a86fd0d6626b406f84b88d67137c57284b91132156443389ff0c1a223410b82e90d660e744d7452f8dfa14ba422c12702961824572452f95ca18240b1814b0a5e131c084816b0c1a0ae423c847b111a2ac20acc15910470b540c9476d9522078c2ac8ae48e532a441ca81e30ab22b92376c6ed03210cce36e8417066515363fc853e815b0c5c056404b878e012c0c942458482091411a43e589ea2df42794397907a0e5a1e8cae70f6a21121d3c38112ad0e6657281670f1d0e5e3948822815f108422440a3815e028a070c8611189037e501854c815b2b6c57280df08ae02b45738ae31506027c227862f00ae063c20888ff0836038437c850f09f201dc5728457058e1dc4571816709be12bc24e8153072e1c8c31586f510c2011c14a83f70ce20c6a1cbc26304c20f4401e89a7078d038655e8ae681bf02b457388ff15c62acc06f87a90b41037e0568ae715c62a0c5598057058e137c06f80b701c2180c0a5815395c628d44e683ca81c32b9c57188ff0136137440940df815a2b9c5598ae315ca059c16380df0ce226cc2fd80e115ce23fc2af881281c3152434640df81c2037c26f80ad15ce23fc02b8ab315c62a0c54a83e5126a2b9420883fd074e08e41658399072e011c0a9849f10aa1db4315454d93fe22ba2a4cae715c62a0c47f85a1102627343dd87bd153a2a843b8813f13fe0b220a9cae711fe157c40940e189be02b457388ff15662b8c04d84dd1025037e0568ae715c62a0c5598057058e28d406f80b701c202b457388ff09be026c26e881281c3180c4e689f481bf137c0568ae711fe015c5598ae315062a541f2893515ca15742088401013a0e9c11c82cb07320e5c0098077008e137c49a8239059e15341688153015a2b9c1fc86710de22b8c51a820d15ca059c1638ab701be03842a48aad0c5609441308861029e249255bcae715c62a0c572816715861a34124862b158a1db2556cae711fe157c409476d84c609843b643e589be02b457388ff00ae2acc5718a83152a2b940b382c70842109455680bb07ca02dc3788a35156e026c56188030d1a092456286ac956f02b45738ae311fe137c26e8812955b109421089bd09be02b457388ff00ae2acc5718a83152a10441638ab70ae22b1c4468121139a2ab2563c4df015a2b8c57388ff09ba204a55bc9bd015a2b9c5718a8309be24d4572816711fe0b1c51a8ab715c62b9c54188ff0136027426e86e707ed2ade55b888d06720484561868d04922b1425d832d139a200c01e8aad079601dc1e382930de92b1626084bd082e121444e80c703c21442561cae711fe157c4094ab789be02b457388ff09ba204a559c0ad157a2b9a556cae502ce1dc427c868d04921216245848515e12a5657381f90836141c04d84dc934f1e34051c0a30a8d1d861a989a71d1508b6116876094d318bc1fe4935815e028c494481390262b9a2aec55d054206d2494cae502ce11e2462c83d0cb60c6a424c62f08221002405c2b51269200e0c688c48f2f1e5c174471988961c62305c1fb0c1516564018f108aa307f403940ad815a2b6a192c2390596)) (q (ReplayFast.packedGroup 6 0x3a32393caa30e291c8e45387fa8e332b9c530843a8e2b23fc4e689948e030a5418d4487830a1ab2234c73f08d10a66243829915b9157e2af8ae48acb1594163832a8c3b2b8407780f5057223fc2b4460f81ee03d43c48ada87c706442f4861c847b08f468b81ed03e233cc6788b351a310eae1f18ae086670c0c19943a987560ea22aec1670c1d0bce00a82f2850b112c2ae40df850a037a379c81515c11b7605d87f08b93039c2e4425f84be2b92102c20515b50836181820c86770cec57346c194c62b9a35ac30b140119f653a8ae686ef0ddc573466592e62b9a32bc4c510f1147622a81ff0e4d0d2e573834b0a4d1406573851d174214021c1c38315cd0f961f28ada86330c6432b431388a60c4a310ca9113d1174648085d08c27240431041db83b63a02040caa703b9019602f808100c917ee00f801b04b11786012802104b117763d4883702dd175654681908b9b218442c82508b9710f454289590ed116de4e6893e8b5b16b456e44ff83f210f452e84fe8aa7154c57041e983d22b9a28cc1a7076111a628c8468819b033457343a9858e0ea443d83ca8b4f2b8404183bd078201c4055804a8b23217419188828aef3c647a786c08ae32b9423e8b3108f111d642f84748adb2b8c4e684b48abb15e42ac847283b73a0c1e981da8ab715dc21283fe885f2b6c2f4866d085d154e16183bc8a93052c43e41bf8ae206fa2a0c2c3062914c6262832e8a4b20dc47a816e89831304572450f904a2e2c41044db89b62b9a278c1f90f520fc2274ca3500822b7226ec62f0e02063a26dc3d1174a1be2178c7cd05e214a2263cae50bbe130616a8898896b10f429e851c893310f4542853088e3196c46c44699a0a2b7467884ef1389113e57285590f410afe15f82d288931ea42c840df81be092a1bdce8d06a50dce4cc808886e30984131837106e60dec0c94059810201641184431898a006c00e892686d30da444e441f8552164a20bca850b3229f2200c7a903221664384866485d3214442f82e887c70ba448f43bf851a0f1c0258149076902be0578ae680cb2b843d183be80b32b8403287a300b10eee6a4871f1ac60eea02cc06500b20efa1d6c3db12f504d656e80410e9604d206fc73f0b5634344ee8d4b086213a406f43a7889e11343174335946a2892179c41b078e27d2149c9bb0c6a256a132c66b1041097e225879484b315042778adc8453063c20d816504b107a63da851482b707e43d4823081c3265c29240df8e7e16ac68689dd09360eb44f58d4108e20e9426d40c981760c6a063ca471e3502ce30b84c50975011e18b8046815f156417240ad90fe184a023c04715b5014e57385010a1e07e4391404780a62b9c06380e100a62b9c5718a8301be02bc22b80b30baa2b94226844f00ae063c31784110a0207e4287867d02ce09242ae80ad0e46056c128826304ca011c15484b50932105c21084008167014c47f8ae6815f07a41148ae50aba104406380ad09be097c131826504c20f1c15482d5125202cc25a8739082e032405741e995c6014c57389cd00a62b9c06f8ae3150607a4063865b135e143c07087228453104405686fc83d3014c47f8ae6818f031c56d40cd86461402063c0c7095e03320d4c28d1495031e26f80df00a62b8c57388ff15ca059c0f4805315c6037c57281a905aa2b9c54188ff07a2104405686fd078e09ec11484df00ae107c06685710aba059c2348249018e127c06640c7865620345498043018e12240f0804b052a28d429641e988f6157c40941a989be037c0298ae315ce23fc26e8812819b06a44d9833515c6014c5738a8311fe037c1e88ae502ce02b426f841100ae15741d38457089e113441d850f09f2106c0c7862f049208a437e829308221bf403b8ae50aba059c26f842107c601cc03a838105e6104437e82290f1a131c25a81e9055201fc24483b5046e03342d342f38a8e223416a82f3078e064c39181a710c223a2149c293008e18ac128826304ca09841e3886105520b5425a835d0a8e130420b85f109e211221d3cae300a62b9c54188ff01be2b9402b841103520cd426f841f0bf626cc571805315ce2a0c47f80df07a22b940b380ad09be168440987bb0f7a157c26e86fd027e1e3c053888d0a920f1c49083a70c5511264798448898f130420b84c7113a031c0f04293862a21220d4cae300a62b9c54188ff01be0f445728167015a104402b855d0352115c227844d09f2156c20d862f031e092420380470c56098c1328261082e0aa425a41a988222b8c0298ae7150623fc06f83d115ca157402b8167015a137c51a820d083e06a406f805315c62b9c54188ff07a20cd40568421052610845718a3509be2b8c5738a8311fe2b9402b841f0aba10440b38813139a157c26e82490f1e029c16b855300ee02dc392872907ed06a61fc80b7102627342af8a9d15421374124878f05ae154c30181a90296049c37e89248527137c5718ae7150623fc5728057083e157414a8293104a218457388ff15c6204c39182291139156e18a8a9a8aa7200c30184bb029613042428126883f2b9c0fc841b0a0e0b5c26e433595c6014c5738a8311fe037c1e88ae502ce02b426f80bb0cda19c433584070b32104402b855d1076140427c83f907ee07e41918249000221fc3b88553089e063c023862b04c6099413084170552) (q (ReplayFast.packedGroup 6 0x341428748958d1e13aa3feca530ffa24dc7114527866a2b8a252c9b50d7616aa1e1c657065d0c3620683c2845712944ee8897112a126a111c2230456034a183c30f061601cc3648a4913b62b8a039c3070c5e0c3415d86fb040210442938add008201cc03b828d07022b6c42e83a28a4f0c2c29383dd15c5149e100830b15ca156418682bb061e292429343a395b6034c06e865b0db20e8a293c52715c6115c23047e586a61f9474548d193ba1b1c0e0486789d61b1c256444d889a0b5c35c478795ca135c2b846638c6a23421efc9610f0e198a1b7c1ff07bd0db64338adc86d30da41b783c686d30da41b648fd8c721c7a327c55903ee248224bc4970c9d22166aa83a504e3357413841c18382277444b889514ad143e2438d0d112e18646798a5683bb16c40ee406595c22084412850f03f20a54032426d890e09b23fece3f11f91f9e71f89648b8338fc2e045bd8fce16f23eec7e71c511f163e285bc8ea71f14714423d847a353239fc23d1a9d002e11e800a83db07b46a6463983da353a254c1ed00150a6614c84a8895b0a6425645ab8532352a252c73f0949144e39f85aa8383070425243e38a262b9a079c0f101e50bce43b83e28317006c17941438316050a085c18702150fae41b83ea8bcb2a0c2f245c981ca172221dc43b15cd0e8e1d18ada85cb0b94573459d8c721ecc2ce44e783e6139a380c0bb0e011cd608d81028b6f381c040443b957a16da0eec5b30876080a040c0811afe25ba040c08119e607c40f689af03ba1cfa040c08103da16ac0e08c7e8103002c0408d4d0b6635fc4b7416d915a05b2243c1c10b550f7655e89cd08ed05b62f583dc810335fc4b789af13821cfc6a0879d106a16ac040861919e2215c3a98631138a2b9454880bb15ce121c5248411051a010442b8d410f3a20d44928ae115c6021c51a87110c4a2a5c56d87d10bde19ac43b87dd0ffa1dec1ed888502da1cd2243c30b098a2b942258486938b215c17749c39aaa0e9442849c19aaa002c2da83a4935f002c6a785b2840f081c1fc49ad90b227e24d3c00313c9268614a816e8dcb325c3728c949333104418583f88ed3020c29e852383f61da228dc51b0a460fda4cac30b058121be18c818e812302441da458b8b1621ba4bdca8315c515262a48adc8c5b18b456e49758a7a2b8443f8ae292e72184410495b957a2a4a2b0c2c704f5055657388ff15460e0a0a1c14302aa116c2b0494595ba0b142628a728f27244c1d247299cb2162c394475195b617a442e86448bf7345c68c85fb0f2626020b5c751139505360a6816b024d24fe48d8ae6901322a448a838710122642490c53d119b15e422585328afb272c4ba89370af9201e4908ae08aa723342a9454595ca0b5c44c440b897e2b6a147c077035106fe2a2828f081606fa25fc7ff097d12ee18585790975042e22d810a8ccf199c40343f1851a0fc21f4c08307d124a63dd8798914707e405d87988eeb228c5c38774924f02ec410492595ce156454881f706750f7e2ac83de811b02340d740bf829202fa490c4190ff5247e48f883d19e50dae1b58368923f02040e08c7e8d9f17bc36743cf95c22a0c1e748f3939a2b8a236c9cd08c90f3e23683ce91e301042628411061602a2385c3230b09186668284ef117910ee1dd89e68527258c14942e588762d7417245138bee09aa234c469095908d647a861880d3115c2af85130705015621e8a8515062b841e3805500d208d2250c30f099a128451245198a32076a2e7cadd0b9e1c2a305c4550c1516fe29e8ae30e462b822dec5bd0b7e24dc71347478e8e2b6a24dc73f09351b3e4dd86ce91d315bc2ba8af085eb184c1ed82f4917726ec27b424b9176092a46fc167014523662cd83f4917b34344ee48718df61f062088956843f1bec317821e8963115c1fb84b1149228a2358c8ff09f1104e3e0803d0e710e7e1cf84130d61145e2af891b0a2e21c20f3cadd0b5a06bc0f3894a85672b7409a818103060aca45cc62b12890bd64dd82f51015227642e882a83d32b9c55e81e890f721644154879949222f2428cd611aed212621683348f37292440d468f8f361a3a2f2c43d12b20ef22e6ca35145513d656d827509ea0e042e640f395b603cc2f2810d11bd210e1638330907724ec3b88529099a16b2418cab510862682413cabd15cd1e0e55e8782902b04c40684813855e154a303cae70ab20d2a2abca4f15cd139e0b08606849b155c273824c901b2b7451a85cf0a5920162668a350bfd1b161af86c486571334274832a8ff72b84041853d0aa51e8645487a08fe3217420e46458c8a2b6a3e6c7cd15cd1f5622587d4820722fc081467795b621743388676821b046c13a810d03290fae14a883507d6034a137c91304e609ba38dcabf03f21612362c2c50661081656d89bb04091a8642b88048623062418886a088db0b1c13d426f8e36000c1378192817f07dc1da40b1808a02c423680be8d1f1a3c3628258897f2b0425f410195b617bc4dd88650c7e13ca062c301020102fe06280be8f9b27343e647e99492228a3f2c3b10006076a3eac4c506061af23e6ca850a011e8e18580b28f432b04302479795c61c4451a81768d6315a4358808501a518761c0863f04a90836023820d15b90bc6571808501062564478861d05e11e06026862a84a32704128472994a2) (ReplayFast.packedGroup 6 0x2b9430581f703520a3c2ae8a590436073439042238c1607dc530421d907203ec3918adb10b218fc4dd862510ee13da0bfc45308aa2972092c35b0b8903ee07d8293158221e207dc0fb08ae27345708ae50cc903fe57284530a8903ee570840d01ee0a4c50180fb0af611dc0208adb15260e24511893308ca22b445380bb056503ee5018ae1070e103457285590a9a11ca07bca0301ee15ec07d89cf13a225dc56d40fb8526280c07b857b092e2a5c56e8743146a1c4441a833501fe2b6c07d893081ef0a4c11a8293092e2b743a18a3506da03dc09289cf13a22b6c40580ff0ec6276a092c0f7092e2a5c1498add0e8628d4388833501fe03ec56e88350e22088c24b80f708220c0441c8a970ba604941fc40fb91ea21fc1e540f79d2e2b941498a030ab220e41a58e57092e138c54b822309ca3bf456e8a35106a1c440848cf103e23c9455a8abd15723d4407b80fb072239b40bf8457139e274425c84c11c0e16dc56d8c7f0c26202c43b81c10dda066c31c871f18d617dc2c18ee711661a3c4e485ab04f222143e2835b043a35fc40e89eb0c8a1ff4375847e843b0874359872082ff125c55c8ab515ca280c41c8a970446139456e8a3506da20d43888adb088e207c40e86450962188c25c812704d205fc34d44b1903a207c180841115ba20d41fc89bd023609a2223c49710721fba092cadd106a26f4092826881f7280c111844708220fea07bc497152e088c56e8a35106a1c4408480f704d22b7441a879d0dba1d0c4e789d108220c0456d83f90c7e216440589bd01f5125e570829314060d2c2bd8add106a125c3d28adb08ee273c4bb449792622b6a1a5c29314062b941118add146a156424b84b103ee0d2c19a884f11622aa2258ca03070e088c56e8835148602ec3198446892f0e1c55e8ac11486111e57280b90c4615141f1422385262b74111845708ee2b0436488350e22280c572845308aa111c54b872304d220e452e8321033623d409244478526280c570838715ca2b74111845708ee1b245608623146a103422384b084472b7414982231186125c3d383db1525125e56e883502de2b6a111c2930ebe280c572855915ba0f7441c8223092e07e440f881d0a5608743158adb070222ea24bc75f10722a5c56e8711106a21144e88496908b0a4c572875f140620e411187230ab22b741ee81f70f960874315872115b60e0443089bb10ee13da3f7ca9715ba1c4441a849784d22b6c4dd812484472ae455a8a9715ba0f743a18043146a20d438881090f3a1b7407b8269152e1c445098a1b0d02125c3e887cb082218a4111475f85262b9456e83dd15c21992149c2930af2280a149c29315ca112c501462786322ac2149c2930ebe2b92149c2931405049656d86270c6a1f4409283e485272b7441a8adb108a08344dd8613152e2b9426c82e1111a0a4c0fc87a505b2198c1ed8269142e20e446e4293908a2a5c56e8711146a2b9426c84b9106a0b844468adb13760a4c481866302de28741344293821215640fb81e305b205bc4d7829314ce1fba459c881140a1442422ca0315c20e1c572864e8ebf136c50144898abe2a942b840f781ee2112241c489090619ba11acac115ba28d41b687630ebe239c4ed89cf13a222cc504823495632b942ef8545031d2aa65608adb0ce22aa456e4aad81e21462292c7230a4a2a9e45689da891319bc2448132912b22544894a9b9e223c4c06b848f13ed2a6656089e8803f007c3374a9581ca039c4fd452f885a14ba159c8f5099a26841594a939492276a546ca73094d15ce306857294eb35742d58a51136905ae7088e2302d529ce07c84431391099e6b582671ad1110e0128023088503c607780f10ca103e607b80f90ca129c600d801d0885298e70387fc948f16640aa4a0395ce1ea4523446d957a11b2375cf111e261654375869b94061a6a41cc5ef15b50386560883914660382530c411057615342ab4a5d88220aec03947ab8f562b6a528c5e113ed1e4e24d84eb0f251e5e31780748a9b114c22a807289b7136422584da8697115c4e6834a89b7061426d41d580a20752056c42d015901ce039895684d32b8c56e8a350e221e5c2a6400784d2001a527c57d1cc1234668688d0948f2af43e64a378f522b9a4f5cd5513d51cce3d28732945707e44154a2995ce112c2bc8556944b39645294a1f93961f9a507c62f14850ade15b81f70e411ff670787fc93d726d44f54a01936a28da138cd4904e125e64bc858c8ffb1f743fe49e390b2014242ac0b900651f1e4f18ae682472b8409188548813131420487c693ff115c24e84cd08c927e642e8746894b341428784a3094927d647f8a7c8fc335541d287e08fcb1f9477841d9874a07624f5cd5d0b170e9446b45558b160d4a2a7c5550a9e2bc24f4c67112651cde041873684af218442b8256845b20d411649c58046008400d8295106a012a3c0c3ef1d2d018603087808ea7383c3a941bb830a06ea255ce11095526be52f8a6502dd1ca61858411135d162e2c587289383153c29b88cc935f15e44ab47ab90b21eaa300c60115cd0b4e0c782af05a51cd656d85ef0e6a1d1a2ffcadd030a13142ff49659e22280c78944db898a12ea17ccae705f2136a37ccae7122e1be239ec0b70e79146e311851a92c3142428683f4926f08ac30c8cf2924313bc52b84ea8a1f))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c1a94327853e170c140429d92460a7411a85bb064d171648780c68b87248c2dd82268a8b39d414d829f1246101c1268277044e16ec1a987b70a8a1a2210dc00d04350cd6289833507bd1706287848711a106660cc8ef30e5d0d4e78f8352892b3c7c24a42359e3a08d22ddcf1d06a516d670887dc849b3c94126425d9e4a097214cc8eb053116ce2e0829886b70d6c14c45b191d6170a268c5c10b8506060c084d08b5726d4268457d8afa1f9a2d4c9cb1cc504d6162813480e7104403945198a322b9a245c48b15cd132e2658ae68693112c1a4446990ce11a2004c9bf0011062e011818a8b4b0a1c15b45a393ce077415b459794fe2a7453e447f8c2e1f52184cf1d08fd031e77e8ef31e0a3c7c063830885f70bec393433d867a2b8228ac5150321163e41e865b02da1ffc43d44a19526229c250433995720ce2077c7b701de1bca0bacadd15c228d454b817484af095c45c458787b621b2215cae7122e274c1c14209949217bc4dd817911122834355417595c218a4104842b02e915ee3d6867a8ad3381c3fe45658aca15a22bbc8a50b2d0c56161831481f703ec1ef455d8bfe064a2a6cae7139a23fc300433993720ce22a2c3d30e59145638e839a870b2b9c1c285148a0f26044f280f10dfe161a0aacae7150605521c2cba50a0d0c561c28314892f294c3fe844301f21dcc4f540df8a2608ac31c818109a2279c3fe8a53092e037a293c1811ab914963848176894b35746a480fb094914662ef86068a2328fc14d44fb8be219121eacabd12520f543cc41219376245c09044cb8f7a246428a44c38fee070a258cd4119e2070c1d288d6895329c455643d58f7a0f321a7c9111366289c49487bd027d0cf61ea819485671cb419e8ef106123c141a782b314e225e2250ca93115a278224bc44301f21dca133c9e714c6235c133448b9506291a0b5c16b1cc112265248774890b28d4436447f869e0c2223dc65b10ba11ea1b5cf1d06d511ee31a86d10d9d118e6a085fb09d60e94489444d949227344548abb088f28d4516440992a22b6a203cefd0bb50dee396837b07a626ac2c443df8a2624da1b7c73f0e3d0dae14e8576865312841944009954200221b4ca710ec1096e36b825b0eb10cd619a822a86a73c942d14309892a0c221a7c9810a32224a1a5cee70d110c2611a83088693115c293434795ca059c2ac84b9014e24e219ecefd15ca3c7478f8f111e26035c782848f0fc903160628ae28673216c30d43358d8e22f2193c22705010c26113827685a739d407889a481f7070436380fa856f381c3e2412191160482152c2a51e350ace2c78f1a853b1efc2ec429b9cf63a4214cce790b8d0a5e73c8e90852712a42da428b8b6216d2136c4a90b65002e00585b284d316c42d9425d9e9e1692129cf4f053909367a885a4846b3d442d442279ea20a720d6c08509f5065e0cb823d03e2343424d88971a9213444f388f714a639e4747829f0f7e3c246ae88d71c1e388c4e58e611cea3a2c1a98ef11e0a3c7c24a8347001616cc2dd87c506b6170c1be85db035a089c1938f7a844f0974364829683070d240c142238612102210ec95d07bd086e009873c83f722cc57141d7854209320eac9f915b5073e39b8ae0839b0dac1b4418b801a062a0e4c44d15c9050e0fd81428387060414c41bf898606fa085c1fb021506f645685c8830308ac2d5417f891211ea09ac6fb05a5001e0eb828b053604a400340fb84da277207bc83502dd03160628adb0526280c07d80f70af6292429240f79406031407b8ae501f61c8c0ab8adb0c2626b432d813502fe066c111417f8c5220dc54b8a0311ea0644415870910c20ada0bec54d07ee08041354135957a1772062c13515b605f454c80c482fb02ec49940f390c2278a062c17d0526280c07980c516ae0c0420883fd01ee010409a8adb0306273c4e88976818b03ec50180f700820c0418c80ff0bee2b940b385590822139454b840707f20b040bf80c50302113c28e88990982052c1a7833903aa0a6c1968653099a132c16384850a2105f607d8adb026a05f20c1c46506821334196413581e61b2455e8ac1107203ec56d86130602280c20880f706322a5c5728723137615640b380ff02fe29741f185f711321a340d081810a3a240c446833d10ee0eb433184f5020e1adc49d82c70ca503ce07d80f315b60a4c3918613140603dc57281670ab22a5c2088041037a0c3c5cc88ad07b6277c4b888f5085a068446184cd058e268419685ad107604d42b785750306188c317809b03961dac24580b101a2089a0c1c0410b5a292c113413581f60a4c39181bd115a23d456d861307b603dc07989a114062e6446189df099a0c3c20881a1115204d405d8932826b0b040c18134837b0a4c0798a92836f0114183832c82fb0a4c391861301ee1e7454a89ef13f6268421688c308ca133427485ad1496089a079cadb137603ec3098a03043a20e455c8ab50e462a5c5728a4910ba073405c80bb0c46046c0be830f141a22b450d83db11ea068438487170c5e0aec0bc83cb032a0b1c32c80f282fb21744dd84f707021d1c5248ae502ce280c2ac86af0d022234444894d128e04340be82e10396281c0e781c903862aac1b7825303f208042fb8a2b0576118c31882bd052a20bc0de81b7058e1c143c241cd940603dc10e86c91582) (ReplayFast.packedGroup 6 0x96402280f90f8a395c4f287fd0d2206bc2718276855b2b6c336866b011e03dc47a8ae3152e14ba056cadb0cda19ac0478add01ee23d456e8ae3152e1d0c51a80ad06d90a0652485ef05e903f656d80bb032a0384208808f157a07ac1c483fd137a02ec42e8abd0f5220a44ad8add00820a5404383eb11fe07ac3358ae312b62b740208a89157a1ea4062885d149222fc4a5897107722b8455e865713ea03f42b24277824a29141be829f03ff175c491824d0b76048a0f7c2dd0c960df413385d70a96093414f85c3020d06560ca81ef032a031457280e1061610440478579089615641ff83f7150226f405c8adb10ba1e6449983e314322884000840915c607240b4865d101e202a0f7cae70f521e6456d419581c20c2c20880bb07ee023c2bc8ae70f522a442a68ae28247089c083c27715220a0207cc0c51a0a33cc63f8a570a1e35fc17f40e181c22b0443c8ae281c32b940708ae70ab2112c2bc81e281c32b8c083808f01f22afc4e68a49115228b451787a90f5e03844838a8908ea165c2b083aa820f2b8c0478add157e03e43b2867308921ea43d78777120e1ea455f841715ba1c442cc885f106a2a242bb89b10b2e15ec200875706da160451c8a3b07560bdc17482c91102048c0ca846b020d03e607c8ae50b6503e6560887915c5023e04781ef06022b8420c82ad00822b8c56d80f915ca0b8c0ff8a91126602ec335866d07fa10b40c142ff9aaa1202171c301083201045718adb10ba1ea455e89cd13da060c1fe42ad83de023c56d8add12b62b8457281ff15222b8c56e80f90e86010c0f7808f06022b6c4ad8ae715c2106407b89330f4a02ec43b88f9139e060a0ffcae705fe0c0420c83fb04361f0405c81ff0a3107be57180f9158221e207cc08f15ca2b842a0830303de03e41718a9113d22b6a0f7cadb03de2b9c39485790cf907be42e834d157a07bc2248add00820ab43b342e395ca2b9c225855903c503e65708abf0f522b9457187cd0c9d023e57080c515ca023c5488abd15822b9c5718adb1376036c17180f9060d0b8e56d89bb018a21745718a49083219541ae80bb0c460b0c51e873509320cac29240f98402115430340db95b6292450d89d1139e21dc2b1408f9c0e023c171851b15ba010467980c515c62a4c45388ad11ea0c3c43c8e971dce292477e8e1b15c2106472c8d051afe2b6c63f844112661c4c45f89a114ae355405d866b18d611a43a589d90496133434880f9065e036c4f2451b95c629245728ae10b9a115c33242e395ca023c573844b0ab215e40f142ad898a0cbc56e804110ba10640b789ed13420ab43a580db0c2e2512047cae3150a1ea45728ae10832273450183890e9e16cc43c846d099a0cac27482c505860d7404780bb099e2b6a047c57515c20cbc57183dd15ba106457288790a3623e405a828d15b60dfc0f784350e96036c17181930476023a1aec419018a19541ae89568b672b8c501864e86bb02ec0d08a3c804f009c1ae441d95b6178c20e86450dc203522c5c5ef1195158e56d885d081103f615c894901f904762f78a4911520474465444394920d5c1a8864d123905d62f784430c91047e3538174823b2b6c2f7856912fa047a08cc11d02321f42269cadb0db207520d7cc7f15b635544d28a8d149d023e572815f0ed6072c04781ae88c31fe408481a50c1a1182261c78d08c32b94346878702be208a221c8650fea1dba21ccadd19e224820e1c8d70986070c46b4327936218da184c1fb04150b4e6aa85dd0b15070e30d843903850a7622b846115c5041e0838562852f2604184426f9cae1ff409b835b053904de72b87fd0d22395c570854b052e0b4c09b418194ae186a07ccd0514ae143c314818113ce1d4c315896f0f8a176453987531a0a1ff42ec85b3088603e41be87730bae134c126826f064d149e1ef8d050946149a240c5fb049506062d581810bc219fc4fb44398c1e10e2099c66f090204ca293c5270d76260a2fdc4690cfe260a2b4cadb136e29da275c7fd08e3152c14f89230bb6093413b82270b760d4c2fd86890e5a13ac23843698d2215a42a583688af715ec0c8426f934a09bc1bd45dd8a1e341456e8cf109de295c4c143b189460ec2234cc7f038229d456d43b198fe2b6c2758a5108d10ace1d882b288e3244c2ee433587b617f213fc44301f209fc44a416b9422102207ace5702d639d407a41ef8f5211c201fcadd007e07bc0d9400b866a002a315c73f00150cd619a873e8c53170439f461b9402162a13fc44314e209fa14dce5702d639d414d80f50521174e2a5851109c6174a148c29f052103d672b80f48ad72b844af856a8527355414983a4868b207c3d2834485472b6c4dd873485230a8c14844d19c36134470386908afb386c4d4857c86f712ac52740f58c3603d41bd416b9c3605aa30dce5715c21cb43c8837b9c360dea137c44301f209ba300ca49117d17de70384aa81bf0b7406f837d0a960a7c49185db049a09dc11385bb06a617ec34484a70e5a17762558a4f1ce90da614f89230bb6093413b82270b760d4c4c083690d1115f6703857c8bb3287c4d285b30a220a722e9ce59134917261e38371125914562168514892b3c6424a45b39cda16ca2e3cac10ccd14563ff851486971a444d28544853b0df414f829c864f144419342918522176c1268281044e)) (q (ReplayFast.packedGroup 6 0x9d4021869704862b9c2bc840d0a7a17d4419424391f62b820dcc28d15ce15e456d853d0c8206e4121845904ea20cc30b862f14dd09de1b980dc820b062405c8104837307dc1468579081a190429e81b904860f5a138c0dd0db2034a019c0b9006509be20681b9817200d41468083151e1842029c05303ee2b9c38d8ada80a72b8c0298ae50362136c2268ae683630a340c281b9029206c20dcc8f10ab9014e5728adb04de0c7c2fc85f10ce2059c062801b00460a34010804b087a098c26d8ae712222afc479805309f2218430e81b884df09c4062828d0daa05145148abf1222006c0118021009610f41374271818a0a3436a81451452059c571801b00460084025818f108209c43ca809b04f509c6488843d0abe1414373426f816e01d415d88f307a213e40c542518392063a127c01b0042008c025424395ce01dc1c980b70aa208cc12182e482fb28d40be402d805a011406e424b95c605f4236423595c20aac40341cf8d8a0b141af832881972b842a1823301960f02055c0ab039d08ae53f8ae6843b10440c786fb006e02a210cc8ff0c91082607a808684031564225889b057e23341e3821912d107fe3b787791416211c105405f878200ac02f870e83f731fc1d841ef95b629242f782fd09e61b5c36f8102838f18fc33587b30ba206b40694183872a23ec1fd40919a0a33cc52b850f1a820e9404840cf96b6033c22e837f086e117a07bcae50ab2029c07b417f870218fc2ac825082670e946aa8d41090e07b44e18182811f33c4572808f095a1364099817e83870eec2d141bd95ce2a0c19a85fd0f7a243436141af849e11e20cac2950fbd01be2668a3509d201ba0c0c1c11a0a13bc0c0418d852a0bba0c1c1c104e1047e34b811e82fb2b7414684cd09d216b20bacabd0b4104f614a802a80670c7c0c6803281fb08ac32589831a8203f424d413981aa1d2c2764137957a208208fc03b102904663ec89ef0da503f60628d04812333cc0e18adc811b133427480a908ee1b5c1968add0b5a0524276406f95ba0cb4154814900de023411b4027808a009a03fc07f012103e6570840d039d021e491808681ef0f1c30e40df86ce287a05ac3670b61023e6828438810f08d434480b4803b023c00e8ae7123610ec571401f94921c8c220401d811e0e1c1ca801d15c62b6c511811f0e610076571808f070e2b8454b80f7157a2d5c572839107260074635808708fe15640628adb15323a5c63f850f0c26138c72b8e6d0b6e381c6828d7f14921c8c2208d5506de279c3e280df018a21744a58041153200741808411146a1c443a2801f075a29e41fc40df99e603e43fe87530a960a7c77382dd1dfa2b940628d051afe0df406f8a9b03fd03de5728559011e2d5c00e808715b6031449984110602010454c80bb07f2110c1a089ff0659036e1808411079605dc29f82c70dfa1182043cae3011e0e1c5708adb018a292445f839515ba21743f4864913762474572855915322d5c00e830108221d0c54b8a350e22010c00f83f90176188c39a81fb0505007e00e80c508860d0422b8843079500760ba80c5011e007456d8a490cbe03f200ec13718d63bf407b8ae3011e2b6c73680c515320e1c72b8ae109c6381c2db8d7f18fe143c682836f13ce1f1416e808716ae3bf474b801f003a2b6c4dd80db0e462a5c70d8c7f0a1e34141b789e711ee35542f78a49117e247442e8ee702fa08241be881f103221dc3c481390946149c08c8497049619441a540f79c0e16dc6bf80c518fe143c682836f13ce1f146358087011e2b6c54c838715c239b42088e970bde292445f891d10ba007c00e80411c3624cc05d866d05ea06843d2813d060e03dc4d0841508ca03e43a584cd065a011477389e504dd05d60478ae7123610ec571413795b6217452487310cb61ba2043c08f018a2b6c1c38ae1072a104442e894b003a010452487a9157a195c3cc8a8708ea2a243d789a113da07ac10e808707121592091c23d1aaa0dbc2d181ee823f2b843918a97018a29243d287a7103a207c47a83db037a17b40e381470d4e1e2a07ecadb070e2b84323866d0501007e00f8ae7011e246c21d8ae2816b1254091401f803e00742628041018a023c07e841116ae0e4446d88f104f60c2c1968adb10ba047c572844b098a12ec26a80b506fe10d41678238823f266405d892f0c5d03f654c8ada803f0e1c047401d9dce031456d8a991d2e023c56e895b15ce0e1c57084e31cae39b470385b71afe341467881f109de22f439f839515c6292405685ab13ce1f1416e837d01fa31ac42e87e9117e3bf45ab8e1b02ea35544f58691026e0a7c491840718fe06bc73a82b3052e129c00e801e81fb1d0c56e8835023d038643b8ada815b33c4682849a811f02b45738abd0f52023c2a68ae2815b2b9406280e10822023c2ac80ad01fa2a4455e818307ee0ffc3118adb137a29ec221817c81fb02b407e417d95b6217452485ef0ac61cd45068a1b02f103f64998ada815b2b940708411017603f40568a9102f9060e100830708aa09aa056cadb055a02b402080fd0cda19ac05d8efd032a03842088e97011e2b8c773842d07120fdc1fe81830cda19ac2168cf30082031432d8c6b07be217405d85b71c0e34146bf8e1b14920f344b88465068a189439984cd082a26841b783eb01520cb43a589e70772) (q (ReplayFast.packedGroup 6 0xfc1d7885d146a2a0c0138003034a1044131807d02c6012c14a89c50dea14dc2868961079605dc2ad8421058e158410583330a7204a44a1404b803a10440138ae300661564225857901920fec0d4850d03c2036a001cae3007e00cc18b804710ba1044571844b146a156400182c710fe1bf426181270e0e21dc18d873b1295000e2088033075e2174571844b146a2a0c47f84d70ab21dc40ae84c3000600f415c82f100961dfc31a895514ca297c4d789ed155d00fe4ea803e80971564227847d111a0b5c1d0862f027a26ba01fc03f13a621da013cadb0096009c22585790ab214cc0298add00660a14570804715c62a0c47f8a35062e2afc03584d70b0a0bb401f80d514ca1ef430f868b01ce17a42f1870b0b5e25d4386838f0ee1039e42e843301ee05a409d86ee804f014c56e8033050a2b8447f857915c628d418b8abf00d6135c56d83af0b0a00fc3e18a65007a10440018ae31506187c37e82c705e2057439280d105720f9c16d80268097014c56e8033050a2b8447f8ae3146a0c5c55f806b07b20fbc56d83af007e1f0c02580030dfa00ac16382f08097007455f803315b614343e184d70ab2112c073804b00fe1a32025c0a70095039e0298add00660a14570804702d204fa01fca6714da133a019c033007e2b6c2f7885d01760a1457089bb12f62b8c08d8275139a29240b58179020500fe0fb80e7006615e456d85ef003a0c2c20883f70a1a00fc0738033050a2b842718adb1cda00746a08e0718fe143c2f7885d1cae0e9474b8d7f1a0a386c27783af0c2a31ac23a8a49119e18043f4812103be08646aa8efd153a26bc325883f0e82235c20286e319e2271c07a8199054a3b9c0cb403f95ba23c426288db1492233c01f83be826321dc450819081cf014c56e844d15c500ce073814103ee059c26c8559089615e41428ae111fe00cc00a80010022005c18e889b057a12cc4bd88d9111a2b8c4de84db0822265456e80bb15b604c45328798826321d44a785eb02da187427a8213040204c407b40338066136c56e8ae3149217f2019c28515c205040fb816709b21564225857904f6104456e8143157a22b44538ae306460bec1cc80a701820b7c0a880330342003c3048397028e098c1a3820f042a104a0a3c22915b621dc4b94033818a07dc39482bb0a1a00cc03f83c7029e0ed20a1c00d002602dc4ca41418ab2112c2bc847309b21564225889f126a026c192823a82432b6c0908440827f2b6c2f786ef10ba2afc33884510ad20bb4536813b8e7607fa096c05315b9042e44d87fa81cf2b8c0718053089a2b72071cae501c62b9c2bc844b0ab2078a071c05315ba2b9c1c38ae1008e26c41c883ef07b224540358ae5089613645608809115204b457380e702160aec071412d82ce07dc2ac87cb05c2029c060888d05be0b2c11c812d0ab207dc0a1860904420894209825b00c2064a096ca290b3e00dc56d85f10dae1ce433188e500c21a12087c1590ba9042e0cd840a81c722a40d080e3097e2b6a071c0e30ba9039e573838715c21c8c571407b86462b9a035c98f00d6014c56e898d1492111c571406b8ce619d42168ae280a7014c0358ae7139a2b8a029c01d11e2042c2088431021e07e40358ae70f6a0efc21e8ae50e560f1c3dd827b058e2afc0298adb10ba19c4073867707020c2c27c825502d2057c0c9807d12122b8c471812d0312209403d862f1416000432e87c8825b13140858ae5025a01ac573810f0f6a07e433b8381082210c447883c704aa057c146830b00820cb456d885d0ce21af41f9884d02721aa41a7407b803a0a34262841100820cb4478813901ba1aa434f83cf00f60452096c8f1021610442188ae500d62b9c08787b503f219dc1c083c704aa057c0c9807d051a010456d885d0ce20e9c138893c821f01ac5738abf0b0a2b6a086c28d029213c4213887c82172b6c42e86711492042c5248adb00a617bc42e8146821722a456d85ef136e1f6c46e8171021903563dd84ce80d7014c56d885d0ce219dc03585690c7629242f789b710ba19c4087881b131622ac09d882080d72b8c035843d003a03543b48ae10ac2116c0a28187037207e414680e7061604b400e806b0a7603543b48ae10216068433b81b902262b6c33880e706162dd4120823f036a07342c9813e825b08dc0a08909083e1b6a035c0d508b600743b4810b028a06e40fc828d0a461f4c1da806b025a0914295412d810a2b84073830b083e0f3a06ac1b903f215e406a80b701720fbc1eb812d0372035405c81f90486158456d86770372035405b80b9163a0fbc317863f00a600042bc83d709fe07e442e86710702141453683230ea217a413d88f10862026c1e3825504ae05a45268a0b0fae15c43068528848728a4572412d8d2a2b9206ac1b903f22b6c33b8b75003a0a342bc885d0ce2039c185827b11e21314208804102c610741638431065a100c1b0836315c202fc21e8537073e035415c81a7032604b4094827515e217c42128105120902fe1e3828d017e012a0dcca2715b5045613d88f1098a0104161832f0836063c02281451215035613d804104ee0352073c0e715b6261c4c484ce81cf2b6c42e898912fe245418581f91222007407381a1037223ec57040e7871a19dc08a891103f22b6c42e8987130a26244bf891501ce066c2f482f3104a) (ReplayFast.packedGroup 6 0x352083c0bb0c8d02ce67881808143175c0f385bb0007000c0834099872a24fa02ec05d01322b74023801f15c50176570838707160bac107867903d2017457140998166115c09e89030166028404c839308fe2b9204cc457013207a209ecae1070e0e2c04c81e8816702cc0298adb0c7e2b8c09e838707160abc0ae8178827b2b8409e8219033a050c4dd842f0915086618584c50c2e1af4572413d92060e4409e81788167014c208830b001a004408280b901660d541fc410d821a07a2001c2530006089a014c003005101ae001806a815702ac573406d80da2b9a071c00301c5021e0018086804f009c573418d831a2b9a10ac56d15cd083e5518ae6826f04dc573417582ea2b9a091c0030245082600184ea8403000c23841ff80060da20f7c003053507ae001829083cf000c12641e3800615120efc3d515cd07362268ae68013002457341b9957a2b9a0dbc46d15cd06d600187c683630f7457341ad92522b9a0d3c8a315cd06664798ae6832f000c492406980d22b9a0c4c51715cd061e001855682f31e0c57341718bca2b9a0b6c0030c0d05ae001871882c71c04573415d8b962b9a0adc92b15cd054e2788ae682a31644573414f82b62b9a057c003015d051e47f8ae682832314573413f80060cea09eca8b15cd04ee00186648273000c320412191222b9a08ec88315cd04662dc8ae6821b07ac573410b80061f2a081c6f115cd03e63668ae681ef1bdc57340f580060cfa078c00304d5036e00181e2818f0ebc57340c186362b9a056c0030b0502665518ae6812f275c5734093922e2b9a047cba115cd02163de8ae680c32734573405d974a2b9a02dca8515cd01463dd8ae680532b9c572844b00a2136c2bc86c1098a10441858041065a23c413d826b0e560e4415d862f062200a400880b9062208e402d805d05a10146573801d1a82381c2bc8d7f00c2021404c8ae508961b041bb82d904d61f2c1c88ae31dce10f456d80511d2e038c42e811c80a339b4271808119e207c40f689c313ce0adc72b82dd1aaa31fc0e0864b04ce152c13e83a511ae2b9c77e8add02c60a7c49185db00a234140568a5714e203c413f80da80a32b6c5738ae50ab2112c13582d91aaa386c0b3839904be1364124888d0182198c1738097011e0a8455580510125023e77e8923074a33c463f81c10c96235c3488adb15ce2b942ac844b05b2138c7368379134a035404380c71e26035c3db858d091e281400d80f30b1203dc321850718d6023a056ce57074a355467881f115ba386c30c84ef0c9602b446b87e111de03d42e2409995ce15e457086c115c90216573857900c20c2c572844b0d820ddc57082d904d61f2c2ac83910206136404c81670732097c05380c1097a223416f839d092603e43d5808515b5040e5738ae50af21b045708ae3003d03e64b18ae305721adc0d3849080d70ce403580e311f62b0445484890d32264442b8327132e264c4108a9f066e1f8c10840db9302082204cc44b0af2238435640898f6606b41f6887a810b19b43358add0b7e2b8c43b87ff085a1c741cd406193762b6a022c51311fa270c1ef81ed018a3502001c003157a011453687bb0f7a0f6c302405980fa018406e4045803a040c06d800308222af457189cd008a10f4541895915c2042c1c383dd15ba01042078523071229240fb87c1078608cc2ba8370808b000c571804507ba2b72022c003008a020c042805901322af457189cd14fa2a8c07c8ae507ba043404481f700062af405d824b0be60854390408995b62af44e68a7d000601f44e6810308222af423289af065602343548088821b000c55e89cd14fa03e40208a4908ca195c5178a330aca01042088abd05d2257c4a4894113da07ba065c1390292079a05fc4e70c4d0116022800315c627342088abd01f20cac232404580062af457189cd03ee040c20882c70196226c2868393045e052c0a983cb15ba1334274852301f20cb4317821d01ba011405f40cb8132000c06d8abd15c6273453e855f0196142420880f915b60fdc05d879881f30c3c54940cb858e07dc57189cd0206036c208822f0466052c0a983cb15ba1334274840f0a460c1c05485c90aea14cc04f87c080b3026455e8ae3139a07dc081841115c2109c1c38083078203e408683a915ba133402c409991fe2b840868add0ed20c1c47f8ae10106036c1ca84110a7a0f040818a5b14d603e40868add0082042c3b4862f01ba018c05e82c507ee147c11880cb075201c404c88e9099a1d72086cae300060f72081c10300060f74571410395ba0a32073c797031d036e5718003157621e206ace6d09c6266a055c08302190166041853d051a01c429180ab0aa6016402081930c5e06dc06e40c98822096a055c0ab078101b63da8aa3157a1c5408c8ae08007000c572405f95b6217439a404b80e2017a01fc1b115b900ce3b68d051afe186c24d40278f6a215c410400383ee15642258579019200cc18b84d7089615e40018add004e004c00b80b2804f00cc2bc8027062e00fc1fa842500062b7456d8abd09ae1564225804b0822050c3d184c50082265400082d7116e0cb405d89c110ba24ac3c3806d055202c4410807d0f9e0c8c34b875081932b84239404b862e135c0068011016500fe0018add006615e418b84d70896226c1c980b280072b8c019831715b6)))) (q (q (ReplayFast.packedGroup 6 0x2b8c0d2855903ee098c084806b15ba20f45718a35034a005c07280ed13a21ec438382b1024e14b43fc87ed0fe61fd40b9817b0d0605dc4a988010132212a084c5c7002604240f0843d02522b8c3918016825306440cd85cf0bbe0b64434820a821301ac56e883d15c628d400b880d0a5a042429a842d056a0644353869d029a15ac19e41259aaa067434340e19dce39b41e9806b19e207c40e0863904da080c2de82dd06fa2b8c56e81a50036005c3fe854b03c60a7c49180a11e223c4c06b8981140a19444d286911c361c8c42b813b1492179c3bd841106021c74070813e821f3b9c72b8e6d07a601ac67881f1038218e413682030b7a0b741be8ae315ba1fdc00d8e07003a1ff46a0854b04020a7c13c892318d6028441e846f130100ce277803281e711dc0ac88c3142a21dc08740d38176196c0d440c390b2005c391887709f901ae0358ada816319a43e7409b9dfa07aa035c14f003a0a3403e8411008205440fb853712120514061865b016210440a88ae51dfa053c00e8537018607dc4848145060e14f472b828d1afe15641318d4118fe121c0f6807d0082381c73683d30722114c06d8a9100d603741f98e9701a62b940a884530822053c00e85370186196c0fb890900362b8c21e82c7013624ec092801d02a207dc4848ae5029e10f4163893b0136156422984110a6e030c5718a4d02522814503846701e6190a094c3b3039605a448e41258ae21fc430640d391da0c4c0d581a319e6345c4dd8157038204cc07181c3024a298c0f787e114ae34140b38660816318bc06e89bb09a501ae00e839115ca156422980db0aea07dc4848145060e103c0208021025204ac09e806b01621d32061c01d03ee24240a2830715ca1564207828d00fa010401085f501a6034426e8623025204ac1c880db027a15d43a684c90163026c19680b1018615c20a8cae3002e2044413806102ea014404283db1191053e00e828d00fa005c571826302a220440a7817482af0a3403e84110082216431f8107074505460fb824e8273138c52041258ffa049208bce6d0271027e4808d4101c6167456d405983ee06d41c9816a805b0314146817d0292051420884e903ee027c317802d03260efc2818058805b0a34402802d00ee27f2089c117022613da09fc107040d04f6474854f01b504ee560887881fb13bc6aa8d7f11ae03f2005c0c51a0a002a098c13115b504e62d8829909c62892096ce591cda0d6a078ccf10935038e6aa81d8802f005c57140af83e603c200bc0af002e06c456e40cf904e009a057c0cf015e2b82067c01715ba2b8405ec47715ca115c09d40af832e2b92052c8730141005e570801715c6018405280bb03be2b6a052cae30da6209c54988ad114e054456d406b8992268a00bc06b003a2b843b48017014a2a4400e8ae10ed2005c29e828d010610640208ac1141e0e1c317813f02720f0421480dd017a033a052ca9103fa2b0410f406b802e2b84571805f95b600743b4828d0106106402083870c5e21e454986d304e20c3c32d81d5137a29a2029c05f015a007456088a900a62b840528ae480a7014c56e80ad00be2b6c0578457078e07dc572855902162b8c21e8ba301c602b45728ae30ab2014c56e8adb136e07dc56085ef10f201ac21f40e38326069403e812d01c629244f9412d95c622a45608a490bde21743e1891d0b16233c37a816906121a32029cac100a621e457140af91522b0452487a115c6111c09640a583ee14f41c383bf015e0d2456e40a381460294329405f827a292400280ad1362038c02f413d958221e457140fb95ca156427288de81e3204c20d40ef95ba0a340a287b8815b2b8c56080ad039a2b8a056cadd00a621e2001cae5018a07dc2ac80ad0a76000c26081670d1a22641a881d70906079c21e8ee715c605b472b82d901e23bf46aa8d41074a0a2c2718e6d072602fc6bf8cf103e207b44e189e7050e31fc0e0864b11ae16f416e80ef158221e2077ce9706fa03ec635818110d203bc0508923053e298c2a540fb9cda138c0628d4103e207b44e18d55074a0a2c4f382870382192c46b85bd05ba3b9c1be8ae304f2381c104400383ce03145728ae31afe07dc16c8559015a10f4773816d1cae059c77e8d551a820e9414584e31cda31fc24381ed1386279c2d282dd00062b6c4dd8c7f1cae138c73681570cb606044348e9706fa03bc0508923053e152c53188d70c96070448f8cf3146a11ec211820b03aa1c343498754800708642a5800315c60a7c74b8ac110f1000e491827d18d6350463f8adb15c635fc70d8ee71cae0e946aa80a10bb63c4478980d71536000c24780fb06a60dd4325868911ae29244f98e071d2e04f210ccc6b018a350463f848703da270c4f383a51aaa298c10c88d70c1e129210ccc6b018a350463f848703da270c4f38e1b074a355453188d70c9603ec3fb8e0711a62952077cadb01ae25942ca864310a6218c0798af3133e03ba0f3c1f7041a00a20e3c2951139012e02583bc802f004400b82348007000c0f3825c830724040e3407383062042009c013002a0e4c03942158a7a085205ac0b509a107a6225829c835f15643588ae6820b0c7c082419d818a0b4a0c0ca33106105e61ca893e82bb2b6c4dd864314620f920acc8c313b61c8c43b815907b50436107810c828706bc23e413d93e2) (q (ReplayFast.packedGroup 6 0x121c00e8d4103da002c6bf801f1386279c14383a5016e02e472b8adb06ce3a5c0298017098e02fc12c8add19e2138c7368003012a15d407e8c6b008a16f413c82dd0fc216d42fb8a53134a04e4018401f820e004e5718e5700262a440088301082200a40708b5707fa26f456d8e07006a18fc00f865b0f3e1a5c3f5401f8052005c00f801115ca00b456e83190c160a3c558403580220c04208802901c22d5c1fe8efd15ca10842b78575003a350463f8adb1afe0174071850f038203fc678803519e5017600e8ee70052038474b801709c639b40408d7f18fe121c6a081ed1386279c3e282dd06fa2b6c3fe8139053e248c0508f111e26035c2228a05091a1afc144812f10ba190c064402d805200b201ac3190c160254147818e8063035404d40139cae381c040802901c2004420883fb07260c041fc801709c639b463f8487003a35040f683671d2e35fc1ac834100622b9400e81f700220c0401480e108220fec56d801707f20d5c1a0801310ba2b6a009c3510e460e4c01a855902ce2b74009858f05c2151c28585df00fe00dc19886d701f619a4080401380520384008841107f600d456e8a350726005c180807315b617bc524800f0bbe07a40cd88c70166004a018cd050a1e007c1dd80e31aaa2b9477e89e70ea61ff42de83a500be3b9c08b85df06fa080401b803114ae0cb4678819f19e5004e009802901c2004420883fb15ca00d456e830107f20d441ab80170e462b6c435805302621c1c2ac81670a8e1dfc093401380520384008841107f62b9401a8add06020fe41a88357002e1c8c0398adb10d6115c4e8842d0006030c43b863d0b3a230400981430112223c46a8a070e1a22d41ce404580222b94272810b098212e429d8482806b0e441c980110c1621ba009cadb10ee0812005c26900163502008c01315ca0174548800f008a07dc0148ae5002e004c02e8a9105b22b8c08585bf15b6191c0808305137621dc335866d118206843818515030e223c56e8035002101760148ae515c6004c08585bf1492014c00b8a93154e0c3c208805d09421a8402287ff032a2b6c00f83b70cd62744046405d805200745728ae3152610441878a49154e3b9c009810b0b7e14ec2ac8efd03ee35040298adb18fe003c4dd885d0bde121c2ba8131012207b446189df15ba017426684e900d602a42e480a504ae3c4478980d70f6e0e04502811b0176057204dc02901c23a5c04d409195b621740748113054d01ae00e8d7f1a82038c42c828d1522014c0358aa7152612841878411114e31ac1db87ff012203a44e88621011b02344ef406b88ee230c4ed89cf115a0eda016c0170e4603cc56d401395ca1154183801d15ca3b9c57184550c463bf46a0802901c2005c6bf8411005a2a4400983f70582142c0cd8037013e01ac682823d01460074208802901c200b4548801315ca188c22a82c107ee142c5718efd1dce066c01b809f00d6143c63f40a3817a038c00f406b95ca15640fb816700d617e41df81d10145027e678809f038231fa04fc01d1a8233c40f881ed15ba00a400b87231afe02f407185150ffe027c56d8111038e060a05ec02901c23a5c00b84e3001a395c736801d1a8235fc0e182dd06fa0eec4f38e071c36014c05289a703fd0296014801709c639b40068e57003a35040708e971afe070c1dd82dd13ce0df453180a4805b2b94571862308ae00a423b8add0082104423289ff065602a4196802913fe2b6c22b847715ba0104146841110ba032c56d885d0052292422b846508ee2b74250865b0fb200b4374405d99e6070463f402980ba07dc014405d95ca1564225857903ee036c02e8ae5089615e400740b390d6198a043c78d0a51017e00f800e80b307ec48940458176191a00ac0b315b9003e2ac800d15b6003c05d8671002a011456d8ae1133208342214045802a07dc014401598fe121c1498adb001e196c635801d008a35fc4f38287001a2b842718e6d1dce2b8c1d28d410ce23a5c6aa8e571dfa381c00187c51a0a143c16e80e306fa048c1048a9b0945003e56d85ef10ba15640068ae1001e292420881f70216036c571843d02f2000c4dd864505461e6c27b843f000a21a40b4861d0cd2084c12d401188221b5a007cefd18fe121c56d85ef10ba15646aa800d1cae2b846bf80b91c0e00740408d41074a07dc02c80db03da21440c38ae31dce1e0473689e702ca138c4dd87c5023613dc16e817f0c3a0df413182170f6e14742eb81c51a0a143c07187fd0a960a7c49180870142035439580ef06f633c42778792801b2b9407280e1070e2b8c00a800d001e00444388a91017a2b7402f401595c62b9407280f515220424572853d002a06d2084c0bd15ba017a07acae50a7a0162072cae5070e193a05ec197017a2b8a070c13b15c5026602084cd02fa2674196406b88a6177c4fe885480a701ac56e8ae303622b9456d805315222b8c0358add013219ac336842d08ed02660298a9110ba1b2c571806b15ba2a4c46185ef07b60c84089405398fe007404c8d7f00a502660358cf103e2070431c8d41077635fc4f340539dfa014c2ac838701e9014e04c80e101ca3a5c00d805281c309cc0878d551cae381c07040e59d2e2b04571806b15ba19d4339898d109102660358cf1038209cc46b8125002e1fdc035801d096231ac2e88add107a) (ReplayFast.packedGroup 6 0x21da00fcae3005a040c0078083051a02ac04f814900b2085443e40158042008c1e987f700fa00e4013855f15c600b408180d515b6104400a8ae3005a040c007805b01c2036c21e81f9077e013200ac0a10016034c05f81910ea21a5c058400b812e35fc571802d0206003c6a080071a0a08f463f85c10776279c0ee8e070f8a0d9c73683a51dfa2b6c42e8ee715ba33c40788015005e13bc030801f0ea60df43f08c6b1aaa12ac06f8247001616a414f8e7512461cb434480cd0fd2260201ccae3005a040c01c80ed01d6011c1468add146a161a023cae3005a040c007803900b6011c446826300fa1b54119814b087a013413d82c7079628442bf404d95c600b408180eb01da2b7451a8586807310440238ae3005a040c007826300fa0694011802115b6028414a86d50466052c21e809500be205c3a886970cd21f3c068804309d200e429c404795ca0b5c03e8adb10ba07e40fa81f301f2022426e402795c600b4081807d15ca2b6c42e802703f207d40f980f90112025426e8029062a2b82013cae3005a040c007826300fa2b6c42e8027029608dc48480f915ba01140088a350b0d009e003804715b6013c2218adb00fe009c02383e10822098c03e8ae510ba01340038adb10ba05a43cd404d84aa022c026884107da036432d805c809f02b42088ae50602013c1d384af07ed013e056841115c6040c03e81a500462b941808adb10ba1ae43c3816902ca013c572816502d2001c571802d02060c0456d885d124e028c317805500021a8c02f82c712d6282c1e5404f87ee01d424f84b7009e10f4014808d0aa60194031818f0cb60362027c41115c600b4003830115b6013c2748a0b065628d40d982c712ce15ca027c00715c600b456d80390a7e13843064047815a001c571802d02060c0402383f5001e098c03e81a515ca2b6c42e8411133202f405183a70daa08cc35c814b087a05a40b282110c5e00e404e832a808f001c56d885d095e1ae40b4879a80731044571802d06020f2c0bb82c7041618b2017ce6d15c6001c68280b505ba16d472c80d7020d004e01c80130cb60c3200fcadb15c6021403d4013820a09bc27d400f801e007c04a4007815a2b8c009800715ba011c5708083081a2b6c26f8317020600b451a805700ce013c37e803d06ca0b0c1968071093e127410d8603031e052c0d0816100f22b740f2802f0eb614d203cc1d310c204042c34071815a12dc10d880280cf004c0038add09be2b6c0238ae300ae014c0088045146a00b4081858680a700b408180c515c2020c206809502de10f414a822d015e169c4e28071055e02a40c9816100ce029a009c00715ba040c571802d08ed001e003805315c5001e0038ae1008e00fc0038ae115c6004c0148319006a2b9439580790abe00b4049407995ca059c0c5825080a7014c07f84110602026201dc0ad062e020c2068adb051a00ec052800101660abc0c7862f00f229a41e482710cb626f41a140a5802221dc02f8751023e0282003c40d15c60c64003841b058607cc15780a503f2040c0168094800f031404183f101820aa402980ad018a0a341f481bf081a0c5c18c82a906c20d8c003890915e20514157855a8183010418c828d018e2b8c0608041060214c2063c0c7030a088c35a80ef0bfe251415780e6818f2b8c029840d0602026407e407b80f619b40634101808a099205ace6d0169009e0818101004d03d600887d881671cac5724097815a3a5a048c0ed01d6025c1e6401380a203d401480b30122004a087cadd007e01f40d4410d805a1212085c2951049042607a8085110e12d42a4410795ba13bc6a08d7f01e21f8206fc0df0af902ae00180aa81ef000c07b40cf8006033a056c0030159040e0018826812f000c04b41018006043207fc003036d03f600181b6804f000c01340fb800606f207cc003031903d6001820e81e7000c09b40e9800605d2072c003066a2b9a070c0030855036e001838481af000c0aa40d58006132a066c00306d5002600180088197000c0dc40c98006280a063c00305f1030e00186f88183000c0d840bf800606b205ec003034d02ce001819880d3000c03440a98006062202ac00300aa2b9a052c00302e1028e00181628143000c0ad409f8006054a04dc0030199025600185008127000c1c140918006051a047c0030281023600181208113000c08e40858006046203fc003127d01ee001810280e7000c07c406b80061682030c003018d017e001807a80bb000c060405b8006024a02cc003011d014600182ea808b000c042403580062042018c003045500b600180608053000c416401f8006016a009c0030a4100460018050801f000c51b400d899a13a4196400b9cda174c254854a800700340018a91003e004c5728623001d000e0148e5715c635fc00e80e1002231fc2438d4103da007c4e189e70006143c071802d00160a1c2de8d05002602ec56d885d104a3bf46aa8ee706ce3a5c00b8e6d09c60b741be8139053e026c018892301aa31ac05089a5107a17dc6798a5708c500c6773802901c23a5c6bf801d002231fc2438d4103da007c4e189e700160a1c001850f01c616f472b801709c639b416e837d1a0a3bf457283a51aaa2b8c56d8367053e026c49180d50142269406b8a9b00b217da016ce070ff9000e009802915ca188c070801118fe))) (q (ReplayFast.packedGroup 5 0xb408180350e46025404d81f9115a002c4718a0b12da2b6a005c01d000e2b8c2b0828d005a05f40dd8909010d0026571800101d2004407d400795c600a4000cae300062b6c0048ae110ba040c0008083001a00b45248adb10ba040c08080e5034200440058006801b2b740d480d301ea0122005c43d01290026571801715ca13640008ae10106103456d89bb0016003456d885d0206000400b8ae1002600dc56e8009114e0432006c00d10ba040c086810100a600441ed400d95ba043c146804101a6134c06e400b803600b4081801700022b84041840d149200fc223803d155e229c0504009820600045708083081a2abc039400195b62174081801d15b627b40228011001218bc00080b915c2005c05b859b017601740518083081a0eb402186a501a2002c4f68011008a0f6c0868ae28017045456e400993da2b8c0088045002e0f6c572872b021a2b72003c01d011e2b84041841113da05bc1e28295006e02bc157804a800b115c420819b0135000e081800301922b8a001c00700062b6c42e810115c628d401680050022161a002cae3005200b404a400395ba001400184110861001e571802d00062b6c42e8005062e006c570840d0106001c05d80bd124e028c05f804500de161a003cae1010610340018adb10ba00140038ae101061034571802d00062b6c42e866b0cb600ac14680f915ba004451a8586800f03cc085802b00c22b74009803a800b2b8c001830108220d9400680fc80072b8c016810300162b8c0168103001e3504003800500120014571802d0206003c6a0800715b621746bf8015000601b200ac3df01c500260048adc8017005c01a806b008a00441e6400999e200ca002c01515c600b4081800f15ca00145708029006a035c03581af03f20024012826102be072412a800b04f60fc411c8077059a00642b3400b800a2b84571802d020600d40358011008a2b7451a8586801300145708ae3005a040c01a806b00220114208801506020aa40068586800b02b4208801515ca2b8c01681030602001401481af0012040c5718005006a01ac0088045005a007c56e8a350b0d00260c982d50e92073c24f849d006e086c35c81650269001604b8e07010235fc0038d0515c600b4081800f1a8208f401089c313ce1f146aa8c7f002a27941d28adb00123bf442e8ee71cb21ff4096837d000a178400f8add19e2041c0308a3502020dec6358511053e248c06686890aaa091c2f785870c2a1b9407680110142025401888ae800b104400a8ae3005a040c1808adb03b6064c154800511e2073c006804300161df43c4402195c600b4081800f15b6033c02880c30212) (q (ReplayFast.packedGroup 2 0x140008ae3000600d456d885d01d21c8c524801110ee1ba2002c00700022b8c572800d001600d40348005000200d45248008800b00fc065818b0e460012006cae30002002c22b80d6801700040058add149200d4004400b95ca13140008ae3000e040c01681af113e22340b3878f15c6000400380030ac2) (ReplayFast.packedGroup 1 0xa000c4568001000d000e081800301210016001800501ed001e0028103000e026a000c035000100160168ae28007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840008090000800840000000000000000100840200004a0000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840008090000800840000000000000000100840200004a0000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840008090000800840000000000000000100840200004a0000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 55, 58, 77, 86, 91, 100, 170, 175, 187, 204, 207, 215, 230, 235] 0x840008090000800840000000000000000100840200004a0000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

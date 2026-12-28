import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45d89d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a23346588d)) (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3a473867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x104147) (leaf 0xc758723e)) (leaf 0x1de2bc5582f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0x1b21642b849) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x10a131) (leaf 0x2023f470881)) (.fork (leaf 0x19a2744680d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb6d66234)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca1a432825) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2844f88f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd55a3344)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61bc3584b) (leaf 0x13683c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc6b8d3)) (leaf 0x15a2a452825)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1c61cc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1422741081d)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xced96242)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae31c61847)) (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7506a)) (.fork (leaf 0x16228448889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c428831) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbfd782ee)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be3646b857)) (.fork (leaf 0x1ce1a433827) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b124a)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xb215c23817) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14622c41803) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619431823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea1541a815)) (.fork (leaf 0x10f195) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d439855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcad8e240)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4e01c)) (.fork (leaf 0x11318f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x139842))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbbd702de)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd8daa248)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xb215c2a849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x110a1f)) (.fork (leaf 0x19a2444688b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb2d5e2ba)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0xea1b434865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd259d338)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b234464889)) (.fork (leaf 0x1be17c2781f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11620c05803)) (.fork (leaf 0x1a625c49883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc357f2fc)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdf5b724c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xbe1642b853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043c871) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1622bc568ab)) (.fork (leaf 0x16629451883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212423809) (leaf 0x120810)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0xc21642a849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c4f85f)) (.fork (leaf 0xe21bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb8d6a236)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca1b432825) (leaf 0x107607262))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f81f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c5786f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x124818)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15623445883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1d432863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd0d9a244)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2402803004003004)) (.fork (leaf 0x12e25449883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x109145) (leaf 0x11e80c)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e638c69873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdd5b324a)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xae14c23817) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3545a875)) (.fork (leaf 0x18628c41803) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61b43584b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c234466851)) (.fork (leaf 0xe619c31843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee15c1b817)) (.fork (leaf 0x110197) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1cc32855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x121892)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1aa33462845)) (.fork (leaf 0x10615d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x2023846f8a1)) (.fork (leaf 0x108a0f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbdd742e6)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xde1ac2784b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12589a)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x118a2f)) (.fork (leaf 0xc21642b849) (leaf 0x12a824))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023fc778df)) (.fork (leaf 0x15a2744888d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4d62234)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xea1a432845) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd45a1246)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021842e851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12222408809)) (.fork (leaf 0x16a2644a893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc29833) (leaf 0x128649276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11f80e)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844e899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043e879) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da394568a5)) (.fork (leaf 0x14e29451883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xce19431823) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2744c895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc7d8830e)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21e42c857) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e470881)) (.fork (leaf 0x15e2444788b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb7d68236)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ca1d436865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4346)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5789f)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1922a444809) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61ac3184b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae35469893)) (.fork (leaf 0xd219431825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d416825)) (.fork (leaf 0x1b22844c889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x122814)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2102202402803004)) (.fork (leaf 0x1a22c448889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x125643274))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdcdb224a)) (leaf 0x17e2f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe15c29817) (leaf 0x128820))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1b43582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a233464851)) (.fork (leaf 0xd619c31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcbd9031e)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x5602c)) (.fork (leaf 0x11718f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbcd722e2)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd9dac248)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xb215c2a819) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x11a804)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1a432825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39857) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x123816)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d236464889)) (.fork (leaf 0x1021842f821) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14620c11803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea39462865)) (.fork (leaf 0xf61cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc4581300)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ae1642b853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043c841) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21e434865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x15629c51883) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1c61ac32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc9d8c240)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x12b826))) (.fork (.fork (leaf 0x760d419823) (leaf 0x7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1101df)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb9d6c236)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca19422825) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2fc4f897) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x114a27)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd7da8248)) (leaf 0x3643c85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19623c45883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb1d5c2b6)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469853)) (.fork (leaf 0x1ca19431845) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2744a81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xea1942a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd1d9c244)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a625449883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61d439853) (leaf 0x126645274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc2d7e23c)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be35c63857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4c821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e634c59873)) (.fork (leaf 0x10817b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12689c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe15c23817) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15224444809) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61bc35863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcdd94242)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10c15d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x6a054)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11d88a)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xea1cc2a853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdbdb024a)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21842c857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb5d64234)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219422825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd4da2342)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x15222414809)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc658523e)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a433865) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1422744c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043f879) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da334658c5)) (.fork (leaf 0xce19431843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13a2340e80d)) (.fork (leaf 0x1aa25449815) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c71867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0x107147) (leaf 0xc758730c)) (leaf 0x1de2fc5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xf21642b819) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023f460881)) (.fork (leaf 0x19a2b44680d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11b806)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c69853)) (.fork (leaf 0xea1b432845) (leaf 0x106605408))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2844f88f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3345686d)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd5da4246)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19226444809) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61bc3582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728e3)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219431845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22644a889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10314b) (leaf 0xcf597242)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x79072)) (.fork (leaf 0x1a228448889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce19c31827) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdc5b1360)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1ae1642b847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18622c41803) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61bc3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba354668c5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2344668c9)) (.fork (leaf 0xe61ac33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2644b893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcb58f240)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4f01e)) (.fork (leaf 0x11518f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1181df)) (.fork (leaf 0xde1ac2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbc5712e0)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd95ab248)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf21642b855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2744688b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb355f2bc)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1a432845) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d42a835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd2d9e33a)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d234464889)) (.fork (leaf 0x10aa13) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x1a62cc49883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39452865)) (.fork (leaf 0x1e61dc39853) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc3d802fe)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c48821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d85d) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043c861) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235464859)) (.fork (leaf 0xf21a432829) (leaf 0x13583a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1c629451883) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd212423809) (leaf 0x120890)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21642a849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x85)) (.fork (leaf 0x15e27c4780f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb956b236)) (leaf 0x15e2ac4582b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca1d432825) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124898)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x129822))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15623c45883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb155b2b4)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635469893)) (.fork (leaf 0xca18c22825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e88d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd159b244)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x640a813024043084)) (.fork (leaf 0x16625449883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61d439863) (leaf 0x125e44486))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be35c63897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4e821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e638c59873)) (.fork (leaf 0x104a07) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12681c)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ae15c29847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13224444809) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61b43582b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e234466891)) (.fork (leaf 0xe619c31823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4207c0e81b)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc32835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcd593242)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ce324638c3)) (.fork (leaf 0x10815d) (leaf 0x12c828))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x6704e)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c436851) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11d80a)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdb5af24a)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xc21642b819) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc778bf)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb5563234)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ca1d434865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd4da2246)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842c851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2644a893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61ec39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11f88e)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844e899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043e841) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c578a7)) (.fork (leaf 0x15629451883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1b21642b819) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x20238460881)) (.fork (leaf 0x15e27c4888f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb8569236)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xda19422825) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2844f81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ee1dc39837) (leaf 0x140850))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd65a5348)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2582b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xda19431845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda19416825)) (.fork (leaf 0x17a2844e895) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x122894)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b232463889)) (.fork (leaf 0xbe15c2781f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x610a212422843084)) (.fork (leaf 0x340580a012223846010) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61d439853) (leaf 0x125643484))) (.fork (.fork (leaf 0x105145) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844f89d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdcdb2362)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45689d)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61b435863) (leaf 0x114621440))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c234466891)) (.fork (leaf 0xd619c31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13e25c0f817)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x121812)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x5702e)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846f8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbd5732e4)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xee19c2b847)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e434859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10c151) (leaf 0x12581a)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1161bf)) (.fork (leaf 0x1b21642b855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b435865) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb4561234)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca1b434865) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc39837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x123896)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842e859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x18620c21803)) (.fork (leaf 0x13a2644a893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea39452865)) (.fork (leaf 0x1e61ec39863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc4d82302)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c22844f821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21a432849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1662ac51883) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe619431843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x13a2540e815)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a31461845)) (.fork (leaf 0xc21742a81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x760d419813) (leaf 0x87)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1141df)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba56d236)) (leaf 0x1da2f4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1161ef)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd85a9248)) (leaf 0x10f1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc21642b855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x118629450))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb255d2b8)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xde19c17827)) (.fork (leaf 0x17a2744681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd1d9c336)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16625c49883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf61dc39853) (leaf 0x126645488))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10a17b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdedb624c)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee17c2b817) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19224444809) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3182b) (leaf 0x115623444))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233448851)) (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xce595242)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x73066)) (.fork (leaf 0x1a224446889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbf57723a)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x1ce1a433847) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb035e)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a631461883)) (.fork (leaf 0xf21642b849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1da1b435865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xb6565234)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2844f897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd55a3246)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da344668cb)) (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x19222424809)) (.fork (leaf 0x1aa2744a893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xc6d8623e)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x294449786b2867f11fc297408189a2136404084f903690cf652b818f0a9a07e219dc1bd0f8a1c5c3894337941627c219aca570e4e1e1a193c24305f90c8e21a843103690c7e39b830a8417082c52b431b940a2704519431992ca259c0d942658bce09940e882f2862f12042c643158d6e2942188c8f906210c4e16688d3062323f40db430f8d762942185c72712ce1c4a182ca570f222c1c3c54303826204cc0da42e99432282c2c442df8b8a160216cc58105a70f9c1f281b085a30a7c558829a859b2974467819f11a50af67868f1c83ff07fc6ae42bb83fe356a159c1ff1ab10ac60ff8d56852f07fc6aa41dd83ba319a148c1dd18c90a360ee8c62850b0774630428383ba317a0c9c19318b109be0c98c5684db064c62a426b8326314a134c19318a107960f28c3684b3079461a425783ca30ca12ac1e51861094e0f28c2e8483002c61341f383e62f4a11fc1f317a108f60f98bce847707cc5e6423983ce2f12086c10d175d08de0868bac83db07b45ce423583da2e6a0f7c1ef171d078e0f78b8c83bf2dfc0ef81e316e108ce0ef8b6c8463294c054822f88ce048a10eca570a96155452f821b8e4a1e3a10cca5b0a960dec1db42178f261c743b5421583761a0445586748413049c52942059aea35dc100c37d14b507fe6a880011aa507e61038a5683eb294c0918031025107c60dd88a911862974044808283d72e945d380998d1a026452e41e9976a02ac5db41e5985606f46164193989a313c0c8c1910e52064c52f41918322295a0f0cc6918d6072e0e58a550e7a295a0eecc5b038231720edcc17182a2fac5508bec80172f6400581e703e630440ed8bc317a62f9400581f3021a30440ed8c1317f22fec5f58bed17c22f440fa8bbe83b7300c6008bb5152e2eda005c1f903fe07cc5ea81e7178e07c45d981ed174607ac0ee81e103ca07a40ed800b1e363c64599400b80162d020edc1db169d07a60f48b5883cb07945b341e183c22dda0eec1dd170d07ae0f58b9483ff2f645f441f983e6079c0868bfd17fe2fac5f68bd917ca2f4c5e281f5975a2e945478ba683bf077c5ad81b916b9077e0ef8b5e83e72f240df8bca83cf04340f88bb0821b07cc0fa81e703c6077c5c08b8316f62dbc5b88b6b16be04345ae41f583de2e420f9c1ed173d07c60f881ef03d62e4a0f8c1ed174107be5c48003171507b65cb81bb173107ae0ee81e7170907760f081dd16e907860f281e116c907960f481e516ad07a60f481eb1e323c5c59841eb80162cfa0f4c1db1699079e0ee81e316e507760f081dd16c507860f281e116a907960f281e71e2e3c5459741e780162cf20f2c1db1695078e0ee81df16c107760f081dd16a507860f081e31e2a3c4c59641e380162cea0f0c1db1691077e0ee8b5103be07847888f0f165107860058b3683bf076c5a241dd83ba077c7898f111655077e0058b3883bb2d1c0edca4d1685002e5248b3480130024579800a83b30024578800a83af0024577800a83ab0024576800a839f0024571800a800f0024567800a800b001453f80068383001453e8006837f001453d80068007001453c80068003000453b8002837b000453a8002837700045398002837300045388002836f293c5258a6a836b29345248a688367292c5278a66836329245268a64835f002c5228008835b002c52180088357002c5208008835328b400541a79456002a0d2c873000d068e4388006834321bc003419f90da001a0cec86b000d066e434800683332194003419790c6001a0cac84300050616420800282fb20fc00141798e66001a0bac731000d05ce397800682df1cb4003416d8e56001a0b3c70f0005058e385800282c31c24001415f8e0a000a0aec6a3000d056e350800682b31a6c00341518cda000a0a7c66b00050526334800282831994003411f8cc6001a08ec661000d045e32f8006822b196c00341118cb2001a086c6270005042600386250009041600386230009040e003862100090406003861d000903fe003861b000903f60018619000103ee0018615000103e60018613000103de0018611000103ce001860f000103be004860b001503b60048609001503ae0048605001503a600486030015039e2ff800881c317ec00440df8bb2002206ec561001103662ad800881af0e5c00240d5872a0012069c393000903461c88004817f0e3c00240bd871a001205dc387000902e61c28004816f0d5c00040b586a60002059c34f001102c61a68008815f0d1c00440ad834a001204bc1a3000902060d0800480ff067c002407d833a001203dc19b000901e60cc800480ef065c0024075832a0012039c163000101c60ae800080df056c000406d817e0012035c0bb000901a605c800480cf02dc0024065816a0012031c0b100090186057800480bf02b4002405d80fe000202dc07b0001013e03c8000809301dc000404580e20012021c06f000901060358004807f01a4002403b80ce001201ac065000900ce031800480630184002402f80660002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x39c52b439595ba16221b5c4870b050cfe0ba816d06d504860ad86b481cf296c2a983ba81c300e45288041007a00a40158025004e000c0dc83f7074a0a4c19f80e70832298407080ab02420a4c1d58a550896296c2f0891b117e107422f815103660fe41de84070e6e15542a38a5f06321c9c1d38825106220cc57d86df0f1a090c0ad86e90f321e4c17e81b70602105453689c107290e9e52f872714aa1cdc1d584130dba1e3c1f7815b0dce1ba43cc81b7082a27041d3441994c629842f344178d4e106420943a788920e9a20ac19708b20daa1dfc3bf1de10fc61df8eee875b0fc452e439583ae29ba19fca57008200ac012841d07f22982149c46914b5039e20b83f70052009c073882710660bda073ca55052600ac5308029138614b420b833f14be27241c48a6301ce14ac24689c1137200e452883f7015604841d283ab007a104c1ca87250d6a1b9c3748449132e28fc22b4395807229441fb80ab0242105c1d28413075a2954149802b14c200a44e1852d067e297c4e4838914c6039c295848d138226e41d58395007a009c00181b9082a1ad40ad86e70dd206dc2248a3f14de26b44cc899710b61c9c20f81b30cfa19fc52e817b08860bda19dc7370e4e0cea22bc9af14dd11265108a1b14dd107e52a87730efa1db220ac44b14a10a4e1498a6086af12041ab4293882e0e941fb812101560e5452a803914a2010401e8029005600940138003037211245318463082610540b9873905ee0944243859b0526162220ac003007a00e452883f7015604841d284170756104c20a8197036e056c35a4415804a00ac0208415083a101a20ac03d082e00e452883f7015604841d2841308ae06e400180270052296c1d58025005601041ca844914c61054528815b0d6910560db8459083e107420a83bd0aaa0dac25082510b01118e4138833071911762cc858a88b7162c563858086d7265452f4195832a0daa224ca510892116c413846288b702ac09083ab14aa104c1be81730e2a1c74390873905ee090c14082750b5a297433f81b3109621e4444444994a202ac09083ab14aa296c224841d077a101c2aa844b08b6103422c81b702b61172231c83305ed117620c86dc88b7295422b88330ee21dec1c0876688af0eb4209845688b306840d2888688af29543b9877d0ecd115633e837e8897202c39c882712361fec45f83a08893294405583ab14aa065c0db815b0d0a1a1c52e843905ee20cc209837d02f6110e12182810b5a09d217bc2f7158a0bca21cca5110161ad20cbc1970332221a1d5c6a90756106657d86de882f2984012802b008210741fc8a5688271a9c36e441188fe14a20b9ca550ece05cc3b2440f9db616cc76e417582ea2952206ca5f13222c9c4ca419f82ba067a1d5c6a90db9067e0cf81b682db05b452a43a594c200e401e8a5507ee10342078a630052009c1d583650749103e2f38a60881b295401c8a51007a00a40138365125e0e4440f82f505160bda203ca5b0a960ef21c7c38f14a1100e2cc858482eb05e40ba876287f3296c2a983bc871f24bc1c7838b07210fde54a8a5287eb167c1248586833f067c0d1888687e71ef4389435794c6170c1ab43f188022b442014355877e347468c8d311a5a350469f8d4f1a9a07fc15d8d711ada36046bf8d8f1b1a367468a8d9b1b5e34ac6d58d111b8634f46df8d271bb2352c6ea8d3b056637c46a48d691c0a0ac46be8e191aca362c7168d7b1b3238f46c48da71c96365c6dd8e571b4637447318db71bda39bc6e68e011cfa37a470a8e8f1bfa38a474f8e111c723ab47128e491d7238d472a8ec31c8e39847668e531cda397c73c8e6b1d1639d474d8e871d523a5c75b8ea71d823ad47658ebf1db23b247708ed506a9067e0ae819e87df29543c987150ed90fb652b855304150fa63ca879914dd0f5e74984fd1d290f5676d85af1db90efe77581d71dd90ece43c88bf108e21121d7ca570f121d343c343a38072294404c8a55007a00a4013892f071e0e4440f824305e90e161c28a50872b0e541d783a30072294404c80a914a60eac53043af94c6179c53043ad8db2294a1d5c1b9004a00e401e8a5514a20104001802b001e296c49789490722246448d86b910f2230437181b3083a0ef42a585530aaa297c52b83190e4e20cc39b878f0f261d540db831f13c60e9e4c7819b132d05b60b6816f0ec50e8e014803914a229541d18099007a009c1d2ca51125e0e041c843a38072294404c8a55007a0d921d0c7cb0f9206ca1cbc1b9001a19d418c89ee872b00e4528809914aa00f40148027125e0d941c8881f04860bd21aacee91dbe0d521c9ceb113863aca1c8c6b314a10e3e528880b0d650e3612f82f2870b24bc1c2880b068108461088a568717207c12882f48713270c243852a870f1e1c5848788870b294417b8383903e1aca1c0c81f064d0dfe52a837d0e2e1c740d981b710f2211c444437d94aa1d94584876286d7058c0d9436989aa2b4426b433f93860cfc574852a86af298c1248356833f067c0db42af99ea0abc67b4367831e1534109436594a2202c1a0433f93860cfa189c31314b90d5e2cd858886ab3bc47738ef91dde0d4e7818ef71e163c0478482bc869f13b456b84ee869b22fc0d9434b94b60d2456a83ba86930efc52d434783ae17721a2c33105f90d0e2c28a628683)) (q (ReplayFast.packedGroup 6 0x57c0958a51125e00a452a83a300060b2c4dc89c113862984295854f091a04840db8a5f04022944497835514a224bc1d1849b0d690d564cc89ad06aa1b9c37481ad14dd0d5652883a30d690b2e1c1802508f6009c01d815f025600a453082cb104e20cc17b42cb807e328463b802918d200ec60a802717ae00945bc81df03de07b4086823903e62f9401c8beb17f229440f58bab178208fc5f08bf5181e308c12c803d16d608cc5be81e3046a2ea45de823d17ba2fc46068c1f04ae3124137829118e632140af8bb5177208ec5ed8bef1812306c12a8c4504da0a346388c81193a32bc0158003070604ac23d8a5b00820d2c1dd84a3191a325c6558cc7037229541d1892f07220e146668cd906fa05ec61c8c3f04d60a146378c7d1926329c6618cd519de297c4e48121036e33846748d0504820794625819303ba31d46448c9f1966332c66f8cf31a12067c6d98ecf003a360c2a3854f059610740e78ea51e0a34dc528892f07460e440cf8e1f199a297c75e82051d0202646918e431c9a3bcc1c98d9f1b8e364418c8b2712b6123433b8151029219fc0a78ee51ce2399429586b50512377c52e8df519720fdc2d6853b0dce32f412182751dfa351466882ab19d633dc6708d0519fe339468f8d1b19f634c46968e311a2e350469f8d2b1a9e353469e81ff0576352c6b982b31b0235bc6c78d7f1b3a36346d78d9b1b8636ac6ec8dbf1bde37547028deb1c02386c7168e3d1c96395c7318e6f1cfa3a3c74f8ead1d723b0c7668ed71dc23ba41df8ef91e063c2c15e8f091e023bdc1f88ee71dbe3b4c7658ec11d6e3aa474d8e8b1cf239b47308e551c9238e47148e151c12251451188b508ee23d2165cea5015d06b64a3846a8357329c65e416199ea0aac67b40af883a073c52a8025005601041c1834b14be296c1dd89c9007a009c01c8a51125e11642568349040226645118e090ba23b8c7338f051a6e1034670819100520e8c1be8163000600ec0af812b02420a240dc8391070a05ec70f8ccd1d7a08147408db30132348c7218e4d1de60e4c6cf8dc7003a360c6c88011094a06ac0d681d91a8a3bf41d981b302c219fc65c8a5d1bea32f4121840f0b5a334414c829504e6339405782ab05520b2c5198d0119ee29b46868a0119f610bc23e8e71084e0fac7188354894b294424d84a4895b1e6444989d6894b294452a83a3125e1ad2090c39102422942251c55314c10cd639b833489371b9c37484488933294435f86b888f7009401580410706295c0738a6088f3039c530447784020d22095c12b14a50e0e1c18a6314c2166c12884870b122b7c2c1447594c2124c239c54b086d11a646b8a5c82c7297c393816308d21052238c9c9089505860a78161036511760be887912390616240845c82fb05f40c2888888db29543c987370e2a1da2234c9c90895066e4cb898f033606da1fccad307f2298222bc73f074b1c64389438382be295401c8a510076010401e8003005200ac012802703720e0c1d18a5b074a04b4149845715a6117c23283bd125e1ad4530815b0dce1ba420385550a8e297c23689b9138211242358a6f03ae0bdc121832108d20bd2236c92f013229541d1837d08aa0bdc121817b06420bd41848a6d0552168c13a446b906228fa225c44b14c10d566af835488d30c245364457804e00a401c8a5114aa0e8c01e892f0721112e2948ae70a591046530854b08210e96013803914a229541c1803b004a057c0dc812d05260e9210ec553043910de2948a60883b3b140ea8ec6874f1c940db43539d1e3a2c74f8e9b1d5a3aa475c8eb71d863b047668ecb1dae3b4c7708edf1dd20d4a1d1c80b103e0e041d143a5925e112a1d1cac905e904b6529832b02590e0e01f8029004a296c52b8383155a08342a98a6087070fb4530428b9c3a10dc70f42899d263a544d989b5036d0a060968a5282bf295401c8a510052009c0af880b103e0e9a0afc027004a00ec0708419005600a452a815f14c2270c295838914c6123452d80410776153c4e089b906920d2c52f8201074a27241c1803914a224bc01e8003050200ac0148a5502be29844e1852b0712298c24689c113720384020802506920d2c52f8201074a296c1dd89c9070600e4528892f007a000c39c88270872056c37386e90892263c392841d036d0a0617b86b502b61b9c3748449131e266439281b7135a29bc4a3832f147d057e01580e1008200941a4834b14be08041d28a5b077627241c180270072294449783a314aa00f4001802903720a0401380250076038420c802b00820d2c52f83a514b60eec4e48349070600e4528892f0746295401e80030372202c39c8439104e0df41c2817302b606dc0bd841d02be298c124859f04ea0a241ed858682bf297433f8851111221e40d9815f02c61052140c2f705160a0417a881f06fa0e1435a817b04ea056c221859b14c50e2e405838a8887297c2d68a5d0cfe22a45068319067e067c20fc1b710a2235a20ec201037200443fd87cb07420c641d9441994a62a4c09343a787020a2c17a4385925e1a1422a4383804e00e4528892f14aa00f40148385074e0e0a1c4c38914c1104e6f78e0487ef3b6c2d88edc86a70efc7738ef907e20d4a1c1ca5105160e0c17a41cf9cb2073c72d43ab9dce0fc21d3c039007a0d9452a43a594c20094015804101c2) (q (ReplayFast.packedGroup 6 0xcac1908cb71a6e30046608c0519aa306467782531a12310468e826b1a620a146a08c6f1a9e31f40ff8c93194e32f46688ceb1a0a34646968d3f1a9a0aec6b98d811b1e36746d78dc31bb205446ef891b1bde25144a089471c1206540cd81ad0e4a33846728d011a2a34ac69e8d4b056635bc6bf8d8d1b3636ac6df8dd51bd6381c70c82c90e4a03ec4a3894114aa294440e88171d7a24bc77e8f0507262c9c4bd8e950596295440c881f01321a9c0a4814f0cfe1b844f98a5d0ee61df42d7876902f609ca165c6b90dc606dc2568a6f03ae29b420e81cf12b6048473889451c1229444978e431dea3b3c24c82cb13b60b342178e1d1c5a38f47258e571cc639bc73e8e8f1d3e3ab475c8ec31d9a3b5c7708ee9077e3be47818f0b057a3c247808ef707e23b9c76f8ed31d963b0475b8ea91d363a2c73c8e6d1cc239547248e391c5238547008df510a2242446c42cb8372004400682cb03722c9c18c88c1072d0b2e1d981b3118219d2164c2cb14be116425682c8859706dc37186770d7106b6528881d102e297c1d7840d0d86116435c86770359066e52f831903661cdc393878f0336263a164c449133106b60db89af135229ba0cdc7990891054652f81b9001e230418c81b30e6e1c9c3c7898f0eaa278c185412d94a224bc0ba8a5f1d9e29546c183910d6a1b9c37186e902a226e44e08449035a29bc09681591182053c43f888313e6069c0d4840d10ee0e9a096ca5f063204b20a8c1cf083a297c528892f0d6a1b8c14486e71a8a0e4404c8d231c863af41028c8d1d023bf477a8e311e0a29541c98c771b3e0df422a8ccd0486110c0bd8cd9196e3b6c61c827304ea33cc6608c3f05ae0b2418082ab055233541358d0d1a6a33dc5368cef050a341c6818c6f1a3a346463e8d311a5a324c6a08d3f194e353c6a68cbd03fe0aec6688d7319d6360467f8d8f1a2a36746958daf1a7a370c6a58dd9056635bc6bf8d8d1b3636ac6df8dd51be205f40a889450d921b0c7048c01180a30641298c3d04d20a0c6368c7b1922329465d8ccf19ce33ec6888d271a7635241588d6b1afa362c6cc8da71b7637440ca86c5066a37b40cd81b31c0e244c33f8e191bbe29746fa8de7085e38046fe8e1d1c2a38447168e291c4a38f471c8e351c9639247238e571caa394c7318e611cbe39bc7368e6b1cfe39ec1a9419b923205643618335036504b609681b282eb22fc0ba41959dc61744772415194a224bc0be837d0d6a1b8c52f8151123606dc4608195082a1c9c0d9417d82fa05d643c891682db29840708041005600940738a56824f038401d8027004a294c0938a9302550566460891682433b6c76e83d5141a2972070ca5500722944020803d000600ac01281b9024226e44e08a6101c20a4c52d892f12320fe4569891b10f2295c1de84071182155452f831903661c9c39b812d0eb21e3c57d878c825b295439b8a5f0e4e294435a83ef0dc6126c0cd40e181c200ec0128027025904860128039007a0104001802b037204840b6817514c229441498a5b125e119c569845d12360ef420388c10aaa297c0d98727063211b420a81b70dc61ae40ac841682eb05b409082930072010401e8003005600940dc837d02a205d4530420d920624040db415194a211b4497839108ba246c0a881b282eb296c1498a51125e2b4c1c8845d12361ad41de840702a20654371855514be06cc0db8727082905b6020802b004a295c1fc8a5a82c72ab4106415f934e26b45374121804e009401d80e1025902be52a803914a200ec020803d000600a40158025004e06e40af8383025602bc531838907160fac52d834906960eec52f89c9040204840b68175067e2644165859b04a20e12090ca51125e2954531838b071e048452f838906fa06dc22c816304920e8c497884710f222221d1c1b30cfe29742cf83a31332171c1ed858687d7295c0158025070601040738a608747298c16585c50b110e162e3858885971284530412194a21b8c35a40af804a0e0c020802b0696009c012802b005200e401e804107062954165838914a20e2c1d18a5f14b60d241dd8201139202bc39283ea815f297c0dc8027004a00ac0148003007200f401f80410076057c1c18a5505960e24528838b02560e3c1d18a5b077627241a48201194231dc6348c15048207945eb8b7903be07bc0f6810d047207cc5f28beb17f207ac5d58bc1047e2f845fa8c0f18460964625819303ba31d46448b6b04662df40f1823517522ef411e8bdd17e2303460f8257189209bc1488c73190a327c6598bb5177208ec5ed8bef1812306c12a8c4504da0a346388c81193a32bc6658385199a33741be817b187230fc135828518de31f464c8cab198e33646798463125e067c09081b708b21034530819101ce151c2a78ce1191a09242e28ced192632dc14c8d09194e33041558cd519ee33a468183f70cfe29741ed859f0b1a123475280ae87ef009c01480250076057c1c1812b059606e4015804114aa0e241d1846306323a9405743eb82ea10321d1c47914ad0d561dd8a5a859711ec01380250076057c1c1812b005600e4528892f005200f452a80410746296c1a4834b0776297c4e4820105961c942068175135227044e18a610a5612344c7849b0d690b2e01583830082009423d83490696297c52d83bb139200e401e80270076) (ReplayFast.packedGroup 6 0x1acc528452d8d6a2942295c8d514b914a64688a5c86b300041ac452791a62972292c0030ccd148e0de816487f70fec52e43ff87fe2972200c40114b910162028a5c8a4306ec041410f821e2942083c10714a100de0dc8036873300141cc44e989d2297a278c4f114bd13b62768a5e83ab07542b1451f8a62298228ec52b14c114662978a608a2f14b45304507837a1c4a1a8c00706a10ee61dc8a5a8a0714cc53045018ed2295227fc76b14a913be3b28a5489d7076451943c18782296a1dbc3b714b513964fa8a6289c727bc53144e193ee298a26fc9f314c513764f88a62824b049452941238246294a26dc58314c5136636e8a5289ab06ec33a44cd8db2294a004c0090c01095e58c888c847b190c52a41ef84ae08f460f8c21182e30540ed84cd047a307c0ed8c15182e30843758c03180e2fc45ec81ee899b294409c8c01180e2fc45ec81ee847b08f426684d5047a2f640f78bf317b608ec05581eb046a078c22a823316d22a0c5b544d5847a2fb45f88bd903dd13365f58bf117b207ba265c24306560bfa106ce1d041a387a260c39b073a06c225fca5f0b9e297c0c78240897b295c0e2818903f110e6528863f087112ee48a8b19123512e6650879b194512b624581b0894b00242f2860086cf011401a8366825304a4529421b94ae1e4c10d412794ae0c140938797036d128e482890d14dd0eee52d83b707760dbc02181b488ab11545be412182423b82250c1211dbd08f611e8c0c83d707ac5d440ab81562ee224cc78914ad11f613b8aab04f511ee42b88d688f3387447f8e1e88ef24bc0ba891710f606ca235c207122d118e69b832f1a6911766828ce119d1116e2aa8a5a80e301c403781f8841f083c52b444d940a27fc537443388b6298a217c44d11fe29721dec3bd14b50e4e2758a5e8483155c1c94237837218ba0f3c8ab114e06ca0f2c433085e29b20eecdc707a637220c9c91916362452005c45d08c607740c981ed189607940058bd9046e2f8412081db17e9002e12081db03ce2fe4607800b1851118e0f08c7488bb322463b425983c231ca0f6c25908ba08f460781ed03ce2fea22ecc25047a302c6008c031846305c5518c14847b07b45fb8bd903df077c5ee41ed83be08dc5f141df847a117423181ed03de11540ef446383d62eaa22ec0ab1775115652d845d08aa294c5bd864b16f1117652b8b7b00b22de222acb7900ae2dea221cd43000e351220bcd83000a3612207cd91040e364a206ce4d0526393a203ceb102923aca090c1211dba167476d41218242298a11fcefd03b23bfa0f9cf0500123c1a0f3c23717ce07cc05581e7178508de11f840703d608da203c0ab177d07ae5d281eb14a202545d3408188fe0202162ccf5058a33da055cbb501562eda201cc15182e1c0c37e81b687f3022c04143f7837e06d21f8c92f0c7e21e444443ef86ea0e6c1ac43eb94c622a41a943d58c721db20b7ce930a0e3a520a0c141036d049e52b812702de1e2a1d9c5cf074e0ebe0d380a103690e9e0c381a88747298c4f78b1d13e90e7e036806904e90e5e2c38a6287270dec273438f8ece29521c5c051076d0e1637281b68707091412381b086a7281c4ad89f6869b1ae4528434b8b4a0aa413b433f831a0a5219ac24701050b2e27c84fb03690b2606480cb03610ae652d8293078108e644a889f036d087652e8857124e22a450381e8840f29841cf8a5a83d3233c52e41ad8b32121c2c641a9854a0a720d3c295053601e40cdc2a7036905b674989a51d2905464858911036d053e13a8a8b04f1052629f8a60825b0e7c29741278f0e295a086ca610a622b6429540fb87b6100a02bc05714b503861b98441084502be67a82b919ed01de33f86b2807f1edc3d98a6e807b1ed43dd8a6e8073295c52d80e70aa60fb41db8207017601dc0da402b91820d32013c0af004e298c2f38a60805321e40d9402794c200e45288a55024e05b401f8ca118ee00a4634803b182a09040f2802717ae00945bc81df03de07b4086823903e62f945f58bf903d62eac5e0823f17c22fd46078c2304b2312c0c981dd18ea322401e8b6b04662df40f1823517522ef411e8bdd17e2303460f8257189209bc1488c73190a327c65981e9177208ec5ed8bef1812306c12a8c4504da0a346388c81193a32bc66580e11c9a02bc0208dc7000600740158d91037217942f385e114b636cc1a4834b01ce0eec52f8c8d0a3a15542a3892f0402325c7328ea51956331c66f8175025a202c40b881d070203ec41989b90e9e1d640a8878f043a0c1448b891b0e4e1b0c43f88831282251c0d986b9089229bc0a7867713e606dc0d381a910ed03ee01f8ca118ee00a4634803b182a09040f2802717ae00945bc81df03de07b4086823903e62f9401c8beb17f229440f58bab178208fc5f08bf5181e308c12c8c4b0326077463a8c89007a2dac1198b7d03c608d45d48bbd047a2f745f88c0d183e095c624826f052231cc6428c9f1966049c0f48bb904762f6c5f78c0918360954622826d051a31c46408c9d195e332c015804101c202bc52a816d01ce323464b8cab198e337c0dc8d91003a000c6e38e4d0bca179c2f08db30696296c1dd85550a8e0d2452f82010a3a3994752812d1032333466c8cf3103e348440b8d451016343440e892f02ea08147408e311b3e360c1c082431066)))) (q (q (ReplayFast.packedGroup 6 0x54c0da464f9c2a38a2042c0850a4119367148e388c870724179463d86560e32319c5d51cda18bc318ce791d163a6a217c42f036918be22a840d077e162c0f783ab04dd18b627a8a6c8c571cdc39d81b28c533354674441f8cfa1352189c399036908de3188236822f222408b88908623297418983110d12107a313c63b0dca0d3230ec61d14c1189631f89bf1111188e34a84d48a6b151c29a462194a224dc31f8a510d162064297461f94c2072421b461d8392154c21b45af901616ba30dc11f022e14b230cc8030c161fea30bc299155a0a6a30ac8030b5f1ce43fd44338b3216ba0abca630b8a10ca0aac15702aa29b2309c635046d184615281830bed183e3a387450365183619482fe8c171d0439f81b28c1318dc11b4607890a120c0d846058316148a301c2a701420a621d2c73f0749180652886870dc60c522ffc95d12be06ca2fec84d0a8108962e285d109c5087e10f8225064517ee12d81648bf326844d181b687df1a4c1f74099813229422fbc29d15320a7a0b1ca5702c6082a2d7c5af09b912b624484ac8beb0de41ac4185830a298a1fac3f514c509861318261036117ce1af83588be3062429145ef814e17b6043833488a7114c49c8a5c8bd738a4715828b1c2237cc6fe45e994ba249c0f445b994be13dc2dc84f0863724b40ec881b0635177e52f85cf031a139a2eece731d090a367348e45051916267108e328b0f08cc70945859bf2384a2c1cdf91c1916066e68de28aff368c6db44439b4636f2207c443081d15ee67d8d108af333ec68b4577850633922baccd119c915ce6688cea84d309a465e457198fa3262044c0891925115e63e8c92852f09542c48e2284ab08cc2c38e0e846708cc2c28dfa846708142c18de4840b08142c08dce840b08142bf8db8840b08141198255052e359a102c2051b4908ce20e82330af634a220ec4070af2344a203c3f30aee33f21f9c2830aea339a141c2830ae6334a141c2690ae232fa134c1e1050632a20f0c08904d23252044c25303c231fa041c1bb0192022412e8082857b1d144af81bd0e4e1c6c1f94291837a258c3e4845683bf077c14841e383be301c0f1841d1839094e0ef8253057a3022090c4070241163e203858e88ab11542c745db9d223a822ecce8f1d41175e7488e9e8bab3a3c74f45d39cde39fa2e4ce6f1cf9171e71e82b28b7f386c71745bd9c3238ba2dbce1b1c5916d670c8e2c8b6737bc70345ab9be238122d4cdc31bb116966e28dda8b3b0a146d74417882e36ba0ffcd1d03fd165e68f81fe8afb347c2be459599e634222c9ccc919b9002e0058cb48523301c12941df8522077c5ef429197b62fca0f9cef503e509be77981f284b33bd477c41ef9de63be20f6c1ed1939002e0f6800b193d07ae0f58c8083db164c12c829104de07bc0f68c488b2707ac643459183d6320a0f9cef703e50efe77483be82433b64090458f9dae0482250ced50941162e76984a0880f3abc20344559d5a101a206cea908a90aee75382ba8567392c15942b19c920ac20e7ce47039e103472941cf839e397a2c4ce0b0b0f37dc2c2cde10b07372c2c0cdb50aff08146d042859ae20a1220bcd73050909b66b6826c84d735a4135440f9aca0952102c297081e105c6b182051af1105e20b8d86881f103c6ca41ff9a6207fa2becd3303fd08ee697823a88c734b411d42359a5608d2221cd2704650a5e2bd8297088634942318d388887110c6a3457b9a1e15e667c857799c615d66678573997615c66528283992209a60f08c7a84a7306c0f141e1883a07841418269187a306412941e183c231b220ecc05057b2f6c5f740ab96d602aa11fcb69015507ce15e81f3047e3c0a0f9c1f31e150af615e841d047e3c0220ec1f31e11101e20e8ec3080e3ae220ec41d1d99115622a8ec1080e3ada22ac41d1d950aee15d8ebf080e3ad215dc41d1d910ace159840d1cad0ace0e78e6285630ac42068e548563073c730428d851a1034728428d839e3972142c285051a08146c0428d882e363a142c40f1b3909b61368285040a35fa142c4171b1909b62078d9a84d709ac13682051af909b620b8d8a84d7103c6cc425584aa09ac1028d7a84d7105c6c44255881e365a0ffc1ff04aa118c6a042558886353a11dc2bb0476118c69f423b8886353211ac2b3046a118c69e42358886352a119c2b10466118c69d4233888635220f5c1eb051a07bc621826c83d7078463841e383c60a141358255187d078e0f08c6e815708ec05581eb046a078c11984548adf3aec22d8ebc85b3298c2e082d88ad7298c2e282d882cb06f40e2818902c90fbe0dd867b0ce9000600083ee87ab29543cb83d481f703ec53143a5837a0e922b4c1bb014e020a19ac1bb06690d4e1a98a628353060c0d44567837602241ee8082870306f40e1818b02c901de03b8a50864f202c1c04217842e295218fc307064d0c2e0de830a84af06f418f41a18342069412b84588acb109c56b842887f303340dd80a507ba093c1fc456394a21ad457f830e88331064095433b92ce0cea060c1bf018115863c58a568abf1e4452b455d8b12298a2adc58114c5139e2738a5e8ab3001c41e45558f1a295a2a4c78f14ad150e3b68a5487fb0ff452e45418002211229fc99914bd14f64c98a5e8a73075c5174533800a21da298c1d90bed042e0858a508a5f) (q (ReplayFast.packedGroup 6 0xc5457a834c8ccb1e5c3324761804200640cd80a10181194e010801f0032066c329475f8042007c60b8c15029a04fc52886b714a51d3e032874e8c9b1934158475d87ae0a2452f475b9b8e1d6c6e443cd9b92371c1e68a5a87a30f341e88a6c8eb70f4452d45898b120a323abc8ad0ead1d660c9875787b629723a9c6e1005321ec01447519ce239d23a7c06b04e9157653184db15be157238dca5703921c6a3a6c1390dfa294226cc4d917b2076c6018c010d6e031c5f5825289b329445f68bd909b11d2e529832b0251019e165827300ce09e23a4cce919fd1abe52a863f0d5d09f62d6809304f918c65288bed09b10abe3688630815f02bc1578a6c8ca70c0c329419b854a066a3a1c59f0b19199e29d86668e7b249c45486a90e6b05d40d941ad87b617140d6473385f62a741794731916a251425d472f84860d2a1deca5b077a2b4c1aa472d86ea0f642f9472b94a22064385472994460d4a392c32b055216ec054829a8d4f22a435345f5892a17d2385ca51125e18fc296451b915224ac48b433f8b9e0cfa062c0cd0189082e28d851304151bd6385891a818b029429040c3818603140d844fd89fa143c52f81b513661bd2390c6d11cf11c6e2a981f88e2b05d448b887b07411c4e049821c8e17245c149870a8e2329741b084048e1f024c04a85e88e1b048c54d81248c0b07143024427884e2b4c212470b840e0fb2384c36f0369101652e8405151a0ffa383c0bd079606d229fc931122d14f652f853f160e14f21f6ca5b14ae01342a98355008a0fb204cc04b0831025604a80988e0b0ae448d46f7800611040da46f5800606da378c3d307711bbe14e8a9305311ba602a8a528dcf25f44bc46e1925e245a2fec8790bf91b7e0e585188dbb0f3c53643fd9262249c1fe454183660c6442f88790a811b6e15c84ba86cb294431f8364834702a409240618412018409141179122045c0d181b68a6b14dc29a42df94c6097c16f46d988ce02a421043858dc60e1203fc27300fe09da0c0c135026e29b20b4c1690302148a334c8270c29159e053856686d7298c2cc836a80b3016452d44d983b6094c26c8c008cc7166c33443fb94ba198c1fd468394ba024c35c85ad0cc72b6c1fe456f838206da229c56f0cc5054e2b784530d06375c6f58dd102a518be2b7862e8b8f114c2e3428d8d06114c14642bb8ade0aea0e7c453039d16463288590881f18b4207426b8c5a09aa203c6510156101c68b426d8c5a09b22cec62d0b3907ae32881ea83db19440f64233815618b432882331c1915de32880ab0aed0fce32880ab07e50956055862d0ca20952102c0ab0ca218b41028de2811302ac3288088883b1944055841c8daf02ac32884071a2109a632880ab04d1078632880ab03c1094e32880ab04a5076e32880ab03b50a0e32880ab050633aa2c9c00b0b25161e328862d0156161a22ac56f08a904862b781208b1f15bc2c7440d8ade10322e9c6830ba5172634185c88563114c15842b388a638fc15946d58d0639aa368c6831cd90d8e42c836314b906360c685228d9f0cac18f41c78386071c0d8457d94ba06cc2be884b03d11b1e0e881d303611b0628c8abd0a051aee0b08d028a53294c23381290412029402881b08a4f14a458985268afb22bc45881b2882f29842a981cd086d08ee31684530d0615bc67081610aea33fc2bc8d1b047615f413684171b5616a46df84131baa16d46f585c71c02172470a85d51c52115471c83bf056219ec73683ab1cf2162c7458e9b08191ae652e80930b5a0fea35bcc170dd630520efca5d1bea0a2c0ef46b183920ca417d46af903213ba356c32b018e0be2355c0ab0ca207840d582690972323a354c87b0d4f249c48b427b811a0a9c13d46a594ae0ca40c7820e8d470ca417e46a19b66375c34fcdbb0d3b367c6d3469b99421ed452a46998d06114c7388db31b5236ec6eb8deb1c0238547148e39056239b473c86911cea39ac0e78e351c4a38446fe8de70d2f374c6cf857e8d2315bc74685a10bb6163c206868f877e162c1d5867a8d1b0a4c1db46779016024c528400b8ca231dc33b800a8d072984732848d1ccd194661c817b187515be2b78a608c5b18b43288a5c88a7390c7208453127a294233dcefb03e519de0f581ec8ceb192430444e794be0dec2a584e6804f011c01380368483090452f418594c617040c24673889e114453646719262245a26ccc1702723052266c05314b5044626c81110999189e52886e50c76189c337cafd0a5919b637386e914dd189e3138a508933072419882f6833b222c0ce8888870f0e1c52b409b94ae1e4c3928498810b026c04241539bce380c70a81528cd70f240da46698b86163210bca550f261c7410b8af90a85199e29b8a6c8c870ca432146658f2606da331ce8d0bb618bc2d0ce9b1d3a0f5c7408e86845732841158ca289ef12e4647845683c713dc2d0834683bf37f47088e2483b7077c0ed81e2847f08f431f8106815708fc11e80aa8cc3369c6dd465f99421ec4651403b821600ec083465d9c3a111c70f465b9cea3a1a32cc1ef04dd195e2cd858c82a338740a88e1e82bb11a40ae81e88cab096c12e81b08ca7027406046519abe0d8c6b044539c82114c721462d9abe21646b044f789ee18b2319c85712f1054e2df85eb0b8e38e42e482b10c65053660b8c15029a) (ReplayFast.packedGroup 6 0x1e8420942338f422f6442286d1046515de5ec88450aed0fce5ec884507e509563d0884517b21b4412a408997b2022220ecbd9108a107236bcbd9108a1b5a134cbd9108a09a20f0cbd903c1076e5ec81da835721140d54283908a2f641414593908a164a005c8450016332466f45878f4221145ec86d10b0d0efe0ca83be875706541d548658f42379a431c845198921864228cc090bf1e846f5485d8b62166c26e485b813a0492427c32502761df20bfc17f0a45081642287a117b236cc102468f832a163c347443386462972071c0c70196032442780e3126210ca303c2bf14d910ce3038a5305d60bc416a82ef14c2216c52a8a5b0822152c103885d02ea10cc42f846b14ba2304317860f0c1618243e0861890bf112c103891890bb181c3c446198da6186242dc85914b5213e42782ef05e20bac06480cb0c0e296c3c484330126297242cca6109821042427c8590192032c30380c714a60bac17882d505de216c42e88a9109d217652e835f0592183c52d87c1021a131c52a83810cd2295a42dc6070aba130c0868a5a8af315e411a48598192032c30382eb05e21e2434188a9109f0bc41778a5b0eda1042424ca6314121dca3bcc293128a108a307c1710fd50026232800888bb063c2fb44338d4e298410384728443298c4548778843f33bc22e41e5843e08840f243158c1e209c3fd430f8b32298c2d88433164e137a161c31515ee0c3a160c2c3058206d2423c2510f11211665b824b19711aee6708ced0d75210e0cd847c90831c84745483f94c6171407d43ff86460ffa41ec8170e1520ee22f87b2907315ec2074083814e0f74041442b83620b241698568834b10a454c842a833306640d2853c906f081c309483582e20592419c2070c3a296a318cbd914a6300435b81e0853f066c14f425397b2094c31847e799ae33a43f347b781521eda418c72d1b7d20be45c836a8b3f025413943f58b8a0f6c2cf834315d60fd2416c92f14a120ae2438788905305dc13a425384a6076c35b8c028be721ec2f94825839218322b7c441121615ba40fc37b0b9e1b6240dc0a9101d204e11a8cff1a2920461ec81b0812f025c0da480f88422b6c21148019002138a404c1df039d04ae021812a900f297434581e8846b1b4411a440f8da2103a231c6d108c5165e368859683ff1b440ff42058da208120f4ca5d141607a2400cb1109c10cfe12d833e8ffb173c05084248adf15bc0da47f987b20db61b683588c87179c32147f785a60d0a1efc3df115a297202ec18f09e5016e02d805d08411fd60a4819d0c7e2952317c02b037a19d22d5ca51126e18fc29742af9b4e37043fa85a51bd616ac70085b51c2a171c71485d509220abc31747f59b821a8219bca6311520cda3f9ca63116a138a3f8c8050ff519ee6fe8e170b7e171c2ea8455077e19ec1d5858b081a3a6c7458721092238a42f587ef88f238223f5c5ad04e512362468a608c93192430946438d622a7432147b999421ee465147e782c233fa3f2c9450fbd1f8e74b8e9902da39c42ee44fd9d263a544da84fc8fc3371c6e481dd0cd5157e2af854900ae116c1db47df836621ec48e45438a862be427f47d98ffe203453747d7800a06da3e7c7c10cd101e6195829b00f20a523e6c2a504f11f0e13c8275063a02542974653811a194a3dbc32b05291ed604e87648f670aa41518a6c8f63027414042158f8e0852377c2a5030e1bba3d7c1910a0d1eb63e287c703651ea66e382391b911e9e52d855700aa0eda37fca570652072419e460194a208a457a86008df31be437f82888da3348c18e8d2083db1b440f687a3192d07b60f68cae8f4732846518c8f158232323d0cddf1bba0f7c4568a5c89fb3a4c27e8e948de704740db46ed8dda1bcc0db423790f608da274c1b503360244032c0650ece017c060424194be09042ab837b15ca13a2306c2430c191e7e0e7879d9c4a389c23c8e090b05016618382c905e9015e02c805714a51e461ef88a914b908a652886870dc60d32110c22104520c8a3c7c6eb0e151e3667a82c119ed1e2e17a8a9f05f51e26531859b0ab916562ca8ce119d91e1e1ef84ba8f0b14b40ad852e8f07097c35646a383921a8a2e9c171070117266e3889d1b910ace15985d284d70acc2e44235846a09aa368c1ed1961174e36885d2850b1b4473d426d84da18b41428db08e7709b46d6472d84da36aa158ce3b05610c7652a831d103e294201cc3ed0071019e25884b500cd19d626081b1095a1cb2311c2930efd181645086810c4517ce39d86748907298c503895b13e10cd61ee80a701160cd21bcc48306f217ca27ec51109f9000624483d906be000224bc4970c09149e2938a5c8d831b0453047818f7a1c5c39f85068d371a6c65145718b2215c23bfc92b12351df6529809d02511dee51184e08257294c0958a9f02491de650584de8eeb125424b81b08ee71f0426e477194c6179c26d44919c720ac201bc053006d0c06184830114d90b4619582d084ef0c1c13b448f891e12440d8476f819a033c0d8462590ae18922e3c5c70b91192e0b68a5e80b301643258a568503294c0948a870501017e02f806304ed1b5671281cf8daa38d40e7476d924e11aa3b5cca1007a328a116cca1045a328a3b4c13f0dd6294a3b3c06900da09da032c06500d609da3b2c02100320cac0d3476394a2))) (q (ReplayFast.packedGroup 6 0xa8c15487070cce1792479ca5106ca10e433f86c50c1623c2261c5cf11e508e60b98238851f131c261814e850f0a1c14782788747288c1d14835848a20d2479c37b00b90e0e0d88383106923c640587fa91cf053c13a80950b55088e11181b489d724d4275477791ce1ddc1c748ef8526246a451c1cf114a3892394ca6311461ca2275ca0309d523b605a83b691d7251425d48e98396112a281ca510d160d920e6c1490a0507160e681c491cf052428c45078aa60eac05a83b689af141c1d2817b09ad2396752840c80cb023403240bd890e239405e88ad0b3609242e28342817b121c3b680bc82af0c744058106817b12ec2a988e70d1a02d447285e702ae0f9c1d540b9817202f415c474999aa1d2444744f78ae2231c27b86e88fef09242cd88350fed239e124805311ca166c41a87f78b8a1fda472c4871152179c2a9876d0c3d1ec652981310f61227e152889e8e1b294c233870c8757154c20b81c5086d0ac670481df0bd6073c15883aa838b07140d8489f82ee053a26fc4df164e1372440ccff08c51b9660b8c1502861d7c4408146832b36fc2d284131b4e36ec0a986e5032a371c6e481c1113e0542372cdbf0b4a104c6d381951b7619743f081528c77294431d86e50a59238e18e852c88b7116c53048e19baa16ca2c0c57f0b01201e2f388a914c506fe3f081bf0f5102ae0a380aa84b324dc40341f384b207ca2f4c84b0bd1237e2e282d30b19051e0a38c16846b338411a411782ba045c23448d78e7636fa2ffc8d70f5117f62ff85fd036508e611c888684df36a46cf865683df07bc13748dd83b6115a46dcdd50e8d21fe73b8e871d3a103409081ef10fe09ba465c8390885055660b8155182921fe45782bb07ae3a5a431cd9f0cad218633f87528f3f16143cf429990c2066c14c81b490c3035c1b7842290bf333466a857311951fe670b8e288caf110c4328db30afd181e66683f302c220e22edccf519ee0b1430345d3850a3a2c1eb8e9b0bb6195a2cbc485049a174a136c59704d907fe0ff826c8b3b165c2ce43bf83fe167212cc3bf04b107be1df81ee8b67217c2d9479390be380a3a3c85f1c0107b60f6886288c7346c23146e9995a2182247c249091d10ae32a842a8afb2c442be45638ac6294233dc79314a9192643f8a5c87eb0fd4531461394b60a4c4a286e906a915de3a3864885870b0c528450b90f6184a1adc35b0ff10d3e1a78a5e86f30f641bc41df8cf6077a207c577081d0c0e284850b06051a662e386988133294c09980988ddb305c60a86ed02991b463688e948413012c0a1820889b7166c26d46d78dae103a440c50b0a1206d2048c0910181216e4408e92853b294c3b4885a80c70a54031829c91b333fc2bc464d9c2e1932427c84f14a51f9e67087e6880f05ec1394235880e08d2449c057024515762cc855c8b0316046e38dc903ba227c1fb457b835615ca2bbc57702c215ea32cc40d057619621d5c7211cea3a2c7438e9b1d2e10341d548659ba62192250cc17028630521d5c12105760efc2508259075607ca229cdfd1126114a0a3cc15028b05140a348d783821f8245ec8bd14a5233e467840e87ef3a4c74a82890a22143c1fb46ed800a1bb246ac40310e51c363868a5291a70ce4091468f839e0a1474586910bb639d4738816d0d1d23461428e8a919f22642bd48cd865608c2465c16119fd10f670e8e1f087a11145364847908e298a2b7cd1908c5111e223856e918f32ac43042a181420a82462cdd110c9230e0cd81b5011a09c245ec339046122ee0f581ed10c6336c35d48b988ae06aa45bc927122d220e6fe8e108d9f031c36746979ce21a8442f8e011c1238542df85c71d02297c34b869910ca387470f865d1106244427e488191023a52459c1ab19ad0a0e5298c010d6e0a0a44cc1ab0ae90a6603d82988b93371c6e485c9113229ba458ce1d1c3e19742b748af89420eaa247c5c5091d15be488856e914b384444ecdd110ca37f21e4cdc70792372244dc69710c9225e0028402910738247018882912739d4448ce110da9223e68a8234911b02a403c48839c2a16fc2f585c7092217543908e8b0d1f3a6c32bc40d0d1d051e0a38a6c86b30dd41ac448f891e195a20ec41d081d22062878511036921fe42b8a0702b91e4e3c9871f0a0117d61f285f48cf737fc708879d0cf63892386c0a90e1921de169865690eb031c18384ca8c8b0c0c14042378c8a08da439cd9f040921562bf85808ee721544bc425594c6282c3b940ab8156095470484790b1121c630883ae90df05cc1c2409d813a06d2436ca1b09c121ae0b885228ecb027c11287648ac718e43728562824f086c52b81b70c8e049a358c2430d61196609084a10cb121a632e81b5088338742208e1e8d2f36cc6d48dbb0d2d1bde70e8e1f0cba1bdc0a848678a4609fc13c43538ba217141a948458f6617da3f1ccf5058233da3d0c1bf036d15f63e287c70af91b464d589b114dd19ee1458df28cb30efc1d586588ca3297c7408e870fc5162e2c583aa8c5b24ac45082af928a247214bc8a1128a1dfa0cac7a1032a0aba146c1950cf502ae3d08bd9108a1b44146862d0156194414b8e3284771e840ca823a88a706542294691832a1a420a9c7a1032a054a34cc1950f421a62355c84517b21aaa2c0c7a10b01101e5ec8845080d16ce3d085b28827) (q (ReplayFast.packedGroup 6 0x7760ee8a5a87570eac53046dd90161daa261c4b10db90fb62ab84c284b3096452e439594c60e542ad430b8e8a0c2a133c08f07d902161f3826701920212137c9c104dd20d62458834885f10bc70e44f789ee29523bdc77b14c5217600e8019021d1fce011801f021d1f962e78422883f230420f434f896a0d3a26fc6bf058513761e08035076d11ce5318a6109be137452f848d08e50b1e16382db10cd025e107870d012d1dfe363843689e3137c531403b94a200ec40644ed94be13c455884ec8ed70c74358442f9c3e197421747638cca1402357ca550e2e1aba179c32b0caa0bca3a8ca510c7e2074296418382c6083c02681828e1b083c01981f88d230a4c25d442194a6119c09242138362071c029821280f73b3c03d82850e521d443484349802e004416985c508410ae652d829305722a241a445f1829214720e1c243038605c42f84639991a295c52a8c77097222e201fca550c721404277881d007d1b7e07c80f301ee1f92313c5f3067606ca230ca51125e189a09bca53026e1184094430b8f920c2a1c1c383111d0ac62ea82b08daf025404983648da30e7452d46ad9c4e073a30bc0a90c2d1a3e3c286648ba700ec19140bd915229741b080bc8af322a43bf4541878a1eca290c09500fd147e45a8540875f295c2a98055075d12fe3a38e151c5216d424882b31bfa3844712868e880b18240d943ed886a027c09880c08793015c10c43bb801229521c1c2530b22325c46387e68477295439c821684671efc26a422b8c921ea2111cce10dad082e3688e928147294c05188d2840712b41c141c594c211fc2a6851e8357296c1dc8ad9069104760458520821f32846518a550972295c115822281a7298c51187f2817b1e442188404816b0c1c12186ac815b33346708161046501ee74185d314bd01161298591192e231c22b81ab10be33341f981610af101063638874801300241ce82070d4e298c3b1876c801302b40048041091a02e2020c0ad14c6002425f88a90a0d002600480410912122c52980550ede22f2020c0ad14c6002452980551152154c0228a51125623bc02040458012294c19c80550e190106528892b10160d94383863f0e161a1c05e86c08013010424680ad0aa6002447482ed05c6184453188a90fda217416b873f0e72072c383892709761cf437a829303760194256802100a600e2020c0090e72323c752855311d21cfc0e580ad14c622a47188ccd0b263b3c36f81491b3e31dc1378db3094e1c1c49384bb0e2a1cf40f58e09052625044a381bb03da325c66c8595097e120c26f8e710b6227f43b588c719aa22ec6708835065233a437a830705da04743088e8100ca21a401083c910b600e402a8053180219d40ed8df304750026004848d015a122c2448a631152154c253892709761c540228293060e0ca4112885d0392090c1648611016a154c00c804d004e0fb41dd8355095a1fdc020807a816b01941b787050d1a034c0298423014e12b203dc087021d00260568a6311520024528892b008b294448d880b0e161c5436288f08013154c36080ad14c622a44938715060e0ca40b08d9f199a164c2a98c7703d607b466c85950976251c25f84df140625044fe876b0b62120c7388db305263a942538e091c623b3c29b853b19c233b4681811d1d02002402680551802076c27b8cd519d2090c30e861100ca1794434802107920dbc42d8705078a1ecc23e85f70126080c6f98c8f047500260568a631152249c38a83070a7614dc19484bf09be16c424184bb05261aa405a85530d1a0d541b7807b0376021c123873d063211f4139861100ca0894162817b008a0024185820a80f7154c346837506de0c1c1948835038a06c403d82430592009c032423b917208ea08ec553098613ec10c84b509f2013446140bd829205cc1c7811d036e214405e48ed8b460d1a475c67f0b5521864a0803c90771a1c35e480d913e01923fbc8270b5d1ebe2ed83c5057d0e8e531831907451d8e24388a90fed1c1e3a0873f03ce1892335c171029d0f4e1e9866a8de705cc0db45cd924e00a448b40ad890e173203dc07b09a601f403a821280f702b403d82128dbb12d406f814e81770d5405d83b68c4b294443083648b9b179c30e4517882616d2275c67f0ec512ae41d83c08307060c0da42c583360f2c3d942bf99ea33dc16287e3057e0f2c36e44a7914223aa137c80d09d50776462826f079207743f18838875f0ce425e41d5878e075219bc7970a0109560ce86f2847324dc31240bd8472039a05ac0bd14c602d410388a9124e245a05cca630f820cda05ac0bd14c602d424688a904aa154c25d892701721c5411284dd0b62129c25581c90652090c28b861105e20b5c1d78273004e0254256808706c90a3e2e68008816b154c1478a5300aa119c45e83b7016a20d43b7450794c61f0414aca0b09bd01960cd806503690a3e05e8a63115212ec353892710f21c5447980bd14c622a425f89270e2a137c5058553097602e414a804d03361b0430e82ed051d0a562a980bd14c622a425f89270e2a137c50584bb01720a4c476829503961ce436f83290dea066c1478242852b298c45484bb0aa60ef425f89270e2a137c50585b105261aa419483070486227c28381bb014e021c39e831904e608940bd87af0529141e2a98507038a1464263828f04f6) (ReplayFast.packedGroup 6 0x14b2071c07514c61f2c3e4804914c2122424584ad059206e4528802b08ed036e0bb87cc812f025c2fb407d83221e02038ca5100e21d4a03ac04914c2122424582c90ede294c52880750fee295203ac2ef05e2012453084870912122c164876f14a62944531892f02ea296c52b85530896081c48c815914aa202c30584390d8a1fea038ca51100a230433e823309be12ea024ca5b01b6081c024811f0092038c06d802f040e0bc417782eb05c209543538071125e05640ba807c80e3294406482550fda081c530810d15b2130452a87390e82295c317830f0a7e05940378075096a131c038870d07f60ea41d88323011e0c4a08fca5d124e245c45388ab00fb182c52a404981b60bc417782eb05aa05cc0c582f105d629840c98a5d04aa01240c98a5d01b629841cd82eb05aa0b2414380db14c20e6c16480c905d60bc40c98a5d04aa062c4a0894701c600bc17782e10f8229540bf88030636043452b87fb02921b4c03e81890bf6191c107817b0c5e13fc0ca84f08093294402487c10fe21b143958a548093294417582f101b60e6c01782ef05aa0124103811e809306c402487eb14aa04340bd863f10160524277417394a6031c0668172850f024c307419593fe00f20c9c0db040e0bc417586a70f11062e06d802f040e0bc417582e1123224bc52880c70192294c52a82070326297425d8a61031618bc3a082070326297425d818b15b219d431786090be6065212ac55d14c508d640186770c1d065602b84bc8317298c3ac819306d629720b9ca61040e130408fca51125e04340a487f514aa0654405863f06ca1e14445809502e2186c3f581b714ba1c1c0b940e381c6294c06380cd01b6081c17882ef05d6296c528892f14be043442c81490fea29540c5880b0c7e1c2c52b87851116047c39c86f281c7297c06d820705e20bbc11a80e314a224bc52d817502b204340a487f514aa202c31f870b0c1621ba0c5ca6114be0e040e2854d03160d3a11ac2f105d61e22115c62d125e297441782ae83cb1d7c32f8897021d060e4358171050d05f60f2818280fb16641ed85c50b1901d603e8075041d045618c84e281b705f452880c714a60bc452a811501b62974175817f14ae187452d417f8f9e20fa0bec11505de0bc452a85f1032a031c529817d0e72295c30e8a5a82fb24bc52a863f02fa200c27786af02fe19f43e884050c3223da0bfc92f14aa18fc40186bd0dc605fc3df8a5b0fee187452b4195925e295431f88030e160d943c2867d02fa05fe4978a550c7e200c284860b0e3a1c5c1c7802904a9045617782f114aa17c453080db14ba0bac16a85ad0dae09cc307811514a2032c064867514b5045652a880b0c7e116452b861d14b5036e17882ef05d60b5406d8a51022a295440585030b5602542cd827302f6294452a880b0e0e0e2431f84ee82b70d741b6411594aa296c0ad82ef05e2036c08a415b8776295a08ac73914c6294449588a90e2a296c405844b0be210441dd847308b6297c312870b06ca18fc4b3872702b623240b98887082a045206dc2f105de0bac16a80cb018e03247188a53180213642c881ed001614745308ea50896116c52a8c771b3e13dc4938cdb0b2a036c45688a909b5036e52d8db308220eec52f8e8114ae323431c88270e7212e466b85310436087c0a8859d02fe12e439c88271b66296c4938d9f1c621e2438a87310d4e09bc3e787fb1c1212ec3fb8ccd10be1ffc4a3894117da166c231820b0e5a36fc2d280db046a369c3508dbb0dda05444938df3082616d43a38e151c52124415985d5032a0874264859e832b39c43908e8b1d36103409081ef115e0aec74b8e871cea073c7128e111bfa23146e484690b9105fe5318ecf0e2a1cc413787cf0ff613c470484bb0fee333442f87ff0b6227f44a3894117da118c10580db02fe1cb411a81911b7e1a8443586751b7e16946f984131b4e36ec0ca84bf1ce208ac46246ed8126183c33a446990fa27f423440db982a1bb406d807e82ff295c413817e8a3b0bc4177851c82ff0fa42a4416b82d605fa0c6c171031923fe0e5843691f71c8c284454581a6297a241c8a9090513d652f854509ea13b247bc029123111a60ae8469121206da2aac827065e08c218bc5c1062d11660bd837c822b295c0db8665022a15520bcca61040e14642a58a5a828305e44438459028123d610382389187298c4ad88488f4316c42d6859b14ba22a4278479781e600a44614647840e230a298ca570c8e1e5c182421194c2130421b420f94ae083c5448210885f197c3d0810e86070c0c0c0430d861a14c2106c20d000610ba212c373086210922e9c31901a50ffe03f83fe8803174c20048f394b6119c1bd87a68c8b294c195864489c7288c3bd8b1109c5159e2b3867491d3073c469c28b1c49230e3a086088123028404848bb8486227a367c38708b6146205ac0b5157a1b3a423ca63090e179c42346938df2082a284ca550c1613ba20bca61073a105a267c00914a9035e05f80d7099d0d1e1548509068d19e633c869309a922e652f837b0bbd219e129863884f7090c183827a8d571aac52a47e586f61f92219c01f00321e444548433084d136e26d8a628ed718fc40586bc8cc707b40f58c7689af1cfc26b42c795920b1a0c1c18314ad1016014840487070924331426984d20e0a1ddc3bb14c1))))) (q (q (q (ReplayFast.packedGroup 6 0x173c19181730ef210cc25d412984be06b2061c4c1095d01d652e892714aa18fc12c88190d160df442886bd0e3a0e12027c243009d019e52f85cf01420dec23f854b11721b041cd839d09821954249843300ce297c2e780a108661b04103808314ba249c48b406794a224bc235402f805e02d4528402f94be0dec2a5832b005e02d4033402f94c600bc2f3825f071a074c24940678486028400c8a5f06f611fc276854b11720dc42e7839300ce02842338a5f06f61014103892f122d019e36084b1096a29540278001064615aa027ca5d0c42066c0278278805b297c016820714a6019c0168a5f040e294c0618a5d124e01d2033c82d00e900b65298a5f08de297c2a5837b08fe16e401680670876199c360406794be152c23f86c10142294c2338a5f06f600b400c854b08fe16e427688b906e2199c09e865314aa12d42588a5314be1d2c3b7837914ba066c1218621009e019a061ca530262119c0508a5f0a9611fc45c85cf09ce000413380c304fe04a2027c31d11cd00b652984670142006452f85cf06f611fc276854b1172213c09d82ad064a0494016804f14be0dec23f84ed0a9610d43608a5d14aa098431084c684c312d4258839f0485013e21680c1009e025433a8a5d0d82295404686210b560c74121806681f722d4531826101f515ae233842d07ba0e2a249ca5f14c6124c2f385df0ad5047e08f84d68c33295c0e486a500661bfa30bca630492120a129c253118e1ba43d18380838f071c183860c8c1737cc52e8e83051917e60db85f90ee505f60be8a568c1320e408788988bf715ec0b088128bef294c60086b7011110c663b81da82fb10d4218817c8087296c1b780428347294c19c81a289db297c2a584ec8beb26fc31945f194b6130447945e9805213ba231ca55137e118a2e9c29314ae209c1e48386879f0b141e7819a8a8315bc23942c58a820b1203ac91700ea12f440f44a3894619922e5c5710d750e2e52d84c1071606c20b9ca630bce05ca2e1c7f3037d12be53085f5095d17061c0889888c718dc231422f80aa08ba2d9c63f125e222a2d2cce102c233a444042418482297a0edc1db118e1ba43d188dc874b142464b86e908ae31e446e41ff8b2607fa068c3a501a1167e6eb87468b33375c3c945919bae16ca2c6cdd50f250e2639d83888aff1cec6e045778e5a0e222bacd01111d15ce3318cda8017198c00541ed83da33622b8c1ed19b515760f6800a8a871aac2b9453f8d5615d2296c6ab19ad094e12985708a3b094c2c841db83b615c21ffc3ff14b903b607480ec894b1ef425244898e7e122208ac11514c5140e2e98a6288531ce441087ff0ff5101645a842885a302a416841a5916a069200fc01f080908d618e8234831b09140c643478b460d1a241c82b14c512062418a62870712041c14433916a10ca27dc5d10c2d0d0e4008a6284c7298c2e2826307ce0d0a1a6c34d14a1079e52e85f303ce17a40d9446394aa200c47d41ff8b2a07fa1cbc66303b6164422b84fb0c72140c13687e708c507fe1cb81fe8a13076c2c8450399b6335c10f44ff99c2058416c4241831e090227dc00b19b616521b8ca5f08fe0dc20adc4ad02b513de01a81b489df24bc03a44eb8a862952272c73914a90a46393829089c72974218871089bf16143ce44d794a6015445e40bf86de02fc21140d189ae034426844db865602a414d44d9902a156226ac02100320c1c0cd808d048611f2263ca53018e0cac3d8409994a6031c04c427d82ee066c13e44bf9bea29742c288d28833294431f878481230a9c21a8090835b179c0d6404394b60f1c1e04035806a010c20c44bd8eae1e4453144af94c2179c3bf44a990ca36cc2bf447594c2074c23a44a58e8a1fc2110c00914ad064e24985e7032502e653180b9164e08821c9ca5f030e13ec1c944898f92209c478419384a2064a1a5c09306950d36337834c87b70c7440182f883270f6c0c9446f8656152c23785cb094911ce1c48d9f0e5904ce099804b025d11a62fb819b07bf0f1c2a043a990f615da0d2c3df11520ea40d2442987be22a4214843514b90ede52d837507360eda22bca57191a12e41bb43978d7615ba1c7c68f071d0d0e1cb8aeb068510be103851a82b324bc0ac4415918219e2202c019004213a21e1c8670ae90ea62188a5c825704ac1e1437194be0dc427c84ec872b22d43c8881e871316946d98dbe8693119c054837506910e06129845686ef325c463436d94a224ac275434f8fa61f7426a433d88b623fa189c5ad113d062e50485cf14be256c0c542f1812a1c4a177ca51070a1ad2175c321065a29b2172c73914a903b607687b311d90b666768d02830b298c1ed818482e7298c12f8172805f298c52f8a610926179c01781d103a60b9416c402f805e298452f854b14b500be531825114c629842f38a5f092610dc01782d91172296a170cca119461e943d58a6e85ab1ee4217425599c208ce66681610839083e3ba802d067906562328a6c832717043a1418b8ba2171427241118d2a04420c4c67f005105fe52d83770f4d05ce53185c30729047e1d7876e81c7296c6d987e10b5101d648c8b1f122d012603a87e90fda012407181bb019203345288a5302e61f244978477005200ac48c850b0c6a047a0b9ca63090e2982071c04901c6121c5304165895212bc139411f8d86) (q (ReplayFast.packedGroup 6 0x323463b83810af62204136873909aa090c71888a9124e1c5413787a11d4a22ec3f08d9f0aee0204406814d002e209c39887fb0eda12ec34884291c1236cc0138941128e01dc418820b180223840228da71b7602fc0098a5109aa00b430b88a9124e1c543d088bb0fc2090c1838081101a005c6d98d9f18ee2fb4024882514ae295425c8c8d029a1a4403b8c01008a369c6dd88c50e6238240b08ccd0a3a07b422b86bb19aa0e042bd88811062166470a85eb0b261654136857711c216fc7188491056609bc21484bb128e2504105876d1d4a0b74027841110a2057c74080c3137e256c50382f1080e25e2061ce71056221546708232817f0bfc0e880991d9e13c424089fd1ce21f641f48153138a15841e48e80816f297400085ad00ea024c189834b0d8e11f430782ff054613042b3832d0896009c2a38065064619cc1b086b88133121c2e288768103185c454802d0026294452a8049060e209400280810eda013a040c01314a2135400e885b08820dbc6668bed0a3a07b40248307104a00b430b8a5508ae1aec2c9859502c2335452b84b9191a31dc1c0857b110209b46cf85771152249c38a87a111761f8475282431c620bfc0e881d30ace37cc209876d1b6620c446d85b7013206ec25688df1d9e120473885c7016e02044c48e8119c202fc1464081805a33340b086170092004c5288307104a295c52a84b9191a2fb463b83810a3a115c66a857b1152249c38a8ea509aa1e8445d87e11b3e110412182ff03a2074c2b38df31c6236cc0f686bb110220c446d836f0eda02640dd84ad11be120473885930b2a09b42bb84130b6e171c05b8ecf03620d7434884bb003a216c670889911b2369c6dd88c5051a3a042a5808113060a3c38280430a76174c16282d114a502fe44c88c511b2198205bcecf1c62034c6708e091132385446c8e291b4e12446dd8721118a114a04cc8a90d521e84493873d06320c2c393829102f609cc04384ad036203441ae851509a60354382404f9152249c38a8a570e720cbc19582dd14a611c409383ef009e1cf203bc0a9065604ca00bca5308ce0262009c0c314ba005c30b80c314ba22a449580130e2a1fdc52a401794ae133a009ca530c2e030c52e88a90c460cac02480a90246014414081f51256090c01681750d521c543d08017002606ec0d98319061608940bd874f017e295200bc02d0c2e22a449587150f421aa40ba8a530c460cac02480a90246014414081f5048612b452a880b0c7e02dc0de80170e7a010403b40b78362237c1ba848101f6140c0d9831904ae08943b2817b0db20a6405b84d2817f00b430b830b02f61e8414881a706de02fc573848701ae140c21140bf91be140c14c80bf09a503ee31f880b00ee19fc09c876a8187185c1218049000201d40618207073a130410181bd125e05d40ac8a5709ca06cc1d4883714a6015c46640c38c2e02140618a550fee24bc057871481870004024824300ea1b1c529846701520cac43a84cb02460a0418e830900a22954256853500b502be45f83a907421fdc52a40858002012412180750d8e295c2a9844a80eb029c1ee811c80db02842dd82b50535019e10d8127070a20ea02dc4370e4a1c2c2a78144809f295c39c80fd0e4e0c2c3e485490eaa0c52017c18709e500b652f837b0a9611fc276802d059600bc02d804f005e297c1bd854b14c6179c12f84750925016e5298467009602a4095404f9c6200bc52f847f0b9e0dec1c9802d0fc2152c1b8810f09da0b2c1208c8d0016295c27a804f14a22fac35b851d1b66137464b829308be119423388c700d230042b9887b10f23a9436080890b2a367c0a4853b096e22cc52a8c77015e39c410f82830b3a2204071883111c2016c45488b5118200ac52e8df51c1218ac24486af051604a42da8d0d008a181c767869880b7297c23f837b005a013c528854b125e00bc27682cb09ba0a4c48d404f805e297c1bd847f09da00b4165854b009e297445484dd052612ea013c1d3004d013e0178a5f06f611fc276802d0596152c45c800101060b2436380270ce900be52f847f06f6152c45c820707360e742608655014e124c017829300d2294404182c903e229744938916805f297c2a5847f11720dec276802d05960e6c26080a7005e0e7432a8493040e173c02780c900b6294445a8066809f297c2e7837b0a9611fc45c84ed005a0b2c1cd84c1014e0e7432a8493005e081c02780a707360e7432a8207010607c452e8927122d013e528892f009e29742178a5080d324bc48c4067925e0aba027c80f01f60aba017ca5308ce0cac3b781f4805b00b40508a5f0b9e090452b837b08fe13b41c9854b005e04c452e8927009e209c23f854b08661c5423584bb0d820b943bc84b1096a1fec034806d14aa0c743e78270809f298c2f3825f0276124a017ca5f005a028400c85cf0a960dec23f84ed11720e4c03384b1096604f4219802f06461de425d402f94be367c68685cf04823234005802f18020e942b98595077e295c0338a55097231dc46e88b3043e15bc2bb8df308260dec23f84ed096e39c425984b5096205240168e311d4a02843af80190a9622e41b883d70866013c26a807502e6152c04280c282e73b3c5f682691b4e15fc6d98dbb0b3e182c2548ce1081d04f62a58a6304c6030a09dc39d08e904c6050801906f6) (ReplayFast.packedGroup 6 0x294c52d85f1014b0294117405d88fe173c1b984f900b904d67408a5f1c12077c2c181cf1cea3a1c2d0840d024207bc45782bb1d2e19447498e9502a61622092c0ff07ed00f601e8838823b04d4092811c8267197c3dc813282fb2504491891882c738240b1417385960fb20b1c5eb002e38520afce090b7a16d470a828b1be603ea00bc0170b31055e60b87031829054e4da85110ded053670e8e1f026e03fc223413d814210d4213413b99ee0aac67a41398046008403340ff81fe04043d44109820a04243d441378032006c033413598ee094a099c7d7021d04c66cf886308861662036c06d039d04ae0338854824f12a46fe40bf99c202fa092c52d18ed048e2f1828e823b33a405c410b918a1662083c8d7018503f632f840281f7369c01b40f59166079429640e7935a14e205fc8b3017d037e459857a81bb1d7c033409f94a6027c3b48124806f15fc01b40d784920fd2024cd0d009101e612f807880c3018427b40d599c2058446740d39096147a068c6f90eba1c0410540c38d3e167a060c1610e9102fe67480b982c2204a040c081039d02de52f854b06e102ce246847f0a8902c623c8e091c2102be52a8803047502760a481c4813336a4221408f85a60c5a042c8ad1152156a040c4df097d01f61ee881080ef081c48c407185fa2af417c405d8a9a0172037c09d053d01b670481de80cf1f8452d405b802e1642029c25308ae31e2027c37b0b9e119c40d40458972237444c4043854a20a2020cc8d074900f616a8898806f167c00bcdb31b75004e19480c9063d001600985e7000a2974403802d0a0e37cc7678a6305da0b8c16b85e10bca01244938715090213c43d08a0313fa036c01b84d514aa00f452a800914ae3a946668c7703d607b422b86bb19aa1ce425c8c8d124e1c540b080491c62007400b814d0e621fdc413876d0d2212ec6d98bed00ee25044a3838118020fa42bd8397008a0c1444080e311ae0f2420982550d2d00f60da836f001200b43b68691097600f452b8739104e25044a383e9060a157c02b819108d206aa01eca5301520a0409b803d03020c0c2dd843f01d900f62a38042806f00b400985e714c6001452e88070a0e249c38a87a105da0b5c5288037012a19fc139873d02f60c2c1108a54806f0d9452a400580260bb41718049000a01ac01b80750ce900de52a80130bce2af416b82ed000a294c23380a905c601241188037007a122c0b581bd00ae135c52b8a63005a1ce4020864506de013c0d2830e809f004c55e82ed091605ac024800514a602a42f38a6305c608c402b81bd05ae00dc01e84d714ae1ce4020864506c20a0409a8137005a08d42f085e5017a230c027817b00de13ac3db879b0b76060433385470a0a0752027c0530b76062c02740538536134426980df0ccd013e33384d080832944285804e807b183c36b8a54806f001400982e30092294c05482810462012c03580010bce298c17682d7157a1f043e587c9066a06c425685ad050e060c52885e900b5009635f86bc800b295400985e714c60b5c1768049000a009401b803d050e1f04334883514ad00f60de80710c1e1b5c52a40378cea159c1ee8569012a0d9452a4025800201d4101862f14ae17cc52a40058026179c53182ed05ae01241ce8027006e16b406d84e906de0d840028a51004a00f434685790f0e0ffc36b8a54807b154c52b8013000a29442f38a63125e02bc38a87f714a9009652881b900a6295c00985e714c624bc0ba83a10fee2952002c01305da00dc024839d004e0b5c2d680db09d20d841b780050bce298c2f085e5005a0d2c05e8a55012611f4151802506de0e742a9800900a6138c3468786804b01040128691007a295c39c88270126116c2a386730d06041c11f8157124e019a01ec03d0db501061ce85e10bca1a4425d868d0356151c162403d80860b1201bc39d0026179c53182ed05c60b5c55e85e10bca012401687c101720104278830f00fa00dc00985e714c61f3c52a403794ae154c029803702fa058c11e8a550d2212ec4a0894701ce00e406e80a1011e02041fd836300da037401e80b3029629b201ec9ff140a00f408580c1125e02c415b83d1110e26e4226866d10461362040c08f01ea030405882b50ce501f602080130bce298c528807d104e1294038407d802600b40208049073a294455e8a57006e190440285e714c61f0427887dd0681010601680130bce298c1718abd0372230418c802b00821f3c52a404194ae154c02981f900fa2952009c049005a004c020824b04b62b2412e825f14c602e452e867500d602043e78a548103010412e825b09820b9c52b8553089501ae52980510461016e23384db00f2203c03587088083004c024861700820e7404081bd091607440e18a5700b61f3c52a405b8092294c054832b10ea29540278a5301ee1e5c23388928083012400980410102122c0e18a5703a214d430b8a550092200c3e78a5301520cac265887505020c2402d40818c2e1f0401680990172297403a86748083004c30b804914aa010404080130c2e1f0402480850c2a19a42aa805114a502063108a5c809f29441b2892f0cfa1cd2020c011001a071c0208a570f9e294a009c0490486004c5288307016e33340098bed0a3a07b40248a51060e2094016861714aa115c35d85930b2a058466a8a570972))) (q (ReplayFast.packedGroup 6 0x25413a82a709fa33840558267026236cc14282051bfd04fe09f820903690376529804b0286108201bca610c2e296c530803701ba09442cd847f0a960e0c0c6830d07ce084203cc07910c504d61b1851e82470aec41c40dd97d6147466681ed00a61aec10d8cd50b4a09b46708ce902c200dc52b8a55097237cc5308a5b191a38c406e8c7705760e0446c83890826367c7528731024503765f58c8d199a296c5308df314ae295425c803700a6335428e81ed0d7616940b08e310486294c601821b04da367c2bb84131d4a31dc67082bb19d2236406e8a5d08f2367c0b08ccd17d6014c66a8ce119d223646d3851d03da1aec2d28df301f6086c1368577082638c452b84b914b632340028d0d1072218c6fe87f9056216146d981c08247369c6d98dbb0afe37cc07d83d714ba39c470480050b9e34340ee8dfd02c638441618491050d03766cf8da70afe03ec67083d71ce2382400285cf111a343441c88631bfa058c7088491056208c41698868815705846708ccd17d620e415d403794a200dc52e8297026901e646280dd044500de52a8a5714c204d4529820d1d4a0cac0b08df317d6147466681ed00a61aec1558d0d0ade07fc66a84b9191a31dc1c085fb0712104c12884870b36300c52e84791d0239c452d8ce101aa36a401b85b71b3e218c6fe87f904d638c424888410bb236cc0e085850daa39d40548725061a048c2e28e870b4201e408687b50cb214ec29b8067015608f2155ca61000a296a09fca53027e1df20e0cccd17d6294442a8205021207043c688d484cf369c15a420d9b3e300c52e813508f23a0452f8a5714aa12e46f98ea505da34347188beb0a3a33340f680530d7615bc6d98831043616742bb841314b633546468ce102c233a440982fd1b4e083415a8dfc841b39c42db87f904d62fac528849104ce21047498e95136614444da81bf08060aac10642ed94c2001452d42e791d6294215acdb31b760bb20ccc199110d07be0e081090805040e08185fe826b29745f5851d199a07b402986bb14b6298452a80051a1a15bc0ff8e091d02295c25c8df31ce233546468ce102c233a4409838908263a94718813514b6298452e80051c623a946f98beb0a3a33340f680530d7634342b781ff19aa3384674816110260e2420982431c123a0473880a9057620e46d4857f006e08942e38d9f10c6058c0f78db30922171403c88410f6a019c15a413585ce03546d4857f006e08942e38d9f10c6058c248884118ee176412a8134861b121c0e981d111bd0c2e4398584861327f4436430384ea11f418e84588207040c20142ff86ae298a102cccd10aa04e409b80670fc6081217ec8db018604e409b87e310250be63b7806a8577323415d8a5684ab2fac12a8a508587333406a824302c233845f58a5110aa0b0c63b825594a6300412a42a58b6e1b542e382a485db33345f581dd078508163af820485d737f403d42e797d617dc52842e5982e30543af86fd0bfd069e407836f034d0b8e666865d088204ec30442dd8d3a016a169c4a1040907be7408a5f1c1239c40f742c38dde0b0a162c16111010b0e3da80668577295463b84b90b810aae04482ab0b0907be0b18dfd1c2207ba15bc1570942111a0c6c1d1031909763ad8139026e097203dc585045e124415b84790b6e1b5403d42b79c12057c2c185c70d5a0a9673a82a480f7171c03d425d85d60eca0f7c5c7092221042ec824b03ea3a4c74a81ef0a2226d40f286f704b90ad62ec82b4850f08c423c8286846338240af85830b8e1ab411842b590aa04d2158c4911ce216dc36a826b02410ab6250822284fb193c24882b30b06162470886d50469095635b8204846b39dc11a83d704a9091e73b823504fa05b411d82468557035442a42a5846a095611d825484fb297c741827c853f1b8c161429b87ae192a14ccda71ce238240af8163051638442e384910daa0482148c28d113904867388e75046a168420681e5024207ca146c243079a04dc18084e8850f16dc36a85c704610a16145826680a71474029423f89220acc11d88d103ea3a6c11f81f284d33824145826885070d84341424183ca07ca106c5d9048207d47498e9503de144410681e48503369c0af8163049509a62da826884fb176443f426f830e09bc53042798bce187a138c0c7068909be12f864284d3171c131420d841a097212bc5b70ff209ac12b425583ea0952133c5b70ff2092a07fce1101fe2272120c5d9048d08c673a823b046216840fa824084c7193c12b4121824209862ec823307ae3a0212ec6d5081a39d42d0425b9cea08c212cc2251c22171c11082578baa12440fa884104ab07cc74d823e8497171c24885d51082091e0fa8e9b048307bc11fc40d03c908f62ee8e9884770a142eb4235850a3a32119c7210bad08c63908e8c845f385c71542259c2a16f2110ce151c55086e2ae85948017002c2ca41f98b2616520facecf08a907c6767858e83cb3b3c2c541e39da211520efced10b1503a607481e283ab100452e41cf803609f2076c0eb01d903d60ed80f48247153c09140b3890e02ca0e3c0f308c507161ef83ce830717840c140d781ae298a013c39d004d01d61238074835706ac2a141c38f8e10520c6c485031906ae129852c8317104c2db40d18d261bec068418794c2001452d41838a76169c228830c8303) (q (ReplayFast.packedGroup 6 0x33345f5805319aa14740f686bb0436323452b84b9009222a428d862308d605e475283c10a6e367c3d78c770b3a0e04102857b058a235c1c482dd048600140e28d0d19c20b4406a8c0104aa226c07b8dff053237ca024ca57006a00dc52884b90bce298c3988e091b661adc718807914b633345f5805319aa14740f686bb0436323452e8df5051631dc1c08161000a013c102857b058a343460088d7018609b423983f305ba193c6d98ea50562367c7088da71bfa36ec0ee403594aa33345f5851d03da014c35d8a57097233546468c77070215ec162803702c2179c102821b04da0e240448a5314b601e471883d71d4a367c6d3857f00b603cc6f9807b01e637cc03c8a5b1b3e3a945288a57199a2fac0298cd5006e05842f38a63191a0e04102808914a60e5405582430972300c4978e310a960f5c07b8d0d0092202c1b288ef05ae1c5423582e7012a00d428180b7108501ee2338005015234343f28db31b3e369c6018ccd17d629446dd804b1c1203ec6d3857f1806294c7388beb14a237f40b1807b1c220ac470f865d122217fc42a82b70c0d012e32b88c5009607bc30340f799c236cc6668beb0a3a07b402986bb19aa32341c0857b058a03ec10d826d0712369c2bf805b1ce2035413381c105d503ce03c8a5b031a010a044ca5b00f229740c6804280f300dc03c8a630bce298203cca611d4a2954528803700f2297471885e71be6296c6668beb00a6335428e81ed0d7603cc14b8db302c2001468681ff0ade11cc2098ce119d2204c08388d7011220e415d40f397d6147466681ed00a61aec10d8cd50b4a09b46708ce914a605846018a57097200dc03c8a5d100e17842f285e71be6296c6468c77057623641c4841301e629440558e31126e3a0452f8beb08f236cc08380f71a1a202c38a82e7074503ce0028d0d01e503de1c08ce11ce2035444d8dfd04ae1fe4749816f05621b9418540f39be62fac28e8ccd03da014c35d856f03fe11cc2098e091b66295c25c80371c62179c52e8e811ce233546468a510702081408388d7044a02242e38607182e30540ab84a10e9a1d744588262811338246f98a5d1d02297c7388da9113637f40b182591c223a4c74a8153056101e65308a5b006e01e439880051a1a05846668beb19c2179c7188ea50a3a07b402986bb0ade07fc2398cd519d2204c6d988d705ba3a0452f8e711b3e0aec6d38839113604c414c82690b0237fa028c00114a20cac23380a904121dbc02883270f1e04ba03cca5b0112122c021404b9b3e369c6dd8078806b294c025803506a9022652a8ea5006e179c52b84b901e6295c25c8ea514a200dc55e85e70b5a297c52d8089008603dc0de8171116a02ac09684d102b204d2079cbeb0a3a33340f6805314b6001468681ff0d7615bc02181711b3e15dc0b08cd519c233a44098da70afe016c1218a530e4a00dc55e816b1c6217842f285ad1d0239c407b826709a2005c134816f028e03ca07bcccd17d6014c66a851d03da1aec2d28db31b3e20c46708ce902c2296c0028d0d1026369c6018267002e086c136847305ba090c5298725051600dc55e816b02e238c42f085e50b5a3a0452f8e71191a14dc63b814710e603cc6ff84d304ae1fe474a82b1136a06fc2c3408994b6010c52d8547006e144c6668beb00a6335452b84b914a6300c12181611d4a178455e85e50bce16b4646817102d613441b486e501120814079cd9f1b4e296c6668beb00a6335428e81ed0d76169410d826d08e636cc41882dd191a300c044836119c2294c1218161006e38c42f285ad051600143928d0d051a0354133813110aa37fc3fc82b10b0e31da055c0f701e611da021ca530656000417c8208806f2fac28e8ccd03da014c5288a5714b6298401b80ab047a29540028d0d03fe1aec2b78d9f0aee335425c8c8d18ee0e042fd8da70afe016c752818d04861adc2a585ad1c6236cc1068c010496218c0218a5714b6298401b80ab14aa294411e863f125e061423f854b116a0abc103844b039a1b0429d853703a60634121854b0b5a0dec03a867505b6022c14782750605010e00081290b9e088c14c808b07ba37fc021813d025509d60e284aa841b294423f80050c7e152c106423d94b6298401b8a5301560634528892f05fe08f40e982088497058452b84b9199a32345f58ce1083908f61ca846b082102ae53080ab108d08c6528863f0872238c17d42238d8e0846260844a841b0004528892f07f21b1c2258211040e0934034878b0d92238a104c3f90ce9081625c857b11b2338444c40ab8156295c52d8a61006e295425c8e8114be33345f5805319aa14740f686bb191a00146868db318ee07fc2b7838108e617ec46b82dd0e6229446d988d718ee3a9452a863f125e090c71885ad1c1204a414585b5040a0c7400f80db00ce367c46b8e711b4e36ec4628281053213f46fe82291be908161458beb0702294431f892f1c6216b47388ccd0c761c2c20c83910dd60a2404a80910496010c033864f0b1a035444d407580ea19d20a1c00307aa0c7427440ab94a60cac6018a5714a2296c530803714aa12e41218e311d02297c2d68e71199a2fac0298cd50a3a07b435d8c8d000204a400283f91a1a1b1c0ff856f18ee0bdc3c58381019e1dbc18e85fb095a05c40b583891b3e24bc31f8da7083214bc752857f00b6) (ReplayFast.packedGroup 6 0x55a0bec17d14a105fe194845c82fb1a1414f417981a61eb2052c179014a188452a417994ba06b45304177828e12420b7c5470a6e1b020acca510cfa1aca0abcbeb14a2231443182e5081d054e2c288e8828f0a2c3fc4145851616da025cd9f1b4e36ec6668beb009629420a0c2391be9029653080a50bcd04ee52a89bf14a218fc1c7885303310296052848314c1008663b8a551b3e21cc42a87f30cbe06fa00cc019004104d652a82ef0e3e0df2052c0a514c104161e6875b020a0c0406d41058eb604e414640a5814a166c41a84870bce296c20b88de820724bc4198888814b166c0528a61090e040c0e981d111bd040e00e8a5714a224bc52a89bf0c7e040c5298105035a2982082ca5d01a2215c503860112c61c6439b85f502821402081c0a514a229544df863f01fa0df438c80d1035a298207ec31d10161e2a068ca5d043a062411c40a58bce2982010c0210c062ab4438407982c233846668beb14a23004318853f1196333446288630272042403c409d8652090c308408f8ede126203bc171049a148a030cbeb00c21d7c6668beb18ee094c66a8a550bf601dc082813280ef33345f58c7704a6335452a8a5100c203f42fd4051906a010a026ca5b06f6188c1e040359b66367c0598da71b76300c6668beb03ba01dc3af853e803b04d40288035003a22a4026876d11e501360268137003600645f5851d199a014c6cf8a51006a296c028801d077634341df80e31b6607b463b86bb0ade20c44708937013a295439880d114c2165c2cd8251014a179c1ce808e81a33a9471886b710ba39c4600863100c2369c0af8dbb0b8e23140b1849102420354079409d94a600d452d80510b2e01ec2f88a6080ef33345f5825319aa33a46cf8a5b14a204b4462853f0212040a026c051006a296c530847f0093030c0b9401d94ba04ec00e8a5b14c2001200eca5514a200d40288a5d01a2051452d873114c2064c752828b06f6382435b8df5026e36cc5f5851d199a014c6cf8d0d077e16a42098e3107ae39c40f68077003a119c60080610d7615bc024401d8bc217940c9828b14b60dec09b8db30a3a333402983bf0b52104c2cb804d003a155c1eb81ed04320ee426083cb057e0fe463b8c010356036435d8881009101de53081c908fe24bc52d804d0aae1044419809d00ee16cc14986f0828b00d40288a5b14ba29840008a530662165c3b781808277035c5304049820e0122068c03500a2030c028803514b6298423f81728187173c1218329031e0a9c15040b794b603343b784c102fd01e616a80d480c3333463b81ab02c2204a028c0b700a2298c53085e680a302dc53085e71d4a294406889371b3e018435b8e8114be36cc52d80351ce22fac28e8ccd00a607b452a8c770012094c6868abd19aa1aec1df856f1c620a5c2bc8473106238244a389410c0201e46708161106a090c1948ce9102618446d382dd1b76057c2e385d503ea07cc0f2840d1d3621042488163025a231429f8137180221a4028864f1be6030a068c0d114b6001453040d194ba0a2c6fa8d9f17d61474666805303da31dc35d859d1a1a15bc23984131b6620c452a85ad016e294403086b71d02296c01a8e7114c23a942f385e5157a38c43988e0902c220d40288c0103560bf440982690c9e369c7498e9502de0ac46dd850d0a1e14441488e10816f02dc52d8035049a093c09540b794c202dc52d8004816f04ec5288061006a296c09a8a610aa6072422582070d4e37d452e892f00ee251c0be8e311d4a2fac28e8ccd00a6367c68683bf0d6e3a0452f8db31ce207b452a8c770d7615bc2398831082602dc01a8a5b026a29842a981c90896081c353812914b902de068826905fa06ac6008835016d03465288e931d2a03444d989b5070a1d4209dc06114b600d452881450276129c52e41458e62018209ec8c510c604e408482d50c0d04ee5318a61090e0dac11583e307c2081c1d54135908e2982096cdb30aea19840ee412b94c2154c0e4821081ef384409b889c81a32944068883d041503ce7048d9f1b66296c036880910aa18042ff40b3999a300c05940d9999a076c66a81e1035617ec409822d0bb502ce0ed8cd519d204ec40940a594c2154c243827880c301844238a6081470dbc0d2406180c200d453081c880c336cc6cf8beb0a3a33340f684ff180631dc0ed8cd50b4a20c4029859d0aee295403080a5006a296c7388a611d4a00246fa841314b629540048df514ba154c528880b0c7e294c19c80551d02297c718892f08ce1c2c20c829d09fa17fc46d826909de22d41038715007216bc05987390eed018601a806103922982030ca61006a296c5298835016e17842f28a51125e154c52a863f0486029419c805508ce028c1aa80bb038a13ec0308a5b14a601542338a610aa620d4051835514be16c42d685a314ba22a435484e1091a0c6428c836d01b205140d140618f8605dc03083b70edd028e5298055073613043b780a2816f29842a9849908960e6c3b740a58492166c01a8a5b14c2179c2438835082e237a044c60710a901ee5298331019a0292035c0cf00d501e652882890ac6205c40e820a80a707b410d4035806a2982024cda70c9e36ec24888c511060a9201bc43f068d00d652a8a5b00f200dc2f38a63006a2944398837b125e36cc718847f0a96178455e85e507ae)))) (q (q (ReplayFast.packedGroup 6 0x295c55e80a514c63824497801d137e0ca40248a5f1d02256c01f8029014a343452a8c7700de294c6008a511b662fac64786b71b3e0e040308da71b7604f4718851d199a07b435d856f1062058c02983bf0aee016c0af804914be3a04704892f0c7e013c18e8ea5024201b440485ad0452007c044404f9b3e31dc5f5838100c2369c28e8ccd03da1aec2b7883114a21adc52a8dbb027a058c02983bf0aee016c0af8e31125e1c2c20c8ea50dd60484048808900d900fe52e8df301a222a41f583090af212046fe87190dea3a94510894102ce384401f88b1013d012652b85530c320122021ca6114b629440528a6300520074034804f14be01fc03a8a5500f6294404780fd03a2010a047c06900ea0cac054804f1c62119c03d806f1c120a2c6cf8d0d17d614740148ccd03da31dc35d856f1b6620c402983bf0aee007452a89bf14a218fc1be871f125e10643d488e10b6a1c2c06e852f014a298c52f8ea512b63a040518ce1034e02cc01a85d11b4e058c09d81210c5619fc404407f92b629544df863f14ba08740688a070d0e01fa027c06900ea01bc5288029003a0294531800388ce24bc52a89bf0c7e0cac054804f0b9e0e5410e80d1012e0384236819f00060eca03dca5b005202945318a5114aa01a403a801d011601cc07e81d103a60822039ca550be629444df863f06fa1c2c38c86c9005612ea034ca5b14a201d452a8a57039203f4385807b14ae1264198811902361b2452d871b00d2154c41983b700e6023a03aca6114b6295405584b900de34345f5851d005233340f68c770d7615bc6008a510c6201846cf8da70afe014c1df857700b6057c529801d014a298c045807514be3a040b68ea51b6638c40628d9f005234346008a5118ee2fac31880611b4e36cc6dd8a550156029452f8ea5003a3a0425c806f0a3a33340f686bb0ade15fc02983bf0aee016c0af8a53125e26fc31f81c906521b74118837d08321bac38f87a90122231406a80b6818b3234025802102c601b411f40b781e6058c090408b94a224bc52a89bf0c7e29740688a07045200b44b1807f8e321cdc23683370bf101d66cf80291a1a30045288c7717d618c40308da700de147466681ed0d7615bc2bf8a55015612e452986b700ea152c52a85f314a200a400e80a3125e26fc31f83290dba063c1be852f026a18ec0bd871f0e32067c0d08853032e067424b81b30a66040c10381bb112a12541de81fd042501d6646860710c6058c02983bf0aee016c0af8e3109220acc0528a631b66173c2f98e09003a028c49789bf0c7e0a2c752802d12b6008403680b7048e07440e981cb0b1201f433a80750cf616b42c181bb0116029c1678df5036601fc2128a0704521c640a185f8804300a45f58c771802295425c8a5114a61adc686860702c233346708020816f3a941458e0900da02da055ca5b14ae154c0558e8114be0724647806f1a1a2fac28e8029199a07b463b86bb0ade3004528863100c2367c6d3857f00a60efc2bb805b02be294c35b8e09003a29540528e311b6636ec09e81631d4a048440488f5089502de12385890822160c10381408157296c52b854d0c32012623f804880df29846cf8d0d17d614740148ccd03da31dc12986bb0ade36cc4188a5b014a298c45a8a51003a29544978053077e15dc66a89bf0c7e01bc52f8e8112b6288c39887290ef638c452e8df50b623384209816119d200d417e8dfd028a051c05586e11d4a081c090815312ea25dc4b8888706fa14f418e8201003e036c03383d31236215415c81228157294c52d8a570aa6015423383b7023d027e36a812080df02ac1958a51014a298c014801d00de027c05483f914b60dec233854b067e0e2c260849506b613741d9406f815601bc52b40ab814a298c3988a52814726fc42683f080df029453188b514a21cc437082070392296c52a854b00aa0cc452880a3031e296c02a83310392152c45a892f019a033c48d84670eea184c05b80bb06ce01ba051c32708ce1c2c05d813f0b9e06a2037c16900dd027e45a892f14aa26fc31f8a5d01a2192404b87190e6e23e43b1409794ba281c23d40899b3e04cc2ff80888053296c052802914a224bc52a88190c7e05640518a63116a298c0558114805300a452d405d9806294c42e82ac805302945318a550146017404b80a908ce0cac528892f103218fc0ac80f514c20cec0148621083214bc52e8095000205d423b862b03661e4410b8237037203140db8675095a1b1c3fa816b013d03d60c28a610002047a03dca6114ae0ebc03d812a812f02a42338a51125e295440c863f02b2298c310872b14ba1b243758a610002018c313887900d1018e1958a57075e01543b7812e80bb29545288a530e5620640be8461014a298c051892f0c7e056418d805d0c4e17cc4b288bf06fe0d0c4dc849a80bb29440528a550146294c530862114ba0a2c7048df51a1a367c5f5851d18ee094c2b8821b077e300431880f5043e15bc2bb84130b6a1adc52b8c8f065207242a98ce1023a369c07d864f1c6236cc6dd8ea500ba3a0409088090302197c0ab405d94ae173c0c7805d00c6025a051c02d14c1027e528892f0c6a02ac1a680a301ba06d404f840507620ed428c411f823e295a090c491056608fc0b68120830b24bc5318a5d0d1622a450586a90afa13c20c0c8c50b86) (q (ReplayFast.packedGroup 6 0x37cc52e864f044203fc0a84025805200945304029812e298405a8a52804b001c52e80b90bce00940008a5714aa02b452980af01510096530802d14b5008646e8074800f298452d8005000d002e3988a52800f2984003800b0e6202d4529400b81ae2982003c00714c2001452d4007800e294c05a8a60800f02cc53180990002295c003833b14a9001e0128a610166298c68680990002295c52a8c770be600ac1a185d11442286c00380b51801001e0108e711c620a2c04c8a630002295c2f9802b013e37d47048d9f191a07ac25c837700160efc2e5856f0aee145c2e3831b11ba02fc07d80170922022436a8e111b6629840c18d9f0cc222741e68139026e172401480071d020c1c121803f04ba066c1918068804b000452b80250be62952014c28b1c12145c418866100fe04940454025813202cc531802b013e37d452a8a61004a02d460040258166298c04c8319097600945f68d0d18ee12ec6d98d9f128e25040008a5714c602644b287ad09e228144ff82e10082323403c88dd009615bc418800b077e15dc1f48319004239c4718834f0fb61f5436686bf0d96338405f8c170ab2103c07d820b14de01ac4e28e8113120e1a012c92f005219f440c863f004902ce0948a60804302640008a570166298c4ad80b7057a21240158020816f02640598a6314c2000452b8a550e4626fc19d80b70be602d452940b794c6256c504802b09e213843e387ad0bfa213437340b38252298204cca5b005a2982035c09900a201ac05940af8002295c05780c7016d02e64238a60816f0cac12f863d07b6072c10b40b382ee0292054c00114ae02a405680b514a502b619d88a1124e1b7c056833b1142249c36f860501a6189a056c7c702f102a652d8a6304be121c45089270002295c09485c505be00b417483e707ca0c44363873301520434197832b128a14c40a48737015a04443ef40b194161a240e181e6815b249c43c884b022d0076529801d018e0cac3c1834904ca14a4078842a80a738240858053014a124400b82211be62292055ce0905162242054ca53018e007417940a58b8e0182000c00114ba296c1378a631152298401680910f8a027a051c7f9016208ba03fce090a2e03ec03f40018002296a050c8a9116d000653088350001027e53180910f8e173204bc73114c5000653081870652072400082c9063d022603d825b1d020f5c044409194c622a414a4061908208cc030408b85163824085801709220acc44e808a80e70b8c01e88a280db03ec02785c70baa01540f981e500ba01b4420403d82720424039803c80ff171c03f408f8486211203fc5d5002e0154248807f03e5022e70886d500f5022611d806180ba0184120407b91a2176402a81f303ca0174031807b0cb501fe0f2884100b901ee14d8e70801715cc0054079886215ca03ac0df017101ce09c81370fc501b6248864f04420b8c036401d86560072028c099024d013602687ef00a101be1eb8e810cb501b604c81271c2101ae145804c80d303bc07580e880c73a7447240619d3607c202ece9b11c9016e75281e280ab3a940fa405391c20892028c5910449013e2098224809b16442db404b9166087a024c4a91bfd010e1118a60807f008c0e7403581de03b2014c7c7083d008607c81c6803f1e543cc84a2803b01ac52940179c120a2c32740038486061c5308a5b014a298c014801d0086007c00b832b1b663434666806f14a2000c0108a5f1d4a01fc74080a908ce38c42f28e091b3e2fac28e8053077e07b463b86bb0ade15dc67087250166369c2bf805b02be00d40b18121101201b4454835300a216b408281a7191a017442a402194a2298c52f807f07f229547528e81065605842338e31157a24bc6cf8beb0a3a014c1df81ed18ee094c35d856f0aee33540398db3064e20c467080cf0232044c67480911026369c16e815f0042154c1db820280430aec0968839016d005e0378d0d17d614740148ccd03da31dc35d856f14a218c460080611b3e294c6d9883100a60efc2bb8da700b6057c52a801f0d6e12e471880a5009201bc0528a6300520074529801f01160a2c6868beb0a3a33340f68c770d7615bc5288631180201846cf8db31062014c1df85771b4e016c0af86b714aa12e47188e09125e18fc1bd802100de02945318029003a294c00f808b051634345f5851d199a07b463b86bb0ade29443188c0100c2367c0218db31062014c1df85771b4e016c0af8a55097238c42f285e11c123a9406183290b9e152c5f5851d199a07b435d856f1b6620c45288a530d6e18c45318079074e05fc06a801700ce071442a8dff04fa37d4454876d009900866468607009604c40b18491056600fc07980211d4a37fc11a827d0b1237d411485ff0159012652f8e811d4a01e4024806f1a1a2fac28e8029199a07b463b86bb0ade29443188c0100c2367c5298db31062014c1df85771b4e016c0af86b71c6202945318e09125e295400e807901aa058c090880901e622a41a980188093058c6468121004201b201fc5cf014210d43fe87790f0d007e0218abd14aa007c52b80550662119c2a98a51075e02a41db811f0ede018c193878e803f367c0148d0d18ee2fac6478381180201846d3806f0a3a33340f686bb0ade010c5288a531b6620c435b8a551b7604f40b18053077e15dc02d815f1c62) (ReplayFast.packedGroup 6 0x5402286b1106a38c4064800b0bc206c434884ad1c1207141ba84dd005211f443481b510b605cc0aa8c7701ca145c1e28e8117da171c03086bb00a212442b78072802b000c0028001199a02d4600850903da343435d856f1062236c0278003000a34340008ccd016a300428481ed0d7615bc41888db191a39c40048c7700422374330889d00de09ac7188491002a1e7c06a88548067000c0658026806316ec01b402d878a29b2003c003040e0ef452d801f00d200f452e892700ce00b419483210062295402380068063000c1038a5b00d206d41b78691078100b60018207077a001452d801f00d200f452e892700ce090c183807101960324382836f06ea06d41018a55006200cc00382a306a1007e2f2832d051d001e001800514b601dc1ba8e3106f63a046868001199a02d4600850903da1aec2b78065040e0ef402b8a5300b600f46f98a5d1ce236cc121801f0192246c25686c700da25143998e090bc200a46cf843d106201e401088db0b8e1984003889d005901de1038704805b1244016401f8006001452d83751c620dec7408001199a02d4600850903da115c35d8d0d00ca016c01e8df31ce236cc121830700e201b405385ed0836102c7048e1d19c2015428b804b0b8e193c24880150daa007c708406d80060cbc0028e311a1a000466680b5180214240f684570d7615bc0328c8d14a6016c01e8df31ce2081c12184ad03621b1c0b88077032209fc48d86cf029e338402a8945096238246cf8c771d262374036403d800600140348a5b040e0004121830701260d2c041803f062611f41518a610cea060c065802700e20c8c0da832d06de0d840e283c10732141401e405b8006081c02d800304860c1c00081650d82000c18380010992131413940799b3e013c46d8db3106101d6740806a80bb000c52e8307012600fc2d68931125e0ff40ea835f05910136085804c80170174005402580ba0092036c05d00d901ae02e807a80c30174030406380ba01aa02fc05d00c5016e02e805e80b3017402c402f80ba00ba026c04d00b501ce07d800680bb298402e406f8146051c52e402d91220052010c02114a9007623f85cf00390056738825b04c200b400a40139c1200ac3308e110f3e004c36a814d10a900ae66680750055014e6e4887d00a5013e02787ef0315016e6fa8a5d0516062a02acce10181005600a805b00a9014602880d88017002c531406b8142298a01fc001007d01a600084d480cb1aec0ff8540804331dc0104015802a07ca000c001000500560f2801503bd016e00a805a80c71cc4531405f85e2298a02ec015108d016605e8a62805f22a4531401d8a960dec165802e800b29840028a5a802b298400180150bce007436383e503a6123a00ac01d090e09442f38a5b002a0c1c02e805f14b6003c002805880bf06c402f856d000a05c439982c705e90076064801c80bf179c24740158bce005400883e5091d0176000800280730914335402b8cc200aa009cccd00e500260048a5709722952005c0c700150026530800914ba000c0098451089e08b46518ca1044e00e45368051060e024c39740398bca0ccc2a8828f14b5004e121800914ba000c049885d0fe60c8c1d6801300122974001885d0fe60c8c52a84b919463284113822d07b201f4164805101260c1c0e48329069618342f085e514da00e40a5876080731e1c14984cd0da200e200cc28314b9004e028800914ba000c0498307007d0026001822d1942004c25e80090bc2179400c8a5b0aa60ca43b6805d052602ec0fb806f011d017600984bd09750066087805109a9002652a83070d62002452d4013860e0724009805d0032179c24388330141017653185e704a21dc424e849f0592183200cc8a9097600640ec8243052622a400981c914aa21746508a5b0eda154c004805d01760dbc0fd81f705721ccc2f2846880bb014418387f310ba019200cc24300d60a4c454801300a20c1c6508ca314aa1eec25c8227045a1a6c42e805d035e075c00c81c900c6002452d401994a6251452d876d001201a430e85e10bca29b4037810f05aa023402f80190ece242413b85650582039c52f405d860e072402e8a5480df296c1b783c5057101ae18381c914aa280c4fe805d80ba296c529800904e101766518ca1128e2182009c24314b62954004805d11521db45558051060e0724009804504f620d4065810f02b60b22034c30703921234270844914be0ca4009820f0089018e183827080bb190c531403d88be065200cc5d1003100ae666889d007a00aa029ca5d0bfe019c47e815d0a5616c4290404b82c2333468680b50ade3004025810680a30004001404b88621d22010c1db14ae323425c8020808b090c351403f849a183a016c05d00de018a00fc69f1139005e646801f14ad001e00b86611c12001a015cd9f00a100a60b78a60800f00a40808006804b37cc46d8a5d009a227402980a508f2193200fca5518ee011200ec3e70bdd001e7048df314ba193c11080f7116100065308001000a296a000ca61000e29740008a631152296c01680910f8a027a000ca6114aa00040038a5d004a211c2e2825f090e179c1748085124e295c18d8a5b005a007419d80a10b9a02c410382150d0212ec36686bf0d9607a429382cd128e221443e801f060a149419e809b036d00a66f980fb0cc2))) (q (ReplayFast.packedGroup 4 0x14240f68d0d000e296c2a9804100ca1aec2a58e81191a36cc0058df314ba3384025804f1b3e2c64718800911ba31da004ca55000600046668d0d00aa33846f98a5d04860c1c00480d5005601bc24882b300d6020442a80530025002e0058a60801b000c06480cb04860c1c00086ec8017338400180050002333405a8c010a1207b40fc800702c2343416c856f04da296c6d984730aa6152c6cf800d1c62002a006c003060e00041218093027204dc421400b80060014686800102c2333405a8c01008218a440986610a1207b416c856f11ae294c085804d002e20e442a804900de1244159807500be02aa003c003000a00046668243060e343452d8db300b639c4034803d000e006c011889f10b6210c2d88a61016a300428481ed013a13fc020856f00ca015446b870f10fa367c6e4866100163a0471880248017006c00e400794c2000c01e8a5d00d2296c103800104860c1c4938007055216ec2d1847d007202540438031036a00cc0d884ad06ea137400584450a560d8c2048358801700d426186c0800f000c0028a5b003e016c01e8df314ba01a41038243060e001c005800d001e00440658027008601c40da85e106420f1c016400b800600140348001199a02d4600850903da07e46868a5b1b3e0efc071801f00ce39c46d98243060e) (q (ReplayFast.packedGroup 2 0x20c0008243060e1bb452d4007800e000c53080010126090c18385ad00b2210c0198a5a800f00143388917000600041218313060e024c01f85ad124e24bc02e801900fa032c01d400580060004002802f14c229740418243060e296c2d686ed001a0164013880c800b2984001800500d2000466680b51802) (ReplayFast.packedGroup 0 0x452e800500c5000653080070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400080060000040000004000000000000200480100008a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400080060000040000004000000000000200480100008a0100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400080060000040000004000000000000200480100008a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 59, 76, 87, 90, 101, 154, 182, 205, 206, 219, 234, 250] 0x4000400080060000040000004000000000000200480100008a0100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)

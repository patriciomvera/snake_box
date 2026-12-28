import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16c6d129c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2d84f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x118a2f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2544681d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b897)) (.fork (leaf 0x14624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f460881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1857032aa)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10a163) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1021842f851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac718cb)) (.fork (leaf 0x14227c4b81f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1422744d895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844e821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625449883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2cc53837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2781f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x4e01c)) (.fork (leaf 0x1822c456891) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d81b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x108a0f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xd619c31823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644a889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1181c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be344678cb)) (.fork (leaf 0xf61cc31833) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x1822e45a899)) (.fork (leaf 0xbe16c2781f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5)) (.fork (leaf 0x1e22c457891) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1a433847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c63847)) (.fork (leaf 0x10116f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1021842c821) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc39867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31461845)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4748b1)) (.fork (leaf 0x16629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1518f2)) (leaf 0x3703e05c8b61682a04c038)) (.fork (leaf 0x10915f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5b036)) (.fork (leaf 0x16e2d459893) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c45788f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x120890))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc53837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x15222414809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61b43582b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744681d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69897)) (.fork (leaf 0x20220430841) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3446788f)) (.fork (leaf 0xe618c29833) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1722d41c835)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2781f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15687c)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1a433863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635469893)) (.fork (leaf 0x1021e434839) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842e859) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d639c718a3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x103175) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x10f1bd)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422744d81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d636c678cb)) (.fork (leaf 0xea1cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc53897) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x10115f) (leaf 0x20238440861))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0x124898))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19631461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x5602c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844e899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1548f8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b45288d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235464859)) (.fork (leaf 0x19e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61b435863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f879) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc568a9) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10e195) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21b43584d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c63897)) (.fork (leaf 0x15226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1a433847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12781e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a232463889)) (.fork (leaf 0x10616f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4c821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xea1541a815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1538f6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1722644b889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xde1ac3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x110a1f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1101b9)) (.fork (leaf 0x10c15f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x72064)) (.fork (leaf 0x1762d4598a3) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x2b9)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439853) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x16e2cc53897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1558fa)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d452895) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3646b897)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61cc31833) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a899) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16ced229c)) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d81f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x123816))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045f8b9)) (.fork (leaf 0x1d61ec35863) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x18624c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc54831) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x185703604)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xde1a433863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a839) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2f45688d) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xda1341680d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842f821) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678c9)) (.fork (leaf 0x102175) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1422744d88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021f43685d) (leaf 0x128820))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2dc59837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43582d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x4f01e)) (.fork (leaf 0x1622b448831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x10a16f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c48821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x154878)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c31843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722644a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x15e2444788b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2844e895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043f87d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de344678cb)) (.fork (leaf 0x1e61ec39863) (leaf 0x122814))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x720dc1a833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1822e45a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x202384688a1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19224444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x85)) (.fork (leaf 0x1622bc48831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x10416f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x153876)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722c454889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59833) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1cc31853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a626c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x10e1b9)) (.fork (leaf 0x10aa13) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d439835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14227c4d897) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea15422815) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b7)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde19c23827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0xee1d439863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15587a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c61cc35863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2744681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x13224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xea15429845) (leaf 0x20238460881)) (.fork (leaf 0x1822c457831) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde1a433827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae33c63847)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b634c6585b)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d639c71863)) (.fork (leaf 0x10d197) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0x108175) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2344580d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc59893) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0x121892))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4748d1)) (.fork (leaf 0x16629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a625c49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xde19c17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x10815f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b43584d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19623445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5a034)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2b3)) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc33827) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc5382f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0x1021c428831) (leaf 0x120810))) (.fork (.fork (leaf 0x104147) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722844c889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1322240c809)) (.fork (leaf 0x1722d459835) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61ec3686b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x20220438841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c4578ad) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b43582d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19226444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215422815) (leaf 0x87)) (.fork (leaf 0x1622b454831) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xde19c31827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12789e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b232463889)) (.fork (leaf 0x10716f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844f891) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc598a7) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17def42a6)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde1ac3382f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b859)) (.fork (leaf 0x11718d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x104151) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xced96242))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842f85d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d42a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xe21bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2bb)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea35469895)) (.fork (leaf 0x104a07) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63cc758db)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227448821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(start h 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x184f022aa)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x105163) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da394628a5)) (.fork (leaf 0x13e2744d893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f470881)) (.fork (leaf 0x1822c4578a9) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e62213c9a1084d110e4ec89d5175510fe1f783d708770df41bf827c8853091c4b88427934a0a4a212c6971721108e179827c88432e64299841f8136092a20ec71514561bb220bc771188e1daa20ac123024a0a42208c8ab14f6291a207c935127209fa205cb9904aa2fa4128440587de2e42123cb9b12da091c4b843fd86ea0dc413e437b85ea0cd21bcc37b06f209f21fbc34b06a20a421e8d05520c90c4e1898e9a87970c4c74c43c986263a5a1e2c3131d290b161628db087870b146d743c1858a36b21dec2c51b550ee61628da885af0b5c6d143b785ae36821d9c2d71b3d0ec616b8d9c875f0b5c6cd42db85b636121d6c2db1b050e8616d8d8087370b6c6bf439585b635f21c9c00b1ae90e461738d1c87130b9c68d438785ce34621c2c2e71a2d0e0e16c8cfa85bf0b7c675436f85be33a2170c2e119b90bf61708cda85ab333417e82d5197d0db617e8cba85832e24160405d971a01721a3c8ad17390cfe59b833d918a29a219ac3e707ad0c763b88c290edd0c6e25c83198e1e1dba18ac6cf0da22eaa189ce8f00023a42188ca2d145e09fa186c32100560ca2171cb950e9a308c3a542dd99e633d4047c607172e023c5cd42db9af20a946bd42d79b2e1c6c6cc42d39b0e2f8c6c442c59b4a0aa46d342b59aca358c69b8bdd1a7103d66a680f48017002c6af8d4d0586002c17282e71abe0ad46868d1d1a5e002c17382d91abe0ad46b08d451a8e34dc69c8d2b1a360c3468542c39a422f6c69142b59a9a340c5e88d0480170c4416282e71a3e0b9468882e31a020b7c67882dd05860b4c16b82db056a002c83190611901002e0058c8e856b0ad464e42db85b6329a16bc2d719690b4e1698cc485870b0c66a42dd85ba338a162c2e705ca0b6416f82e11a6634d46918d1d1a1a343c6828cfd19d6337418982d5058a32f465f8cb9195a05146554313999a3324354431185ce0b9416c8d491a9634dc69c830b1a5e3474687830d99f633cc5e58cf4861734e469b8d2117ae348a17ec2fd19520a7c65542fd858a32b2173cd13054e3452172c2d905c633fa16cc2e505ce0b6416a82c5199e33446648cbd197e32e4656813519550b9e1708cde85cb0b7c67642e385c60b8416e8ce085c70b7c67742e199ae000c66c42df99ca0a8c67342dd85860b6466942c385a60b0c66142d385ae0b4c65942d785b60b5c65242db85b60b74830905f18fd0b760058c8c85b70ad464d42d985860b5466042c385a60b0c65842d385ae0b4c65142d785ae0b6482f905d18f90b660058c8a85af0ad464c42d585860b1465742c385a60b0c65042d385a60b5482e905b18f50b560058c8885a70ad464b42c58586327c16282d320b2415c63b42d380163212162c2b519250b0e16182c520b6416463c42c58016321a161cc95056b2e34648400b9712320a004c0091842002a159c009183e002a158c009183a002a157c0091836002a156c009182a002a003c00917fa002a002c0051776001a154c0051772001a153c005176e001a001c005176a001a000c0011766000a152c0011762000a151c001175e000a14fc001175a000a149cb8f17162e9a148cb8d17122e9213fcb8b171e2e8a13ecb89171a2e8213ac00b17020022137cb77001509b6575800a84d72ba400542679412002a131c8dd000d095e46d800684932364003424791aa001a11ec8d3000d08ee4688006845b233c003422b919a001a113c89b0005089644b80028443224c001421f911e002a10ec8890015084e397800684231cb4003420f8e56001a106c729000d08263938006840f1c9400342038e46001a100c721000d07f638f800683c71c7400341d38dd6000a0e6c6e90005071e3738002838b1b9400141bf8c76001a0dcc639000d06de31b8006834b18c400341a38c5e001a0d0c62d000d066e3158006832b18a400341938bda000a0c8c5e7000505fe2f2800282fb1784001417b8bb2001a0bcc5d7000d05de2ea800682eb174c00341698ba2001a0aec5cf000d054e2e6800682a3172c003414f8b92001a0a6c5c7000d052e2ce80028293166c00141478b2e000a0a2c595000504d62c980028267001c2c880048263001c2c78004825f001c2c68004825b001c2c580048243001c2c48004823f001c2c38004823b000c2c280008237000c2c180008233000c2c08000822f000c2bf8000820f000c2be80008207000c2bd800081e700242bc800a81c700242bb800a81c315ac00440df8ad2002206ec5470011036e2a0800881b3135400440d788520022069c4270011033621080088167107c00440b185c60012057c2e1000902b616f800481570acc00040a9855e0002053c2a900110296152800881470a8c00440a182fe001204fc17d000902760bd8004812705dc002409182ea0012046c153000101fe0a6800080e7052c0004071828e0002037c0b3000901b6058800480d702bc0024069815a0012033c0ab00090196054800480c7029c0024061814a0012027c0a3000901360358004805f01a4002402d80ce0012015c065000900a60318004804f0184002402580560002011c027000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb8205ecd21017a348a2c0c84f0b0106a60d48b948dc30bfc182827c8dbf031c062827c8db737943be8de686331dd418c46d9882e18243bc82928daf00bc14846938d26332a1c3c3871aad19b633690288dab19b481346d1870e356216ec2dd19ed19963328d068d9f00fc02683228d670bd417c8ad515511abe77f83531e011ab67a889a71ea502b619080ad06451aae1fe83eb07b91aa63c581ed0526001414846a59cea21e4739469f9c8e392471c8e3b1c5a2fec712469d8fd62e6234dc3d517aa0f7a34ccb9101ce2f4c072469790ea20ca34ac65b1065167e1948bbf064914b655d863889530f6c60283d488932b542e58aa887c7268c4cf8baa872724dc49d838988922e7a077cb9101de2efc075438397320964129430b87c610041ef42e79732187c24c42e5896e061c24542db8c3e1ac216cc52d173d0b5e38c876885a72e5c07a8582858b07d45cb4161853e167a07ac16109522e52064c941127a09fa005c2d30d2a0b1416b82df1b2a0b6c1c4838300160b6417282e71aea358c6bb8d21061603d46918d211aca358c6798cf5019219845c840f599f6343c07a8d231aca341434d40f59a3a342c68d8d311a8a03d46ad4383870634ac1c982b51a810e261c982b5071235146ae800b1aed1a566d98dbc85a737446e786951b7e0b4c6e0469585be36441db83c3075b36cc6dd42df875a1a541c38d5d05be0e246a346959ae60e1c6ab8d4d1ae235945ef8d62870f0b7c6a18d4106160b8616a8d2685bf0b541c18d2c85ab0e1c34a869705be0b8434982d48d2f0b7467c46958cca3422349ccc70b8a3322346ce81000e3a0a344cebb000a3af2340cec905f23b2a33acf8b13fe3e32338c671173a3fec5618ffc8ce32e547fd849d1ff919b65ce90250a36408a334d0450566411a1c8d04d0012413a1c4c3831a620e4433282e51a190e0e1c4866905ba0e0a334c6651a150b765cb8cf305ba2e440458cf48ccf3ab44638eae8497092c5cc46659a06188468246639df23c347878eff1e023bcc6068eea8cab0a4c15382908c9716a43a7463f8e1e1db231dc60115de142a31bc9230c6d18e65588c5f155515be5c883f107ce15bc228463792520a4a31acabb155d18ce1f786268c6319042d2859e8c5f1a7c2284257973a22ac526823b04ae245a316c71b0c421f9c125462b95aa11bc31588c10c5118ae2e589148c5311bc13f462791ca23ac1eb46258ed618240bd82928c472e745248c551495183e0d181b90d6518364b58b9a8c1707bc5d446098ed207f43b5460786d60d841484605893a0c32301c03f06d60c8a12ac2551731180628d8b9c8a0f141c5cf45fd90ea1ac22fdcb9f166e288458045f79432286c13f45f58e922e5228dcb17172e146c5cf45f38d6a16b42f8c6c10525174612c825b04be0a441ae85d1175117b60f881f304f917ae5898a11161517a6429828b1729179e246849117511796462899a8bc70fbc1f885e18d2a2e422efcbcd046d17765ca8187172a057c0ec81ae8bb3096c0af82388baf03ac078884f00822e522eac415052200f407845d3972e147412f82348ba312341af83288b9f07cc03a45cd972e096c0f881590471172e47188e904fd172621c843704f9171e589859a8b5f2e6c4b88c5512e516b635a819b0d6116761fb83228b3725b45cd4599948a2e722cbc25b04a5165612582510126164e12e82908b23213c4298b91172e0fe42c7c08901cd163614788348b171b6c36e8baa8b1329f453c8a7714f60a4c36a86d71755161e7ef8a7f1fc116164da89b90525160e5cb8233178e08da2c0c7b1106915e642785788aff1dbc612876c8afb213c41a457b936226b414945798c8621d426a45778dfa293a2bac4cb160115ce5128a2304fd15be2ff8b9a8adb37ac700456b9c72098471d4569984e1aea2b3c99b186626522b1c975173515860be81c704fd157e4cd8c35133115765cc887d0c321ebc272455194da316453845498dee1bb218dc71514d1069625b831a832b06540d286b68a8f4034157900e89ff231459b84fe8a8b27cc2354543960a314c58545419e463ce229fcf99055a3e6a29cd02f0a7114f660885088a771fd45cc44ef89de40e229cc4ef206d14be53c8a77175514b62858bf50a01149e35b8c250d7114965ac8b3310f62df2291cb950e92081c3a345219406170c26844e589ca2e6228cc63f0bdd144e37e829289ff132c4c844f98a2e07d428344f58a2e141a270cb4109c113ce3bb877b175513c648f8c29123913be81982b12069133e2e184ce89d31ecc3d8827e89cb2ce4270c7190fd5132e4a884ca89b319b433d86b689af2d5c5be44d5906e314c41e44d39732252424c8b3b094a1fc4100829289a31ac461b86b2899f21d432186b0899313245c844cd9722213c321868e8997253c13f44c98d1e30dc34644c783720a4a262c7471729130e5968b351755130645f8914897b2664634899289772d8441d442988522e6a25cc875106d12c63d48b9e89531c0c5ce42ef8a0a2e7a174c2ef05d209f2211c2fb0845129e25784b10ed112964c8822d132d12665cc8b3b0fd5120e5cc816704a911ce3c68791084d11be38a876888db230c4c8446b9332316c4cb4469966e24dc4c84465945228ac13f445f91d62b3448a445d966e2e7a228c6931721113e21684498a661402223c535168e) (ReplayFast.packedGroup 6 0x6aa28dc5170a36140a3fdcabb15651fe617a80c10fb91fde453875c8b1f2e44143858e8feb0a5414d8ba88fe721ac42184d48fe30aec15b47ef806a03040c2870889f313e45cf47ed90e22e623f5cb91050e01ec07347e782da1c82219c435086609f23f2c1a717d606a23f1c1d903ba0a4228dc51b17391f7e5ca828702b606a23eec037031e1c223ecc653070d0c1e183830904f91f5e50e8a1f04fd1f5650e87d3917e1cc23e8c9dd07f62e6a3e7c9dd13b62e4424a804106451f3632f88328f97021407547c99f7a3f521e2cfad1f020f123e3cf571ed51f167968f468f873cb47a047c19e0a3c6a3dfcedb1ddd0ec676d8ef486df0dbc1d846a99c7e394a349ce3f1cb119c67098e2887730ee470042e985d23772336cdc51bb919a61748dd68cab37146eb43b9872a19c46f6439585d20ee46ec42e9875e0e546e34031801e003414f805505d200c2209c9fb08250dae1b5892712620d8432a46678f0607a4354454990ea195c419441b854a287c3d8854885432db440e405f8542017a20cc41b08310b5616a869285fb0b546a982fd0cd235aa1d7c2d5075e199c6aa45478a8e19b2340c6810cd91ef67ee8fec8f773f747f547b99fb63faa3dbcfb51f951ed67da8fc88f5f3ddc1e547a39e9e3d923d0cf4d1ec91e7e7a78f628f3b3d347b1479b9e463cea3cccefb1e211e5e77e8f108f2b3bf4789479187823b9a189ce5f06251e3673083128f0f38dc72547719c6a392a3b2ce371c991b567048e1e8017002c6fc46a5801637da349cd53075d0b5634982d51a511a4e6928d3e872340f41c843c3a0760e421dbd03d20810eb681d9040817b02f46f0436d817a377a005c0bd0016378a16fc36d1b9102f634983ad07860edc05e82df1b251a4e1b68dcc8d1b0db46e54391a07e0e42277d03109dd19b680f866c8d13406c36a45479ff2151a340cff70a8d19967fa86648ceb3fcc33243cb9f120f2a1e4cf87079114fe7c2853f0cea3e4a29fc53f1f410f0675583c0877b3aa41de43b39d4e0eca1d8cea307610c4e7388312873739bc1cd43859cda0e121b7ce6906dd19c66ea83b9872a370a1d7cd6905f90e56334867107720ebc6c58d67072919c66d98db48cd33544333cd251a750b7665c82dc87a332dc16e439187a20e44334904a87230e4482943d187a2199c33490488ccf0e4482845478a8e402c33890028a8f151c80a46658cca402433890008ccb151c80943cb879619d47cb43cb8a7e3e921e4c3c90cea3e521e4c53f1f450f161e286751f210f1629f8f9e87830f041e286671d710f163448ec687831a0476a43bd877a0f043338eb687831a2476243bd8d023b4a1d9c3b3077a199c75a43bd8d123b0a1d9c6811da10ec61d883b30cce3aca1d9c6891d810ec63408ece86270c4c1d886a51cfd0ec63468e8c87370f2c1cd86a51cf90e6e3468e8a870b0f241c286a51cf50e163468e8886df0f141b786a51cf10dbe3468e8686db0db41e080bd1b1e0eca1b6cdb31b710bf617e83bd07620e6c6c642fd9b6636da16ec3850cca0b741b782fd06da1a4a07ac0f5172d16ae2d5804317211d867be83f11ef5174612e85d08c63172c13f85bf0c6114d629a85e48b2b16545cc45cf8546026c2e74155854a06340b681548ebb000447088c111411d6e5cd85ff136625c231fc7750c7d01d6151807b00e91d6643a86948e9b0fbc2b7464b972a1de43254703854602dc04d80748d232e5455d87030e9917662ec8b968bbf2e5c12d815f0bbe17622f5c29f0c61165e15285488b170a8c2e745898bd62e7a2b8cb9902ce165a26bca7714f2162c2c4405780a6015c56a87688013002426b451985461462292c0090a491076152841c8acb0a9420e444f889e2e7a284c4b30012101c2aa857085672e443488c2d084906b61f682b30922153c2b241ab972a06ac5f081ac8a0b2e7c2848c130a0902d615380b48ea314245cf45018a022e7a285c50b173d1d3e3f98b988e971fbc5cc47498fe22e623a3c7ed17311cfe3a78b9487470e8c5cd473180022282157c2af15d91cbe5238b9c85630ac45a7472d800a237a395c2b30ac903ae0758b908d1f1a3c5c847298d222e4231ec2a70c791c9e4b98b9a8e4b25bc5cd42b780020ada391c9711735176e00185da855b0ab4506423384662e5a390c2a502a908c61188b96874b0e945cd43a7874e2e6a1d5c3ab173510ae156842a87530ea45cd471f85521cc238ec2a300e903960728b9081cf039c5c840e981d22e42076c0ed17211c2614f803083030aa40c041b183622e52382c1ab1729069e0d38b94835f06bc5ca46ed854a1bb2127c24f173109461288b98849b09345cc42ab800e0aaa117c22f172d094e1298b98847308e45cb4237846e2e5a11ac235172d1c065248b9c8dff292c5ce46fb8e962e5237cc74d17291bd63a38b948de329345ce46eb85662dd2374cb09173d1b9e0048b7c8dcb2c045cf46e394862e72368cb0b173d17be5838b9e8a072c0c5cf43a18a062e7a1c3c2a30bdd0b860048570817b0e8405e8d6d1ade35946b182b505c202f46b68d631aca1b1a170cb91025635346a98d3d05c20b0e69080c31a4502f636883871a9a0b0c1c38d4d0dc61b4405e82e11a7e34941c2866505ba0dbc17e869306da32dc5e08cb88dc70e1c6a686d1172234e469e80bd05c10b0e69b8d3d0586))) (q (q (ReplayFast.packedGroup 6 0x2e641298bcf049d2aae5cb815b050e08c2549c3f910912a2e545829095232e5c147823095170d9c1fc803d0645214e429884f01ca00f45c84a8995b60cfa2f2c9ef0bc92a1e43787cc950b284459b8b0c86f7155c1bd4a839dd63c2c76b87be95032ce43724a5f81ce01940744a579bca379c0f481ed052117c635f85f0813b06a404e870494ab1ad461886b8813f08c404f823494a30af419441298b861ad2093c12702522ea20b2c15902ca1c82095c2b5075e04ac6a64a4d87fa2272525c31f180e0c9a524c5170745263632d84b8930b0aa4149493f81762e44328883c91232e6c49f872487a32e741e88fd90f7a277c44847af8c8620f23c8c3d111211d863b087ae878b26343b083c48a7f1d8429f468d930a1a321b7c8a906dd0ece45483b2877b22a41de436d91521e42174c98506d90b7e4c282de85bb0b744c282e8817b261405e466985ba261433443b9930a0b741dc4395930a0b741ca43af930a0b741d742b5930a0b7415a46d580161b52340c3d10d01151e1e885468ccb0f44332467587a219d23dbc98d0f6d1ed64c687b487931d841e443cb8ec23de41e54a47931a3ec2522c98d1f650b86324864d04fd0a7629b84ab081a0a742aa82e0948705c439045498a9221d413f8653106500a60d48029035d29060b982528c8319040b04a3d9c8e1a7c2b58e0d1c2d28c655a8ab91755251609685b70be5192e5ca864b0b521de451840ed85261ffc45d8a6e81d703b45de80ea9287250c4a2827e947702bc148473f972a1cfc518cc410be9283677f836b1e01282e5c883ef006e039a504c5c315b62452503c351007a0c9a045c08b172d281617882f704f9280e5cf87a916761b924ffcb9916721c643a746479aca1b1c6b142c39a42348c1618647172127c607a8238827304e409b85e693cf28443ff86fe8d4b1f5c352827e93cb26940cd899693bf161c7f349dd85ba26141ca86db0ad9275e1cf8322937b0a1c073439f869a0d3c5d4434793de274a047c347073e023c2cd49bb8112022c2cd49b7972203a45e380ec936b16c42d1816093672e5c041825d0471163e5c8804107f2163a4d8c8371076195c27449af89de1a2429c8974935b156441949ab8ab22d845cf49a9909e2e444b9c089172d1a965ce8b13114e1662005c9850d4a26a46e9898f12e6002a4d4c36d0015263e0f08dbe931b3e9c5138fa8930b361c07a8d8887a32b5480242dd930a0b742d583d0930b2e541e8804505b925e61fd8b9092eb410c1c8497385be02f24b8c061009e03aa4b7c4ad091525b636d8dc092d71c343c1876e8097012c01987088cb319642de8160825735940958d6291f323e4538496987d60f82124c2490456264a02ac05512c1258e124822b1335258601a8708828b051409a86b092ab1adc0a786b0910f08ec44349418d861b145d5493f985a158a495c2930b7217ca491cad50b86206248ec6bf0c261ada024c03300921c2248dc4af0915186630c85189227231453a490f95aa170c48a4909859e0ada1fdc3fb13ca2e6a480c0390e11134630f84d091f308ec53448eb8d961b245d548df8eea1c3418e48dd966e236204bc5330a1901de04b807680132cd400448a18eea0a4a17ec9911142266c0d1829285ab187c4c842b585aa0ad417e48db9dbe3bca3c7cde50f1e379a013c0eb004e039a0f0cde503c2379a0dfc1bf17312366213856708d622f430a829291af186c13f48d58e1e29c4108876e91a7269430a899691a33f047e948b385ae1c6445948cf9c1e385a466cb990e1a1dbc107853a8e932e64386874f041e1dba2c2cf510b0a3d4a09ec13d052108063a482010d39002656880089197246462b891a837f185c4cb81bf0e9123264cd81a313211bbe37786ec918f1c6456782d7116705443b748b18dda09fa457cf491ebd01de03b871c915b04b408f81530c4922a674e82bf1d3d228e02c87ee85a30b4415b48a19172266c124891e913f227c2138996913f30d430b8882913b0fac1eb489b8dea05a437c4899959e0b5a44bcfd71fcd2256204869a91272314566891e91231a0433a84ef0d120eb429c83c2911f0f6c60483d6911b385c71648899112315c445c5bb15aa246a444c5bb15aa2462443c263133122160d186170a6a2e62263c61f132e129426386b6910327e44404883884e0a4c45c899a9103187c2e186b0841b166410686f090e7084c101874e90db1aec61986b490cf1afc30a86b690bf145c1d0485d8c360e1a250c4a10915216e2db876b10b305dc35a485797321c6430f8b410d3915be0bc81750e51101620283ef0d7e15ba426c0bf018209f215fc347057e2e6a425cadd096e24523aec8a90eb9212624a80410641211e1278be504a1210605f80c1086520fe0b0827e90732e5405687e30e09050e31080fb0d6105060a1814117510b165898b9f0c020b14283482f8c261afc35e4821831209f240ecb9109ae1ffc2d482b290372e745d5852f157e1c023a1cac90ef61daa39ec7430e7a188a40cc915123208ac3124815806a163a409c15b02df05bc39047eb972202fc3f5481182b6060c390480f95aa2aa2406c1a1036e1ada405cb910bfe1afc22848098cb62e444ed85ff0d7e213c22848079426285413f48058a7631243a447f794261fda400c27d0bda05523ffca7b14fa0a4a3fec08f172107765ca81dd007e) (ReplayFast.packedGroup 6 0x31ce1b983e70c4d31c606380530e11319e223833c98cb25045a98855106d317e5cf88e915aa27e41c48501088e23145e4861b0b9615cc38a8a6888cf05cc2334c5d973e2d8c4a486e498b3170c3b448cf8d3e233a627ca1b0a5931361308b96987f2d0430e8bc892cb125c31148cd92ca31ac61f47499732233461a87488a772e644378b5704fe1c4c29d4c4b9bca1e4c6f348b9917226842af4c498b8621d43044c479dfe24c47804c45892e1b8a4efc89b13be1be2440c88110f9259e28a872a92cb259c4b286e29887239c620c5c1122930fe4b389650b3129ae5348c6b14d530c62dd8931122d30be5898a849857234c4414c29908621445d54c238b761de43b54be391ea1892577caef17351dd63ba8b9b0ef22f8c4504c21810603c260fc427175e185c2354c1d8c361ac2214cb9b085217fc5d74aef95de10a260dc7a917a130562de8b7697632e6c4d08bb098231ffc45e8a7296df2e6412e8ab716de1c6c40f8768981f097c12c8ba8981b005c008843a98131c6c1294c079732096c0b58ab696eb2e440918b74980b1c5c37640d181a2033c1934c01973e254c372449d893a2e745ffcabb17292ff65b08b3297f72e445228c2310152186732828b1cc502f643080bd17e2376a05ec0bd1be52fc66f28de717e2374a5fcc7d711612fae2ab8be986e622725f3c6e318d616625f2ca7d17361ffc5f1c5ff08511b3636686d30525029611880a5046510c60f8843114852f7e5b08b3297bb2e5c044828717b708c45f9822e97af285c5ce4bd38c3e25525e8c86f10650b2e16582b6979f062c02a469997220fe4020869883ef07dc5cb4bcd8ca6195c13f41df83be076c5d44bcb942e13a458643878bf20e1a5e4c99118c6264a05ac9cd05f20f5a032c2910b26021c027c06516ce013c05a4bc79b8219b45ca8def1be207846e98654974b29947e6472387e21c8a250c2eb1749123e24784a0978b2e540af81e9035d2f0643886430d6d2efe56a8ab2977b2b3c450877297772e543ba86fd0df12ee64fd83d8976f1c645678a68976b01140b04bb389ae0aca5d8c8ab11212ebe2138293117a266a5d6c5cb16152e9e1f68ba8974b0f9c1ef494392862d3a522ca4517212dde43e82d6948b17fc35f85e093af3f8c33244d193f213423c3cb9b07522f341d547658f0e1d9471c8e3b1c6238945fd8e229153135441b8559173d1ede3008b1316322e5a161cd4d05860ad21e5c5e713ad0ece1e587b6870b0e141d942e985d237ca430c0bd1be91ede52287b6878329147e343bd877a22a41e08ee88fab0ef4772428f877a3b8a145c28f05162e5a147cb95172e0a3c4308b90844308843ea4b5198c22dda45bc8b716a12d3e08d8b4e93cf279c5ce46a58d4a2e725bec11b16f91ebe43a87ae928b04844a24055817201525d1c64310d61b0c35a475d94261d72409c94f0fa91f760c18812885f0bec3ee441188222e7217fc2ff085d0da60298368930b16f42f5493d924e181c498898482df10c40b7400993ee00223fbc93d0fed0b0615f82c08cdb1a3433647cb8f962e425d0c8ef11da09fa5c9cb370da12e3e59d85ee971b03645d44b8b973e17241d049098b920ada217c42f12110f267b983c89713170c3b44b87959e18225c2c9390c3611aa5c1c5ab06412e0649b8b9e8c8328845cf45a78c82169c19046418b7a19025bfc8f905252df608b893511862d3a5bdca21159a0cfa28cc5f90a311ed62d081608ca310241f040c3818619445c847618ec21ed25bcced71dbd2dde43788ef16d50da605c818512c10d961b2836917510ee61ca83b90ada07846e943b5876a1ab45cd406393b62e6a027c04f00c608d25bacb91010603ba5b9c8e111ce2d5a5b8ca0f159a1fea523cf5b0a7f291c7b7853e96df007c00c8837106a21e4628859501322e625b6c84f16a92dae5ab8832908f007c00c8b990b2602644234b69908e2e625b3c06900de08d2032c06500d608d25aecb9108a2308c2f048a18ef222825abc7a70f4a09fa4efc21105250ed67a883b51ea525d65ce8fb71f823f643de868109de25d429c868913be19d2375cb210dd517a62f48b55906e314441a43699dfe0da47804b51900e22943984b4f8bee229c39843659e020d9477f47c79dfe303478043c58f8e0f1248cc9f50b8624625a6c9f50d612d2e4ed89d288bf231422f4b49972a06c45e181ae968f0f9c5cd4b33906630e441d433d959a0cf2075c0eb17212cae1188067046d2ca67168e4282572e4469c812a8b27096c2c94b279722010414380e4964b0dcc28b850c902b2e441f58b9101822052591cb9d0dfa166258fc7750e1a1dba58ecac715a60f8a58ccb9f0a6607d428244e189c22e624a3c947129609fa34fce490d3e388c7164b178ffe29c22c4cb370b112c5615d832a961717042d281609613056c0d94b07864a2ffc1914b05805600bc07240b7816e02e413e46cf815a1b3c1484b03948a3f12580cb9503122b0a578cbff074d2bbe2ff829295db197c32e827e82df06340b74aeb81ea1b8a574c9ef13212b9e3d48b3b16192b962fc88a704fd2b8e438869c95bb2b745ce4a6d94e6311c5364ae1973a2c4c5088adc8ffb213c5ca815b172d022e04587fc95872e5424a8ac295bb1cbc62086f095a31ea459c8b0c95930fdc1944ac3808206a22cec2ed0b392afe4618730956f)) (q (ReplayFast.packedGroup 6 0xfb455d8a3d03b606aa522c8751892300c2f88b5d0bc232ac19081ab07da07ac51e4a4399c2135c5ad8877106d25de23d847108fe120423e891b10022e64507885f96820cf20a7c14f02ee1daa3a2cb9f089e290c21d45d191022e62290c1cd18cd0c5e54a8836845b1c442a841a9918a111c5f28a72834b0c840d583ed03b628f2014c47f19a62e7c0fb80c308f611c4240847d15be00a41458281051233c467086bf147a008c02283170992276c0d28d0d1a0a2e620d2c875106e069455385c30ed2206438d89fb0e4233b2014c47d08f607dc3a0847f19a62e7c061847109022b7c290847f19a62e7c0fb80c3173a11ec238848108fa2b7c172896f10ea283c0d2884f005206a40d78023008a2bac65f8b990e320b5c58f876f0b7a2f140f58b57114e08b41fd89670652324c1fb8511165508b66408a4512ee17c43ff822c8a43174443a85c318921da438d81cd0e421d141fd89db0642008c21d83df17b227ec29085ad10bd33b621d83de947b2e7c19083bb0742140428880df1719217e0bf85cb10311d1664082470be11d065cf837310bd174623f8cd303ee030c5ce84710902283c2e88471090207dc42781a919ea008c6868d05173117466788ce10d821afc36387ff0e820fec19080230e8a11fc238830d08fa2e7c4b384b51a1a174414a8cec8e8b34145cc4741947a1a3c3a287409a1b12d42518b9f08f611c423f847d02aa10ec1d085110a2a0d1c68047418e82188a65fc2e5096625bc6698b9f1a1a0fec4ed867b12ce0ca465f85d1087608dc39085110e36324c0f5876e9a1b2e7c68783731a19343e5cf83a10a2e34361238ce515dd06965ce847f08e2283c67088370d8a1b0c5ad8b53152a14bc3788623115617c410381a4963f25ac58f81ae82d705ac0c04d0b8efa06ca670c2b31956338267fc5c313f216b44914ce199c2114265fcc8107f632fc1ef4c93891e12cc6498cfe808f00cc0234d0981ea06ba116c22d14dd341e4938292954b23145524d05918a3412552cc3f16822edc5528c410ae50ce601c870906720c92682c9f91a07187c5a08bc88d1317045da45398d1214e2680c0cd19ff2e9c19440cd81b203325c6c321064a034c5c64ccb81b2332a066cba7175203341ef4ccb974e2ea406683d89953231448b4c9389660e7a51ec1a9158632a24eec28b10691ef666587bc877328f464983b892eb332c4ba43d199960f423e0ca3d192627723c8cccb0f210dde1bb87c08f370ddc3cd454186ee150216ecc9305b919a66498668872b324c1ca42b599260ad22b6ca3d0ad91b5651e86d4801728f40058e091c4113be66584ee8a73332c29c4cfd86ee3c7a67dca3d1c0d33e651e8e0499ef0ddc7904b4f91822d3a051cb99181e2ea405181eb04a61c6c3b74cf58502076c0d74cf396c21ec43d985cb156533c619483fb19a632a4192434791ca0d1a2b4c5690d6d33be4fc85bf122933b60ed82aa919700e4190832507760dac48085c5119533ae4628a7299d31c4c02b4bf788f611c423f848108fa2b7c4b78719141e316a023c0470e11142e5cf850b17ee0e82673cb4317912f661eb8bd907bd33963878a7d18b5338e018843a99c30fec1904cdf96822eda018c039018e00c266ec03918e1336e4fc890e99b3312466a4cd78dbe0f52445c33b1262222a1a3c9db16ca193c1a34cd58c8627e4433892a99a70fbc42449af9996151c4d740a1972e2e540af8b49014208da668c1f50fda20ca0e3c1c703a61662575c5b70f1631da397c0f50e5e31b45754973962625cc5cd4ccf8b8616b440c4c038b862b543b546938d260e12600c71b0ed128be3d88a2f18010c7e601831e82af055c3904ccd8f8e3baa665d02b168640b21bbcf1506ee3c5449d8f1686ef2e6c1bb8f16947b37ec0fb8dfc8f572e647128e31147907de3d581f71731332601f8322998f1ad433b81609933041c2e08c98998b27ec34d4cc387de3272660c667034d32fe1998328997b21d44d84cbb807e0d445834cb9807e167265bc9c7137e158a65acb031fad32ce47088e704fd32c65ce8a7b0de120860c58820994f177c6534caf8d520dba656c1cd04fd32ae2d58045172932a6022868e994f2e5c2c98291010e08e2652cb9d14f62b72134ce3904d238ea651cb971c1e15ac70b8b2898172e5c14389b287b70f7460583da84c722f453682630acd32860af81b2993f102405d83d8993b102405d83dc993709fc4a387309933172c4654c9787020f525a3c953129224dc5a383dc992b324c6a6864707290ebe2c982548257324c1d7812a992734840618d229923170c4fc8920991f0a3c77b4c8d917a29b4098812d0ffe2e72139c3f704e60e7a1d7c3af0c8d260604580890e4925ee213897b13022552630cab118c22aba572cb9b11222b942d74c8b959e283c5574c5b94de316c5384c89831a063c21d4c878316062421d4c858dfa188a42bcb9910fa215a641cb9f085a2c62640c5e108a22d74022828b03512e9e1f28ba698ff3bfc3038f0098fb0e147218e5698f73bfc49e8f0080ff01fc1254c79972a02740b2803904f9218607a81a887571c6453a4069874601a41d5438590c20e121b7c86106dd0e6e430839a8f1b21843c6431390c20c4a4a0cb0f128131de43a876a98eb0fe45cd458196c216023decfcd07823f5c1e887bd1f821e447dc85871fcd) (ReplayFast.packedGroup 6 0x307c21387ff13f617fc2d783fb13b60f620b1cadf173a283c672838103ee2ec419c843b008a1c6c0b1876f0ed2054451e829307f60a9c564419381a6008c23e8b9f03ee2e7423d847f15be14040cd819308f611f40fb8501173e11c423f848115be25bc50781ba832715440c9847d08f607dc28080df173e0e84288851508e211fc2408adf089e2e643d28c510b96103c2e08b0b0d12128c3b54551941e169a0cdc0d3004611f423d81f70e822e7423f8adf10c211ec23e81f70742180423f8adf089e2e643d287a7068e2ec42e583d707f606a43d387a50b9631445ab85c10aa2066a2d3c193118a24cc223833d07aa07344fd85cb1882103a251c1ab03d62e320ddc933088e339449a83d5191a102435d41a9914e28643e9419b8c122bba09ac8a70fa5034e5cb864308fa11ec0fb8023173e2e740698381026a1402069c47d08f6008c5ce847108fe120448d8adf033612dc238847b08fe120423e891b118a07dc3a08023173e2e7456f89f90b4e2d3c68287d901a6213c48080390375034e06988370c022c84435887b0ea2240401c85350b8a0c941f1892f122d034e5ce8023096e11c423d847f090211f448d88c50fb212d425188c5141e2b7c41b8879120200e42e281c906420c9448b83fb01a60fb449881a90f5d169e5cf89f9118a0d1c0fb83d7074214041fd8601088e169c3da419b97321e943d385cb148a0a7c0fb8741141e2e7c5a0833d0e36204421d8860826b064c1c0847108f611fc240847d1236283c56f8347118a25dc22383d507ae29a42ff89fb039a2f242e5840f0336212c09a85e290c323141a381f7173e0f541eb83a10a0227ec1fd8601088e1ed40bf8bc8837706ec0d547d988fe1204553884b0b8a24023d7cc0f04a5169e30d8bc8805320f43b4876f108a05445d589e115dd008e01480c3184e008a1a0c6010ea2090411b402386822e7c1c083bb0052030c5ce847108fe12043ec86970f5e2a9c551828b109e169c5be827f054a1c5421d80230dd91f662fc861b0fb1008e011886086830d045cb4c2d940227b42974c2796c21a5a1a0cb9d068200a45b084d9926e30ba1a0c47d08f60b6422c8b9f173a283c23f848115be339422388c5067a2edc539871b173229ec0fa8987018a031c022827d056e0d0426c475f94ee1c5446288351666215442288770ebe14bc1f189e90a6a2454474840e92db15b44b683b8978b27f4373434792660d1a495c91d12552c7e12c825493af3d141e48f5b160614fc7eb8fc11fce3f4c4eb89ae8c3317e430c415782c6055a398cb9d115632c20b8c8a711821cc2014cb9d02e200a450b80c308e211fc56f87b10f66172c44581170d12154419083e707f624dc5898a3d99ca25165d88aee867711fc238833b173915462d9855086771ecc3d8833b0b96222c344832491171ec43d985cb09d223044a147838f061e2c1494317862e073462c41718956127c25784ad00522e7423d847108fe11f40b8481382b610c20b8c7b10f66172c3d48b99172e314c5898a1703ee030c49b834702fa116c0b883bb06421a2427488a7102505c65cc817117b22adc1f683e5181d116e59b85330da105c60b8845b111505f643a831680532b7c240847b018607dc5cf847d005218043a88b9d172e0e841be8945141e111c67288c5067a29cc38d8a7b02fa261e43a8cd481430a2c42780a0928b14cc22b8b99110205f602286de80532e5c5ce847d090211fc23d80c3173e00a41c0817d08e207dc5cf83810742145450785010326030c56f8447067a33940e685cb081e1a2458581ab147a0c940f3833b06d6326235dc19310ea17c44a282930c2a219c35d89830b7a32b45344945928a16dc4c386ba92ef283c0c98935088e231419e8a73039a1ffc20785cb0ba1222e15b86de843304c409785f10d76309c48e417d83ee08645cb402988fa11ec0fb8029172e1d045ce8b9f163e2ec456f817d0bfe25dc5e28a0f19ca30b457783bb08e211fc1908329004610ec15288c50b96222a58fcb9d005205f42ff8b9712ee2f1423e847b03ee1d0461680c315be2c7a640c5f1128a16dc62fcc330d752f1656f84ad08ab170c43a89f90ed220640e685ca8433140410c845708aa031406382b7008a09f24bbc47d08f607dc0148b970e8230b40be8b9f01862e74238847f09022b7c48d8b1f08e211ec23f81f7173a0dfc1be83bb12ee008c19049778876056c408871b12ed2d3e1be837f0876056c4004b1f973e07dc3da8500948b2d3c5ab47b5941e06a4223833d039a172c5be827f0ba316d42a8c7b504fd14863ff8a730aa222ec388829289b334144628b9918be336a18bc9f90b861ac40bf82478b9633fa10cc3890ba1069638d804582b61c82014cb9708fe334c5cf81f7018611ec238847d00522f840ad804507f6276c4b3832906420364011819f08760e8428083df17b2144410c80df13f634040d285330ba1069607a8b9d141e069440f867b09b21ad430a817f0b7e16e43ff872f114e148413f41a5973a283c238847f19c21b0435f86c70ffe0aac3118879062d0116014847d08f607dc3a0847f19a6030c238848115be091c522847d08f607dc3a0815b01ea11fc6698b9f01862e74238848115be246c5078b1f109e069401180450876178428086c103512c7e5ce8a0f01863384347880b0d8232ac3ff83210c46)))) (q (q (q (ReplayFast.packedGroup 6 0x26545978baa83272e5455d864b0325069621380f70c2211aa07bcb9f05261ffc5d880f714e5064e50785af084e05f65ca8a7d0dfa316c0fe82e282c7283c3fd415d972a1de42d485f481ef111c06dc6010ea102ce5ce82930ffe081c31140299ba603da011c029126e008a051c15d08a1008e01480230f522e745898a1716c22cec586405788060f941ec4023805224dc0148b61173a285c5898023166e1b42011c02916c22e645ce8b13142e11ec23e8adf0166008c3268649126e015c5868b35088e2acc55c8ab5014604d45cb81f5164a2ccc43483e3098622444f089e90eb628fc2d78bf90cc21c1c0dd40578f6213a4110894280472e74014802316c21362011c0b317322e740148a1708f6120456f81f715fe2e5c011813509d20a7c21d815b008a10c40c9402380522bfc0598af7173a00a43d9847d08fe008c14b83e700ae2e5c3d881f716c22e645898a1708e22b7c1a3813507aa036c27489fb034a12bc22d817d0b8232643448c0716de058a0d2c8c5122a29cc2da8be483271c6c19f41638c0e0c92079ca351121036e19d802881672b7c0148b9d142e2a5c6798b6109b100a6014864281471934170840f0269015e1fd89db07ad00a65cb8b9d005206945ce8023173e028c059802910de22041c080d900ae0e0423f848103f22ccc21d8aa715460a7c09a80f280af064c0d4884f095e12b41c0837d06fe008c5ce847b08e211fc2408adf00ae11ec24082a502c6036a02bc43b007224040d5805712d61c4c2e580391202232c2e2815f18f2342c3b541a990de20f20d2ca0f0337231466f41638b9606a2079c90101bf33a413f40db854a011413f871b0b82129a06cc61d070d00a65cc856b1c4a058c70786d50ee22e7c23e80230902213c6e082df017a33ec70d8e311c8e1e34422885505162b7c0798b9d1f6e40640598a0f19ca161c7e681f5068e3d9c35683731e4e3cf41c0847b08e211fc76b8cd306da34dc0958bc719f2328c72e839b051e00a443b88231c9e395c1c28edf0cc63be467b87950f363cd43ce8f490ec23d7c3dc83c916063f5c7f389af0cca3f8c7e98fc10a7e3d6c7a28f3119fa036419c80391dd6027477981a481b310ec022819b0e36316c53b84d70a5e0f8c4f089e90eb606ea014c16310aa2e7c23e80230902213c1458adf01e62e7405180b3141e33945cc80db03ea0e041b9847b08e211fc0148b9f03ea06bc01c89010c020c8419281ab0b8a1d440d683e501b21dac06f852b03d62ea2014c43b008a066c38d8bb118b60cf453b8a79167a00a20ddc637055906965068f0882c721d4051883c81e72e740118b9f01662e6406d81f507020dcc23d847108fe120423e8adf0956320c07987b70a2a14445d881a5173214cc0fa816310e9069643a8cd881b711ec23f848103aa24045a740b3972e036c01181a5173e2e7423d847f08fa2b7c16c81f5173206ec011847d01b62e7c05181f5173221bc0c98bf508f60b640d28b9d0a5206b405941bb968a283c1a3833d118a0f5438b89fb187e2f242e58617112624540a9852081b72e5c0dd847b08fa0e8428080db0046028c0d28b9f173a1454059429787c2189c1eb89fb13b62d944e940b3973211fc23e8adf068e0f544fd8aa501be2e64223847f08fa0d1c1ea89fb07ae02cc437819307f611c42408adf095e127c3a48ba9052e0d0450d87150ede1da40f585c1081e165c68486ec868324e420785cb0b822c2c344876b03d606aa14bc4af173211f456f889f037e16ec0a784a70ed6206438981690c66172c2fc85e0837711ec23e83a10a02180401180a3034a2e7c5ce847f089e0d1c1ea83d713f60fec1cc8a0f18ce23142238adf14e61c543af8aa7122a16ec2e0840f1479069623f847d068a0d1c1ea419b82b60d040224193851620f207bc66912d9034e21385ff0b5d028e3218b9710ea2b7c5cf8193090211ec5ce80d3004611f405181a51732066c507834703ee1d04238847f062e06ec300875101be14ac633871b008a10ec5cc89010072171419083250ed60f941f680d91996303c140829703d6095407b82aa83772e745078381004607dc23d847108fe120456f8cd3035e10ec022871b0ed2316c19e85bb0ffe2cf451e85ff13c2278c2978845148506be5d8890100721714190876b07f61dd451e878b035506961c081f718a206bc14f85c10ed2069421d41af8f4a1e9c2e58b570bee04d20cdc4ab01462e7c0c980d3004611f423d81f708e211fc2408adf190614cc28a851101e6240443a831700ae1f840fb8adf062e058e480803900ae2e3438d8297070503ce5cf843b02b61d12051cb9f03260e04069802308fa11ec0fb8741173a11c423f848115be25bc5078ce50336120423e847b08fe11c44b7819303ee1d040118b9f01a6028c43a8b9f0326120423e847b08fe11c44b780d3004607dc3a08163173a2c840c98b9f09ba120423e847b08fe11c44b78a0f03ee008c56f8cd3067210ec0ad80450e3609041a08c5b04660a2c0458a428147141405186010fb6058a051c47b173e064c0fb80d30a0a14542888875173a120423e847b08fe11c44b78a0f0966123c01181f715be334c6498339035e03cc140843b16b62d4c41380a3008a2c2438d8cab1766316a0d7c4b3091e324c19c80f3050210ec051815b035e213c41b419b973231445fb8b41118e) (ReplayFast.packedGroup 6 0x2e722e8c64d0206174245bc0c303ee33423c6c117023622da1dec78d07790c4e18983bc86db1e341b644ef86260db21dbc4ef076d0eb627783ac8f3733dc3cd4c4799ee3cda620ccf71e690ba61748cfa817b02f467d439b9cba0e6a61fcdf119f130de61b8c64985f33845c84bcb96c22f2a032c065172d18c656686308baf0a2c2eb433986722e420b8ca1302e104d649a8134886310c45cf4a2f945e2e7a615c10319312d462998c66919b23345ce486391da2d4224dc28b10c510f6513843c87db126c1f6472f8e5e2e7260fc7a5142a1c5c2cb405d8b8a0172600cb990f4e187443784e095c716dc35a43338e2e2b8a196c32d06661a6a381c07b0e052fe61b983eb111d2fde438883c95c72e6430f8ae2838b316c0e286228e4f0f8c3934bf5888e2f225d9c2f717652fce04085ce97cb21c44aa4095972a060c3ef4079812a01e2375c9e30dd51ef680c87bc97c306140c1827c97af094412a871b18cd1e2e7af8f450f152f1e17583ef19862f0e6098c9e9767061466e4bad90aa2114297453b8ec23d7c29d4ba796ca2394554488b96c2222c26c4b8d9a0e26ba349ce430d251ef67a587bc86bb0d742c947bd9ebe0f241d987bd16ff14fc7ad8b6f9e7a3d124d7c4270ffe26bc1494b4f89d2136259acb6109b12c1607a823095ff04b46404aef85262b7e0028592866b0dcc19a4ad18ffe29ca0d2c8c503492b2630f8b41123a1adc4aa87ff18b629cc3888aad917a17c2552cb970bbe145c0324a838c2a18f228cc61b0a31295653b852f07c627842d745f38be2317c2f9447f9f9a2e747db858708fd293e1688bc890ff21fc5e24387825e0e1a522c37309411da62de876892eb23944ba4a43941e2e7251fc8ed16f928f65978a30935f22f44bbc8ab0e5925d64628cda92db2d943ac496b978e33e24b3cf0b19f9232e4378b328c273b7c465432b87de0caa1b7c61306dd250e53d88bb14e5249e5b286a991ca1ed234ac8710d29169e1e08fd686c3249c1b0836f0b4e184e30986a8925f3bfc7808c471a0d23064608a088d1f16e452a40a381461a3a46fccfd0f8e2a0a465cef30eed22e6438889f818620ca161c6010a090156161812b00aa34da44bcb99052a0e0a430ce5b0735217e21982d887db15341f684a2909710cc58c47e190de2d5c59947db80820d123ecc5f715611f4e6f78cf88f6b2ab46368aa88f5f12745eb8ab08f230d2c528478b87923d6c581853f12e9199e3338de68ef70be41a247779e1233f23baca7914ee21d42e186b50b5a1d7e18a87fe8eb72c14148435d86ba303a3a6c6550ad91d160fc81fb04f91c1e14a82aa8c331e9c30c424d97e6093236cc7a917f908ce1198be104691b4669b8b91020a325235dc56d1c3119a62ff863c8c6721d45c446138ada19c210cc613043118c62e587150ed1093e600824e8c4f19c465745e18a7e3b7c7ad8ef31e8a16d67848cfd1e61120645984808b4f37946f38a57054e1e0a2b7c1f703ea2e644378b3289672c0c80c84b28aa33d1452343859cae0e1203cc0790e3914ee1e484c38f722c0c259cfd71fce19d44d744a785d62e9c1cf832689470a244b3448f86522f0c193448191aa2dfa23fc7b91606225c3c8447d90de237a217cfdf14fe3f8205ccb61142e1fea029c053017210ba23dcbcd04fe16fc0b04457941e2d8422b413d855604dc09e44718c2a11aa22bcb1315a10ffe01b8708851b0a341ff8966848f091c2e189f9183910c629583998a221d421bbc7bf06ed0e1e08f84270c2a15121a2c3ef06410d064558a4e834b172c67740238046190a052c6f705c1008e0118b95034a029219dc099052106964278b61106a1ecc2c08adf0b96069418887fb17390ce62d486c105650a5e13f829f0c6108862dc856f122d07f63d687130dd907565ca8abb1775071e4fc8c2a835f27ec4f9869a835b0c6414985b70db102960118b95109e02920d4c8bb124e245a0d2c1031759064e45e8566814b2e5c5cf80a503ee07d441e886f173103de2f882b2814b03dc0528b9d141e1c6442f40a581ee11f423d83470e822e7c0118b9508fe22045ce8abb1776192c0528381126a0e4c49c83a10c02064c4ae81a514361c4c0d4419397b20fec213860d11560a4c1f786170e9a1a3c0db85a50a7502960118b9508fa11c423d8b9d0c962aec5dd842701ee2204255849f068e1d045cf847f090202941fd8b830dea1bdc0d686011122229c06c8192835b1d44223889f13f106a60e38596834b24e45d6840e81b31e9c06c40a5972a2e7c55d8bbb0c96109c2d7808b0bfe0a4c45c8bb113f627a44fb860116362c843a883a10a52115c1be81a90e4202940d241a989e61a420d2c6df174e0f6207bc47d08f62e7c5cc80f707020e4c2808023126a2e5449c8b9f173a283c6338715032503de07b802317322e5423e847b0e8211c423f848119062e743008abb1776192c5d8842705262bbc44883fb114e2e0c26280f50dee1d144fc829f04fe184423541938b9606b207bc02308fa11ec3a08adf0326008c23e847b0e8211c423f8b9d172a0fec5c18adf15762eec3258a0f0e7e1bd43bb877b0dee06bc46280f7084e278c4f081a50c2227dc0d441af8b962df40d64193832617fc0d78b9c8327008c23e847b0e822b7c0c98b9c835f2e5455d8bbb0c96283c14988bd01ed06b6585827e8353)) (q (ReplayFast.packedGroup 6 0x110c1808557173a2aec5e382e517320e5c0fa84310ff20fbc14682bf05b21a6c4478ceb088e14c44fd8401018602fc40d8add0aee166449a893901ea1bdc13f88010572275407a8b990292051c35885ad0d6a18843ff8177000617d42c9828b13e226cc06787f3052127564da87ff0b7e16b22bbc8d301862e645ce82bf0aee1664001895501ea1bdc310861b1002000415c827f0b2626d40a385b10d6a05dc2fa828b13e226cc06787f3052105066a682b51a4a3edc5ce86ad2032161c50785990e0218043db8a7d14f614147078ca31f9a14c41c287b902823b7c3318c411e923d7c1e48b031fae3f9c2a383ad0a7219947f18fd31f8214fc7ad8f451e621ddc1d88cd5195e34e4695481b941e2e723f9c483052a0f2a2b0c7ff190a131a221c443087202ac4268a270aae0c0415f83ef0ff2172421d81fb00f61c741f0862113f615845a088c517911586180855707de0f840fd807b0e3a18844998545133e26844d1838719de27ec1518b9d0cb62e642b0886b10f61fcc37b86fd0526206c55f89d48ac32e744aa87ff15ba0b14223856093ab26d413f481b973a1bdc5d047f3973a206c5608b9d10362c842cc4561918a2f22109c20304261d1a221cd0516ca2e743fc83970aae2e640fa839d13e624cc32d82bf1a5221ac43d8a0f08862e745078abb03ea27cc2ab865b11de23b42b08b1b164233ac1bf837d0876200415280f51a7a2e822b0c9bf173a24cc56e8cb70ac229dc53c899f0fe5110e4e9816313aa27642214d3f8c362642694cb9d0ff20e5c2ab8b9903ea0e744f989330cb60afc507883710a2210c69f865b106e210c4288b9d141e2aec41981f513e624cc2ab89bf11de23b454f85610c022c6c675850506fe0df421d844710020a9437380f51a7a34a269fc9d302c627545658443958a14bc2218b1b15b934f640d8d3b933e2e122b0c5990ac2166a69ac8e516e134a65ce8ba102c620dc4e98acb13aa34a23afca7714f21d7a699c28b109e039a1cec39d07160e82698cb990a6634be0b9824a9a5b1bf437144678a66119a520cb990a6629023f6c1f703ea1fb44194d2b8f8219c2694c851108614bc55d8a0f17422acc56e8ac5163630a2693ce1716532ca41c242e5892a0b92146c4910519349633686db0fa52b8637b85988e1721c416d446588ca2afa377c70b0ddd1fce6148834872f1fcc5c88347072d20265c8864f109e202419c87fe872f1fcc5c8884f0aae0c0415f839709f62e743218ae114fa0ce43ff8bfb07f60f7c4fd893711b9335e2048cd6872f155c18084b7072e0dcc1c08c89091634921cbc7f317220c042ab8643109e0afc19c8b9d16262aec50b8b23072d349624e87f31722213c15f864306722e745898a171a47224459184268ff7063413e4397857e24dc2138891072e0f7c59b89fb11b11fce6918937057e2e74570865b0fe629dc53c8a3f142e196c5b189f3169e23bc3fd89d31596110a691c3ef1a46155c05584fb08723492691cb610602155c49b8b9d1626285c5738b9903ea2aec15f859901ea2c8c3fc81550876348a692c84d111d1fe602c87f89a472e640fa8b13178e0fbc49b869b111e27ec061884d00020ae459b8a85169e23642d880030b46164c2c184df16d218844aa86b910f2207c0bb85710bea302c1484d21909a10fa2bbcbaf0ffe15da68fc55916c22e7a61dc835187620ea66ece430735290e24e8a43155d0cce5cc8b41066531e60b482b294371b1c0784145943617dc4388144967301041f780e8900b20145cc492b90e224aa261cf0d0f3510be7db879d0ec22e7476f866318823d247af83c9085e130a113c22718f127fe5ca8287158521ce4e589c9106513965cc8b390e3213944ff88b3034221ca62bc3ef17b11e2e7db8c411e921e843b0878a969b22fc66d48f987fa33723c4c4270f120f8a439ca7111f221cc14943b78b862d321c8c3b7072126564cb8c57132934764fc8ac8964b07d45924d1b918a27e4504432b892a0caa68cc5c30b590cae020832a96ef05245bb4aff82422bfa68bc0bb0ca11da643a87689a2b1f5477b4d1383ea10e42e4843b0e053446001842685af21bc2de82d6997f145465f4d0f83120112686cb37088e13d2685c6df0ca134263ff880714e108ce1198b96902706244094d0784fe1704680c86f05ad33fe04e829099fb197c32e8aed100e33ee4538abe99a70bd46694ceb8c022c4c1d043c3966e33aa1d6c3ad078532b638c8cac98cb1b7c0188c6499f317144b043619dae1ddc4b38eff1e020d843df4cf7829e0a4a3c0c2110dc51b366b286cd1ac51dfe3bf87811755051630f89f9028a11ea67ac741182e13d2678cc17074133be1758650826b286409a4ced856a1952674cf0d1881338679e87c299bf0dcc66ec3e717b1336621d838889eb0dcc27a46138c263cc2668c04107de039a661c517011208d265fc511024d05066b281411ac514a621d83e0873314a41cc46dd8c6e1b72268c5c310fa1342656cb41118a29aa64ccf4b1ebd07ae6f281eb1bcd19265cc8bb304fa07fe0ff86488dbb1b741564c938a2e2c62640c9a5133131e60a48b5686bb303c1b1835c84e709cc138839e98db007c04c85948c932e6414c842081b3192406c46678cce3792633cde50f06379a3c5cf310f1531962048c5f887612a262cc293084e18f2629c49d1916) (ReplayFast.packedGroup 6 0x87c62c444383ea1d0416c8ceb089e111c5d8817d0526132446c414986022e7455d8b91109e190c19c82e5173221c40a4874108a2322406d843b02de27e430f8871173a190c427846d088511465c88643109e2e6443881490e822e7419c8ceb1a462ec445384510b4a2d5c41e4405880a120c4694513973a11ac5c2861504fe1ffc0e244a783ea2e745c880cf0f6e14cc14d81731762225c22885ab094d1326202848393f60f7a06dc3011912036430f8871173a2aec321884f05ca27e414f8b9d09061bf437b842704fe265c453844701b6348a241cb9d0dea188c2d5844318e22472228cb910c86213c29180f685732e5c3fc83ef0602347c172823b019e0ae41be8c8906fe10ec3a282a515462a7454a8b9d02de114440080f502b2120c5ce8b5b16a62a9c4218829099227ac29744c996fa29f453b8a7b07c62e14235827f0c2a1fea241c6910dea226c2d58a4b07ee29ec15380b288a334145cc416f8c4603d40b787210e36316a0b2c165059a0a4215cc3011a3e2e7455d869b13f608ec16c844711a60fbc1eb80c30ff20b940678aa715460ae40fa8ceb16fa09bc4da84510602347c5e38aa304762e7455d869b13f60b6415c8d0507de0f5c0618aa703ea33ac22388d304de26d45be8431080e100414680cf1046209c4aa86210c3609fc13585970e361e8a228c89b01ea1bdc0aa827f0c36293a194c61f17310ae65e38911173109be5ce87ff0dfe1cc4289423b972e0c0468f8b9d15760e04172823b1732142c300826f1546347c1c0830104760fbc34d84011732142c16c85330a2a180429881f50862111c49c8935173a033c15c8621131209ac3d1871b153a29aa15ccd1f06020fbc1eb80c30d3610044fd87f9178e12dc5ce8abb019e293c152818d02aa09fc24580f5154e2d4c5ad85e70dfe26d400387ff0b7a14bc36586b884df2e4442786430b522a8c0dacb9d0e6206d437e8a7d0dfd06d65c88643173a03dc14985a517f6103c4ac8ae0827b120c0da813c84d70e7c2f3832884772a8c30f88710602347c172838105b2111c49a8b9d157608ec5e3840917b22e4464b83f1109e190c49f82b916ae33ac2d282b30a46132435380f712ba27645e4423b90e20c0468f82e507020b642238939126a2e7455d89111722213c32182b919d608ec455895d12b2114440585f10dfa275211dcb910c86213c30f8b9d15ba166459186f704fe1694159873f01ee1b0c362826b04762a345e4826f16a62eaa527c69b087e27ec527884c93b308ec56e49d593be1bfa488c61f1a3e0b64223830107de1a6c1eb89fb01862f24488870a81ef2e4442780f6912b172c0b148878d6a16b43af404f8b26013c148482f959a33ca40ec5930b0509161208245046d206e427881a90132e7c3d48b8e819f202406785891739206e1708834885710042154669934a1afc3344809819e2d845cf441f8532107a3fdc9b505251e8e14a8b1e8a773b7c3318ef918821e547a4879b0f4614ea3f9c84d07b916265cf89370b1114de5cb8ba9181e0a0c11a429b8a6e0a6c28447dd909e190c26a478d909a0fbc1f0474b85622eaa067c0cf172d09ee0c787fa84ef09ec13b82908e8f17242454399885a0e62380cb99053234c2351c1f90fb918be07c85d68b5316a415981770e7d17ae40e84d70bfe2d722bbc7470e9631445cc439d96ca34d21cbc1fb00e90e2e1808894819f0e741c58381173a033c5c88643109e0ce41cb82bf06fe2aec6828b990aee289c2e489f90ac115de0fa8b9d15760afc5078d230c021414223855f038d15862af8427053e2e742358b850c2a1ffc4d786230dee09fc47b8abe8abf2e7437e8a7d0e0111b64d2882f1222157a221c88705261bf44ef439d8aae0e72214cb910c86213c3c6827f0b4a17ac35182b287f72d945d089d2873b033c5c883fb13b62e74321884f06720e5c15f893313e6110c5cc81f510120e745138add058a111c46c86fd15761c021cecb9d057e2aec16c839d19d6111c6968428888727cc4998b9113b62e74321884f0672187c30c846b183e2d04213846d0dfa09fc2d284cd157623321fdcd05019e2e645ce83fb0602155c21c80ab19ae289c55d8b9d1722190c4278339057e27e4221886b10f615845ce8b9117f6269430a89e313c211ac297895b15b915863ff8add0e020b1437e8447052626bc46c824912be256c3174443973a2e44321884f0672219c3ff8add0e020b1437b86fd088e2364207895f12b6169426643fb8aae0c045ce80cf1722190c4278339072e0afc55d82d908860e5c2ab82d906022e7455d80cf1722190c4278339057e21c45a282b919d60fec5ec83df13f624743ff861f0dc62f045e486fd1559110e5cc81f519d6111c1fd83df13f615846358a7d14f6166446c85f10dee110c2074561973a0afc5078adc8887169415943fb973a0ce45c882bf07f6202c3ff8a0f15b90ae60fb883c829307dc41e40cf9a0a033a0a3c80d0525050630f895516822e744698560809f020c02740cf88860c043fc814110ea033a0a0c557015610e469040cf9c4a2e642b58443178e353415a868d017a002c3b887f90aae0a343578e4f03ea3edc5ce83010d5a3cf47b38397057e12dc218839d05ca3c9c6df8d251c3a1eac43083bd1576033c1bf837d1912200424580f5091a3b5c14787970a821e743b08140819f))) (q (q (ReplayFast.packedGroup 6 0x5265c8828719a105065ce8abb141e09da09cc5410f39001e2ab8b9d000e2e443218141109e0ce44fc8139144e10e455d823b029104e600389f91722213c321833902722e7455d8a0f047504e60a08b9903ea2e7455d8a0f0271052613b842717322e742358615052610a44558561087504e613b842711b211ac2238b370c2a04e20a0c0071722190c42780590282314441a41418c86213c02c883682731d44300826e81c7152c14640db973a1bdc50a859881ab2e640fa852b04be0942068c3ef0876345a067c34b06a20842065c8710809001e00384370872120c49987f90876172442683970c4215144cf85570f1a101c200838713e6196c1f78d1700f61d1451380cf140e334c1468b9d1a0a2e6403b80d1092e123412a8c0f12aa21ac43d80cb13e20b4c141851104d503462ab83ef1a2e167c1fb82a9084e21d44aa40cb892e259444d88510a5d001e06785570ff2001c151861b00b2046c0818b9d096e194c3f68b4f019627cc0688abb1a0a2e6449c8545133e268c6698a0f04ee109c06a818d0aae1fe421d82d90a6210c455d8cd3051a11e41a2859f0b560d3c1a68273073e036c141827d00f627c43bc86fa81ab122c3f380f512ca233444d8a7710ba207c6148acb167a2f12068c43b04fa0b641688bf48197155c02c80070ca61fb408d8103173a033c25b8b4f0e823c9c80c858719a636fc16f80bd001624e47078e1b0eca186c1518abb1dae1fe41f786ad1e7a1abc7db8f67178e13242418d4d04f60ad4507848b1a4a09dc70b8e330d3e0db40658653127221c43d38141113e2ee2065cb991c4a15ac21888011946393c07a8159073625941478a7b14fe1e5c36681390a823f343ce876102c9001e003839d1739001e0038059096e155c2488bc7173a2aec0678cd307de283c13b80e301962c4c59b84d908ae1cc43d88b9901a206343f3848b01ea05644b286a514ee29e406a89fd13d630a414d40cb896e2e742ab8abb141e09dc00380cf19a636fc16f80bd00162f1c6a682b51a4a38743b2805909223d9c2c38ed707de1ab479e86af1f6e40643a08f270196038c5ce8a0f000e01642ab8491178e2aec3fc80cf10e2307c30f8141099227f44f58483031a20dc42888430a5e1cf40b78a9f19f6089c13f40cb973238943d5856b08620db47278861051e1e5c2a0879d0ec2032c0c687e7091603d40ac896514f629fc36681391f9a0592065c55708622e7455d83ef140e0a343fc843b09061a6c16c82b70802101c22382c904d6164c14182950195035646988d913be168c2d8881f10b21bea068cb9907de281c3fc85570876120c0a4869b149e0adc19786210592292c068859301aa129c11a41658f72059414dc6f513be16ac15383f71495059615a8d25109e34e47078ca30f820e143388edf195e198c1d88c410eee133209cc4b70aae06342458b9902da0fbc503828d0a66296c233829b14ba225c0b2856704d60e7c09c89a70855089e2df816081c72e7450780070aae030c0a482a5179a172c67d400780b2155c2488bc7173a2aec067828d0ff20fbc1c0893707ae33ac34d82d90742030c4fd8401080e111c2888a0f04d6001c071828309ae2e7450780c318c621c430f870b1172340c4aa88370d6e089c137885102c620343658ac51596294c3a544d79732303c14a80cb054a05b420785bd0f46188443a86b08197155c34d8b9d19d60fbc1eb8cd3109a293c15b8615065e09bc52580d10b56032c4f882ab0f261bea166c2cd06960d22266cf491e623d7c4eb44c9802e0df4527844705b1129e26f8b688923155c0fc88b70291120e2ab884d029111b64aa84c688a318544c943598b260d646074443979e09f2202c7a710650eee42683d685731e3c625829284ef2e7437e8a7d0c4509560fa8b9d144e10a413787ff09c63154311855f043f2bbc169421184ee09ca0a0c871028106d64508772827b284c67d40f78e2a1dca02cc05916c22e7a02ccb6500b1036e28582d903ea1444607844717521fd414182d1056e0b245e486210c3e04f412a405996c2036c108843901ee0e04644843b144e2e44427864306722e7455d80590602033c23a8443056616ac5c183bb0e1103de06d8a27085a084421c84370602347c0678cd701ee06d45c8884f0c860ce45ce842d144e347c553847516a62a7454a8b5b16fa087c5ce86bf09ae0ae210fc2b3185e169433f85f90bd6071413f40f79722213c3218339173a347c5cc8b41183e087c20287ff01ed110e5ce86bf04de31544fc856088532e743ff82b984de188c16286fd088e064a0dac21f1722213c3218339173a2d4c54e8a9516b607140da895b0bd508ee5ce821f0dee2e444278643067206d4311895b17f61ffa0c9c42703260a4a07bcb910c32307c4388643154e2a745be8ac918b609fc21487110b4a03da10fcb91109e190c19c8b9d081e169415986bf0ffe087c56e895d12b2133210fc95f12b61332108c0db087210dc68f884d02930c043fc843e81b70ae468f823b154e2d4c5518a9d16b62e5c1808b9d15762e44427864306720b940a481f50e82110c1be8c8906fe084425b83011912122c246849103ea1d042188b9d15762e44427864306720b9414f80db094e05f45be842713f2144a108c43b10020a940b780f50d221bd410885a5084e2df413f861b0bf216bc33b8a7b14aa) (ReplayFast.packedGroup 6 0x21c430f8200827f04fc072431f863e27c250ac70f0ed1252e4a58d3e94270ff42a74a03973e14cc29e481199b22e7a3b3c16d10211d8e3b3876318b528064fc8892933b17fc4ce49fd893a2aec0ee49f1893a189c19049eb9736022428b854e9147239445149df973e1ec41394989931229b2384c845175a1c2455849d990ea2bfa4c1c98913061ada43dcb3d10f62b2c5e241df83be2d224ebc34b06a201924eacacf19c9210e2e58842937b2b345d34091812206ca4dacacf155116e614985f10b721af24d3cb43166e1d424cec6bf134a2a0a4cdc8ef02c11d26216874892f3312467b43b790ea196c1db496f892a0bb465d496b8ade2e5a0bcc5ad0d6a05e4149475996c607dc3ac48e19a9a014c69b44c191c21302385c9f90e15257e4378b6a8f0f1e1c5ca42fb83160bec480469d8e9e068434e495d8cb627d42d6495b857e334a0aec15d07de2e424acc5b70ef2105a4a0cb9703ea160a49fc1a50ae62442490c61f13e621c432d86b6923b28845678ab092232b342e58aae917f09fc45f8c9a92132b344a148b395aa308a3a4c495121113865cc84e10c2e2d0438c874911660a4c3ff88bd14e92426176896e808f0c2402348f385ea089a473c30906d1233e21c843a919b125402080ac905b20b441886b091472d9440747258e4a224404580e690bb2b341e14859800e0b945ca424d929227bc473865f049a2d7c4e9424d96be0932362c6c5052501860308b6890a302ec4db4843944220be5668aa888bf0bac22f424d8cbe239c41482f50fa223144f78a21159a2acc24b85c10d4d092e126824a8d4f2454490816106a61a9a414ca21159a2aa2413c53f19c23d7209ac8e30269207e5cf8cf10a0d2036437883c880b0dcc202446f8b862b6c23747c185161352292cad70a4913265c8841509920a42292ca010a4900a6095802887731f041dc8b948c8b19144f98526871f09fc2de883e85d30ba46f280bd05be37046df8bef1bcd0e361c7838c80fb01f45c8414594320512068c2eb01a1013e0278b968b5316a45ca480b926633f2205c40b17ad1b8621686e08b6316c45c8438b84f60e2a404ca21105d119608d84648ff723cc5f147f581862fda2e8c1170ba1069608181a4810307ec04047ed99862e5a1ccc399173d1f9e59c8b9085cb0bb417247e5892a290a27ac4f5173d1f2e67a8b9e86570bd419547af99262e7a374c4950f5d14f65cf853d0a01140e5cf86e918d2140a2a1c543173d1c0e18188a283e707cc3814305860a2f3a06cc93901b11e8e692896a8f27155c17a8cde8aeb045c08e8b9f166e15d23c7c021003a0b223c3c0410fbd1d36300897315551d2e3ff8293117a29b239fc7e5172918ee0fb860115ea0e82223c4470c75171e15f82bb0b8e2e6a2a7c54f173502365088b9280ff023403f473d83ee111c57b850085370a6c5cf42d596820b52395cb1112811ca637e82e28dff2c6c5908baa8d730aa435c449f8dfe2e6a014c029093d17ae2f58b908e432aec1374599966e266a1c6c2bf071a2c142cc4709947a29ca382cb95092a01041fc859d05da027454982bb10411bfe5cb851703ea1bee5cd8b9701120e8c1d3809f015e013a37ac87509d22f7a329c6150c49002643b800885670c04329425b8be20aca0eccb9d142e10920c0c25b03b20602370c5570a662c922aac555080e0f7a362c6fd13cd1b0e098812d159e304235cc5f10526185435c45fd8b7a195c2fe44cd830e2e52050cb97109e028426646a799560c8a058cb9b057a294405887868d3f03fc078454f85760e8a075c54f0e5501f65cd83eb00fa1a7c07583a700da28ea352c1230f951a7e5cd83eb00fa0e8a0d2cacd03491a4624a8b068cff2e6c28b8373074519de5a086171791194e1f58c9c8c9707dc3d485d91731189e55d804117291866061864f0b1d16c64268a0b04f916ae5ca884f0c950ebe1d78b988b4b2e7c5b18949101231bc50145a3921209f22cfc089172d12ae0438232884b180428b86e885670acc212872901160b441d1449f9ba62e546df86db0e99049e24f84ab024d0c6e5128acf063501be507806e8ac32b6c648453b94222e72291cadb14d510763d8841c81d32e4401e812501d113064f784c08a273d7429f435f800615ea047c9db011d0d7612d825d06ba0d7c1b3829080cf021c033823289e3125400c801b19710d561aa8c0e89af24f427844cd83ba0a42264c08501d5129e1fb87ce88871b8422144918c9e030c4de8b90890721a443b83e2846f2e5c140823688f70a1c2c9804f02be160a108c211173d033e5cb815b019e08da037cacf18c1019e5cd806f15e2019a23cce171c66233a236c71b0e32092a233cadb19590e964f788e5118a2452033c06f00ce0e9222bc7ff118a29ca0b5c2910b2605aa215c5cb08f510a60208704880b0fac68b440393f218544ce43f5881a100c0ef438b84fa0c1c638432f8ca620ca168c3f512f10206006837901021c72164ca570db62e5215bcb9f0f522a0214dc7a90dc90a360fb8232850721ac5d54273973e2cdc62e426b918a339a12ace0f172e2e64712856b0c4d08ee4fd840910cd089e41084950915001e1808006842314cc177418d9e7a1ab429d416f8aae0e2a03cc27d0e8a02dc03c41658876335a003c007172d05664f9846c80b32e744558ca4800f2e7400380590b11)) (q (ReplayFast.packedGroup 6 0x9742f1447f9fde2d941cd83bd070a1f543ca8f3d17322e7c5cb81f520323bac68d82f91dae337c76f8b9b1e4e198c77986ad0a8231043ce8f491ebe0f241d9847f0a66301c7db8b0307a23f0429f8f5b1e8a3cc43bb8eff1e0228343038847189111fe79e8b9b0d5a1e747938c411e923d7c1e483b3203211fa329c4091fde2e7c5228b9b1e4e1ab42a0879d1dae2e7c2048a4517361ab479390191dbe198c6208f491ebe0f241d9847e8bc709844ce86668b3710cc4084499918a336a0aacb9703ea1ff421c815487eb18dc5d540b38c2a02ca1e7c9f9173e07d40c38487190e1d041d085010b862e6c300826b118a1584398865286af0d74583431f973e14cc68f81f509e90c0e10d858a8463109c44841ef941e2e720e9c42d140501be7b3806f068e2e6a0cfc5c500b62b3463b8875170e18a40cbc789170901be5cc819f172e2e7c7b38557077e0f3c0fa828b0a2e177c0cb89d714a212740378b9c833f2e645cf8b9703ea3d9c3a08a27137a2e645cf8b9703ea0dcc3a0843708721b7c5f988210b9200c44ba8f66832f27cc5cb81f50a2e177c57488e5159a224c30387e514a1033e5cb8b99173e19bc05d828b032e213c343867d068e033c5e38b9e8333057c4a0419797360fac1b985e283070fe44f5405580aa213c6e040fb86ae0d5202acb970f46067c5cf884f00aa04ac69b82b51a9a1a1c337867d0516033e05d8b9507de033c56a83ed008221d41ed86bd1732188430a861b03e607d42f180c9068e0a9450283dd18ae040408a85571a3e26b407880d508aa074c1fa8ab10816127410b81a6819f21d435e861b01920a9421d8bb30e2a2952064c42b0b962d3202ac2df0f4604ac69b819f173e213c345866f10aa211434182b51a9a01541c0837d18260dcc1bf8b9b145a27cc5b289d3173a16bc58e89a51342319c3e98ddb0306374a02ac7a3056a353416f812b1a6e067c5cf884f172a126468f855300aa02ec1cb807b01f61d5202ac0c9006a1c0c18180551ba6376c3e98de5032e06646f28de703de1e3c2b782b51a9a04ac69b80bb05160fbc11880830d9d0326175828b0f4604ac69b868b0cde1a1c0cf8b9f109e1a0c42288550932347c2ab86970e4e0a9415a8d4d178e19641df80cf0c02145c5ce8b9b0192166c15f831f00dd033e3d1812b1a6e067c5cf884f172a1a2c343828b0cde12642ab8d1f0ade1a5c341884510aa1c9c15a8d4d178e01041df854d0aa6033c5ce8323093a01ba118c231197e03c23aac3ef0bad1c9e5cf87a3056a35340958d37178e09f400085571a3e2e543d182b51a9a04ac69b80bb0cb20efc5ab8b990bc621ec3d1812b1a6e24cc5ce806f063e2ad415f82bb0e4d178e5cd849f0b8f0224092c125007603c224cc7a3056a35340958d370cfa19bc343868301760bac2f1865087b7170c43e8ad6833f067c49b8b9b12a2254c47687a3025634dc343866f056a353424c8b9701120fac05d83db0202175a24cc4990f621f6a24ccb610d2d067e3d182df0b8e2b1c4278ad31ba6376c3e98de71bca2e5415a8d4d025634dc05d866f0cfa1a2c341828b10ea2e5c5ce895b07d6022424c86bd0c2a199c091825d01e200d40cf85ed0471126643a8b990f52187c24c875515ad1af62e186bc92b72e6c589895a95a70ad46a6812b1a6e0bd45ca8b9710ea061c05d828b17be1b640fb8b99147a0fbc020849515ea020c41c4ac78f4604ac69b868710ea2f7c3d987b10fb528b61f782eb193d1f6e5b0842b145a1122355ca170c71171e3d1812b1a6e1a2c34182f107de23b415a8d4d0176213c4228855172e1aac5b08b951736171c17887db0dd22e745638ad307c616ba355c0170022022435581010bad23b65af88ec8b8f171c5ce4af58516175c2ec841491db25244f987a3025634dc34386590cde1a2c4e988ed0de923be0918c208cb323bc32c495b92b6166a51ec041092a0fbc17a80ac86d302dc0784183972a04ac69b82b51a9a0be41b4827d03062e745078a3c8db7374c36d8a9295e311e443046cb8d9618f2201c9a508052bbe499894d1736145c177c50718320bba574c019003e0192014c0290ce12b8e4628adb18851e5e4628ae88d4710d4351466987d60eea2dcc9f90cd216e23cac7950f2e333477b4ae1918a158256ec12b0ca92b5e30f86bd93f21af2564c54d0aa62ea2560cbb318bd2ab65b2896a83bf2e541f681de953f24cc5a54a939bb61f4a546ca0515070fbc1dd4a81940a213419a445b926e116a392ca27085a29b2139ca1104e5158e2b183f10e4907a65ca873f034e07a46014337866e0c8a528cb0714a200fc552424f96d2093a0dbcb89021211b20d0c1a1036e149a538cb37126e2c32535c3e719be0dcc32883a494bb2f9c5ce455b8ab620ca0f7c1ef0efa2e5245ac8751079229645a88a519351aa656a86a894b738c472342db90fa0b6a52bca0f159e29c252acad51711294e5b08842949f0be41768a088ebf18044b983a287572b3c1d546c995762ac213ac2750d921d7a51ecb95147a1e1a525c7ff0ebe2b8a238c42708e20a4a4c9c6150d6e06e44c94a438db62e5218fc627093a0c7a378c72f15ba1bc424e873e947b127424a8c60944b177c24a84f10f220a4250cc04502b60912375cb5310aa1baa48fcb61173d054e0a9891e82b321c430f815893e328444a142019732) (ReplayFast.packedGroup 6 0x174e06285d287a3045c1e842ef85de2e7a341c1f10ecd19ee4f9894a8cf32d6c43d4047818e011a32ac0c30f81069608381a4827b24d409e44ef8b5a25e20f7c37103dd0c4e3b28af106250f6e2338b9c8193032472784ee819303246e082df017a002c3b28e1b1c1d032633d80bd0d1a04ac69c8e4f0caa190c43a884f09de20f45cb8e0f0daa1a0c3d287a707b619e40644683973238942b587708cf7002c7078e1b0eca393c2774663856a1a3232ccb61142e14b232ac0bd05be1a346e082b50256353469c857910ea190c4278b9f106e2d945e34653973238942b58a5a810b048c04280f08c93105407846318b6e2ef22ccc8c50b31178e5d08ab2899b001c266446f90ea11ba2efc879082d174e1ba8bf28b73347c5994081802602022c5c715151115b64718abe88cb11945c886428ac321bc36c453f8e2a106a29ec3ef05ea0f6217ec15305f911965b08465173912665cb80890a2e11fa232c4650aae14fc5668a11166e2acc24c88c508ca155c0618a970a7a2e6c32d8bf919b514fe061814b18e6222c5cd453d95762e543138465152e125c2ab80c31116202c5cb829f085e147e0c487de88cb2cdc0618a2116c22b344da891d0296238c5ce8abb11162e545cd849905c2119224cc715083a121651b891288ff2e5c0fc8aaa88cb163c5cb443596c22d3a217c2f5087d09e611782790e9d108656d8d0687eb2c4c5ce43e9979a2f9213ac2750a5d0f9615f8cd287a304742658464879f2e5415e849519fd074e0e98b9e8737187c4f98990870b20ec61e883c860716f443a886c82a7054c48a42e790a22e42171c8df0eed0b6e4a98b9e80c723944a6837300c6274a167c7190a450abe28b8557085a1432144c77712ce33343df425f87de345a0c1c183173509565cd81830e8907be63a854e806700cc13e41df973221f438982e68377235442d8292836f046c081811915da257a0cfc9f305b5065e5c8807b02910636507863482ab29dc15740eb8a3e0a241f480ea82270bd42ab848a808b10e402241118c9e2db2084cb97050e1762082c0890ba503563d88c26819f262c4c440b396862cdc29e409b900631345cc406f972a2aec17140559c4a2e645cf8055019e34dc095868d017a002c70e87650f56213c422885519460e6c1de806f0136347c05980d517363c9c2a9854d1c9e0e143ea8fb7173a1e542a086ad1fde3cf480c8ed71dbe198c3c58a0f1dbe2e7c5cc8b9703ea2b547f790190b0e06347e68533021221ec09a8b99172e27e46e0825904ba097c130835d06ca26743bb8ef307623bac12a840905d6203c33388e90ada067c32a8dd30d4605cc25f81050c91042655b871b02e618ca082c2cf0691035606a82f913f20bac4628a0881ab026c05980d517320f9c5cf8b9703ea0a2c28b85df15d22b544fc8a510c0e275c46285c3122d03565ce849d1a3e283c31c40b38aae2e7a04dc0b317322e7c5cb81f501aa04440848b9f1732035408882a50166026c43d8acd118a27e45ce8105089234ec384411190ea2e5c0fa843902aa343c38d8a5481ab033c69b812b0d1a02f400580551c3a1d943d58e251732328c1cd83bd0166026c72783850faa1e5461c86970b8621d443d89f900de2154422884f173e0a2c08880d5019e34dc095806f0166026c5cc8e4f1c4a015465183850d1a02f470e87ab07361f540058765077a1e5408885c3159a2e7c5cb81f50a2e0dcc1d08437090a1b7c53540d597360d1c06a843b190e044c5d98c03170e065c3184113918a27e4018890e81ab07bc56688c513f22e7c0dd85c313f22e645cf8b9703ea10dc24284870dbe335c5ec83d509320f94089810d022a103447482fb01aa102c2e482a30b1606dc31541bb8e7a2f2419e8a73173a1a8430a870f14ee14bc1f189e1037506de10b81de82232e645cf8b9703ea042479e8b9f0d5a0d1c082880f05f2337c79385411fde3f3480c8ed7085d04265cd8109144e1d02084c80f11460be466f4105941e2e7204dcb97173e2e6429981f5173a02cc61c8ad510ea06dc5c48c490e362adc130809b054a204c21a87b50e82140428286970b962e6c1c0860102fe2ec42dc409b973e2e642998b9703ea2b5443a81b717121c6c55b8c49016630e4082800d0136108421d81090606207a082cb9f0a6607d45ce8105053e04445cf81f5173a19ec36086730f962e6c34b8427039a103c2d741118d7a186c31685f70222042417d8697039a11220dbcb97173e2e640fa86a30e02026c5d98105973e10ec2198388816701bc5cc8e2500aa328c42780cf1a6e04ac34680bd1c3a1eac00587651046393c1e88b6510462e645cf8b9703ea2a9c54a8a9d15460f3c059844f10260df46328d1a81672d945cf879317322e5c4118b65154e2a5454e8aa3079e2d6c5cf81f510aa21145cd80b302aa1264632843710b102ce46289f9173e300c6248a090ac21e242048301115a09b40598381038e11ac597861507e902ce60189f907aa04140db8b4304d62e7448480b287a32b545b2839b077a0e143ea87951e7a11fc3e384090ca63fbc5b28b99173e2e5c0fa8dc11a6e04ac80c8533063e3edc5cd8f270d5a150476b879d1dbe1d843318c411e923d7c1e48b0307a23f0429f8f5b1e8a3cc43bb83b104aa178c5cc81f503c21a8c380856d0da22b022f1cdd31712195438d856d156e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac23c800b173a0a8c1088ed706da2e5c70b84670f2a1eec2a08e251c5a11545cf8b990ad63cf450785871f9a2b544938f671fde374c3cd8d1f0d92393c6e08c7d15ba262c1b08f311f6e12ca3cdcb9d05462b544938b9b08aa2e7c66f82f91a351c9632188750e4908465c8879b173a0a8c56a892717362e445cb8455173e0dcc28b841b1a3e154c2a688df0ade0be447488e30fc22e64299821113ae289c452852d172a00e4583835d08a62ada3cdc64310ea1c9652a8715048d106e5cf87d319bd0a8e22a8b9d17362e5c5c882a310ea190c5cf84d115fe106c4628b990ffe07d42ab8d0d0e4a1d02151cb9708aa2e7c5ce8a43054607d42338b98854711541518557173d0a8e5ce8a4317222e6c22a8b9f0f262e5c28b8373118a27bc5718adb05de0e845a18a270a46339438a8947112a0bf42d5879b186232cc34882a300722e2a521c455173e2e445cd8793155a2e6c22a8b9f172e155c3e547538c8621d420d46f798f6299215bca11056d11565c8864310ea106c56a8c270f66115220dc6150d7e1af21b0ceeb1dae3b7c7798b97173215ac7128e0f05c60d84521836e863b13cc18e406f972a2b545b080b90f8223a447185cb09d2106c37b8b330ea601ba532c66706de0dda52dcad5142e23945af8a3995762aca3eacabb15610cd617a83348bf72d842fd47ab8d1a1f52336c66d0f5522b64118fc10d0222b451c48d7996a3fbc46b4a519fde19d2417c8e5105d2866332854714310f861f78a0507c11e9e49987a68eab2de43aa47df96f21f7a526c5bf0d4d0b5646282d4949314e41c84a198a720eb2259c7711e8a1d843d084b2931f3d144d185b485bb0ad44c782dc89671ee41e484b291af1a047f38a19075913fe4fc88d709fd28e67f38391143319d429c49ab9f821f6a3ddced7051d0f061e087ba915b0f047ec482396061eea3edcb031fb11e867a58f608ee33d243d047659e923d8236ac6d50ee1002e00587648db31b543b24681a0321a022a3d0190a8d14e680c85388ae715cc41145d1972e07c450c40638c9e018a179c2f311590d664cf8358883f004c3ed4355883e2e6a07dc0fb06a9016e175805a850b252436c424b84962e62075c49301d501160fc804484cb23a42e840b5935602d20edc1db050a0a5409b826493ef27e4135487794ca299c2b346e793ee2d6c43b86e6907701ec2ea47d385ee20ea16ec2dd0fa528ae5678ab094470ad46e08abb191528265e18c9c940715043cf41ff973205cc0ff49d7973e174c28b884a8f8f18841db47558eaa1f1c3b349bd941e14b24d6cc2d110d237e56a87b49077237c41d42e39dc23bcc171409b9c76026c71c40218042007c63f49a3823e0484497499d826204cc497401b8032006c63f498b9dae1c2212acb9b03f20de412a46ab96c21aaa47ac8f511fa1ed20aacac5156a05523cdc8c50f3526264268076895f12bc21687fc91d729e453b88ea8a1b14ac28647fd830e1ff21ddc7bf07750aae5d9843a84cb0994155496785123cc24afcbb30b9118b623585350c59252e4fb86e6923b23145668a7304060cf2390cb9d141e1c82470c2b511c204aa487cb9f085a155c40848ed9e5233a246fc017002a281447c48d58eee1d9a466c84d17f1230617a88c091930f9c1758d0a8e133b7c38441518f7e10fa0a6c151029a17d244ac8c915a11e2e56688948e131c243c548c185f22b34554484b90962e7a45fcb99003231b2456c49507ce2c52031c9ef00c522965138475093a18e2094c8750251224e5cc82991a5d1d6e5c88041092a23343ad8322911724dc586409182be02421b7cb991c4a15ac1b7487b8ad6349a42dc543147229b2428c9590325107e0448a48874b107c5cc425190f221bc128406b959a0e92030c06b00c119c676f867090772e7c3a287ca9047301413f46e795962cf4373481b8b56109a16ac9f905a90ec677083b090170bd41f783ae897f27e447188c0875f155c1dd42cd93e6196c4388bd280b712fc02d840905990b2e13e83fd05950cee5cc833b075d13be2e184ef0251200e17a8c5683bb2e540c3849503b91ff624a81128fbf130c3e3875e8fb702fc52647d582561b6c6e044ab84ba12aa3c5cce90f161f1e6668ef2835b21d40d647c18232046c3d9881a8dd31ba4583412b82561f4c61f8bf115b915a607380f10c861b1c2b447bf85d60be468d47a793de0bf23c4cb430a6629ca364cd1f0aae1b221cfc52b0a620e7a1a0c2930ffe0d023bfc61519010d6e427883c86b3268c3bf878886ab0d541ad859286ab0d541ac42af8a6607d415747a393f22f2238fc09b0e3d1e6e17c82ed13de054a3cacb991c4a15ac7168cdc8f1f0be41f788e517b11aee76b8ce90f162834779878f04d23b7c35d8b28856b0ad43e98c3f17e233b2189c6d506250b7633182dc8f173c3c62047679e1e311a3afcf0f0f351d567868c468e4f1f543ca47098faa3be2147c28f0f2919c61478ef885d30ba470d466d85d2387205ec0bd1c35002e05e800a87730ee4338412b825619b2346c12b0d190ad615a866c87bb229413f433785d60cdc1ee46d995de2e7a368c7a70f4a341a352ccb3117d0e3e5e6838e8b5316a45c8458b9456162a2b6ca230ad904160828b9684bf0bac12f404583120112046c08d173d09ce1398b9e8d432c4c3af468b8d4a2e422e8c1070ba1) (q (ReplayFast.packedGroup 6 0x9a61348c7c877334dc5c88d4d0c8e0ee2291c7130b2d0ade5cf85230dc9060615b8b9e82cf059c0c04589973e2cdc5088b13126e150a291cc6f0bdd143e4c2827e81672b6c4628ce50e1e289c05985228a1b143c286454d96ae1a5a28cca0f145512ae2558b968a271f1441344e596de1e820c0c15f030110ce06280c70865081e103878088b72e6c4d2845a89b3283c5668d1c89672d6443f447d97321ea442b422d94fa08b2239c9f310cd116e2ff860c85571a8c155406396ca018a229c61b13ed0c5e55e8b530c7103565b080d5062e309a19ccb910c86213c19c43e388e60f8a1dac7b312a21b9210cc64304310e26360868e843321c410c436b96c21ec441a41df83be2e621b2c71910fa18c2138c7a910e220ca11bcb9718fe0d941388236863b2d842be43178f661122118cb990f522e6443784e4801702f400542118c2a149a0efc7ad03bd00a669b80291721074e5b28863136903ce2e2862881a7034c14940df8c42102a037cb9d00de2e7c1088b9101e6036406f8b9503a6347c2ab88df189e172a0e9cb9701be2e54079847d173a2e442d5846709a20844437806f173e2b5409a83470836074c2168231062d074e5ce80f31722084406c81d28463109c23381f507261edc5d88945052627844f18617132a2cc459f87e90639037e5ce8b9104222e5c03780f30462037c56a8135062d037e2338b9f085a155c0fa83891026134406c886f026a0bd4643837d08761b7c14f80df12010d5e46f88e90fc10c5e4378a0f0da21382118c211173a03cc5c880d903a704d456a886f118a283c38c8b410842231c44c86d10dda244c51b87ff1916241433b40f3972e08c40378b9104222e7c0798557173207d40e98317172a213c5ce85ab085a0e4c29987510c022ec40ea82930ea50c5e5c88211046201bc5cf8b97173207d40798557085a0e4c5ce81d30a661d443008bb11732204c24a8b9f0aae14cc0fa842d0ea218041c9844f03a62b541be837f190e243c47985c30072008c15f8891134a31dc4508783035503ce5ce83171a3e0d5c79e80f286af26f45ca42e38c8621d402a88a881e72e5c5cc806f04622e4410883471f6e3d9c69b8b9f062e393c5ce8d1f11be0be42a6855301e63c9c3d788a517321ebc5cf853303ea0b8c22989d7156e00e41ab40f38d5a3bac5cb8e0f0f56385c34680bd08f21e547128e2d173215ac63e8d1500160ef43dd87df0f3a1d8407943179a6e1a3470780bd0f5611e40058b971c2e1e541de87bb00de2e7c5cc81f5172208441a382310a6613d479385411f6e3d9c7f78e251c5a15ac3568b9d1dd6161c1718ed7180e393c63e8edf1de6026c79e879f115e1d841e488230d020eb429c86751fce1f6c7e08a471e8a3cc418b87771b82050450642319a6e1a3470780bd0f5611e40058b971c2e1e541de87bb1c4a38b40378b9f173215ac10886ad173a3bac7e685870462347c2ab86a9137a3fbc7b38dc11dae323c7278c7d062e1f7c3aa879f1f6e1d843dc8681072214e433a8fe7196a0f2479e88ae86c31e24282423184222e441a38230862f383c69b87ab1c2e38947168b97173215ac63e8dd315ba0d82118c21117220b8c7b3823100de2e7c3c98e4f1f9a2e742c382110d5a3cf47938b971c1e34dc3d58e170d1a02f423c87951c4a38b45cc856b18fa262c457800b077a1eec2a0879d07920ecc3dc8adb141e33940378eeb17223b5c76f8ef31f6e32d47f38a191fc63f4c7e08a471e8a3cc43bb8753125d08c656d8211173a283c672887504622aec6118427062d08c65c8821105c62e7456d892700de2e7c1188f2719be0be468d42319ba634dc6e08add172e2e7456d892700de084470787ab1c2e1a3405e84790f2a3bac76b8c8f141e33947b38fef00160ef43dd86ad0a82393c118431793f211bc5c2893e85c7190c43a8adb062e0b8a118ce0f1c2e38947168b97173215ac7758c7d06c21aec798879f0f7900a66a68647005103ce70787ab1c2e38947168b97173215ac63e868d017a11e4430898b15aa3b5c4938f671fde3bac6e98587137a2e546e08add06c203cc11883c91159026e7758861191e262c6748c7d01362832171c5c3034a27e4237862b081e1462051c5f901450a8e5d882928463383c5cb8f311e8a291c2898f511ea60ed43e189b90ded03ce7078b97115e1d947a88f53076a3d144dc866701e63cc20b0c2e31e6103ce1b782e280df2e44037826504222e74079813509d103ce5ce821116c21362037cb910ac22e440378ad510ea190c18b887517f901be5cb8b9916c22b545c88211173a2c4c50b86b302c22e745c8821116c2285c3598b1317322b545cb88790f3607dc3d987b1105611242e5806f092a2acc55a8ab901e6116c60388bf126e04d424184e90b822ed461586070d221c9419240f396c2285c56a87b30f62172c5598ab9156a11241088b13172208c449b82a30786120c3c980f284632d842c4821082c32ff40fb87b30f62112425985cb172a08c422d8c07126e04d427482e10b8205845da8c2b09aa1824342836b0d222512118cbfd0f662d8450b87b108922b542e58ab3142e2c4c5b08ad5126e0d1c1e189d50b121e4c51a82308f3708445ce8b6109b11c9615f88908967285c2e5845595762efa151cb37118a2394510891d0f4d08465c887251e5234dc3468e0f017a) (ReplayFast.packedGroup 6 0x1c040b98533180e016c156862102820cec688899881332e645cb81f51ece00245d987ad023a3f34351859a80ab34dc3468e0f017a2e5c329800b06da2e640048297051e0a645cd86ad03ea3c9c5ce8a0f1dd62b344628c8f00aa07fc6748f010042006c2c9840b0c42026463f85710f1209ac53f88f102ce2ffc55740559a6e1a3470780bd172e194c005836d1732002414b828f053207d47b38f2711b61c2402a85b50042006c2c98f3d14823f3408e40559e4e34dc3468e0f017a2e5c32982970e12002c1b6828f191e2e6c46d81711ece2e742c38c991e7a0f2402a41ff97363cf43568b99172e3c9c2b58e251c1e17845cb8f6700122e7469b812b0c6237046df8b9903fe14cc15546319f9a04722f0c88d1c9e31f2014cf6707920ecc01442979c9e2182136c4b91dae09b47278d1f1e4e34dc3468e0f017a2e5c329800b06da2e642b58e251722191c6a682dd111a33741478b9b0d5a17843848a031ece2e7450785870a5a37041dc8caf0ea232641e483b306b2291c79e8f4484db3c9c5cd86ad1a6e1a3470780bd172e194c005836d173215ac7128b910c8e353416e888d19ba0a3c79e813904da3d9c5ce85870c6227e45668b910c862e7470783b90b86133c43a87531b82186c57f818d052e23dc38a89af026606d2318c6930e1222bc72783c9195e1d4402a45e19c1e34dc5c886471a9a0b744468b970ad6393c63e40559e8a0ecc02a426d9e4e2e6c3568f3d0bc22d4c4fc88c5159a19e45c88643173a283c2e18d1b099e21d40948775122e186c2e5871512261dcc597826d186d178669b868d1c1e02f45cb865300160db45cc856b1c4a2e443238d4d05ba223466e828f02723d9c5ce8a0f0b0e14b46e083b90d261c2445783c907660d645238f450ea2393c65744b997362e7459a87b30f622d8442144a1973a2cd43d987b116c2210a1e0cf67191e33a445783c9076617841acc3c10d020e447db86dc80132e740048b9f141e2d844da8b37076a1e7a004c00916ca1aa45ce400997322e5c0fa8009159e01bc5ce8a0f17220dcc1ac8b611a3e0c7c318867309ea12e4250435980120f9c03782eb172e2e640fa8b9d141e1dc45158b95093a32ec3c88aa505160d6225ccb4313f61b0c43a821103750d6631884b880132e740048589173500265ce8009172a01bc5cd8acf172216ac55d884f1776109c0c68907170a1e7a02aca4700530f0434083ad0a721cac7db89aa80132e740048b650d51002600480291a3e2e44171806f17362e7450789b5159e2e44321887515fe23dc3a98c49135d00265ce80291a3e01bc0048b90805301bc1758f6717361ab45cc8b9703ea3c9c2b58d370d1a383c05e86531c4a1eac4468cdd00160ef476b828f0d5e2e742c38fb700522e6c5ce8a0f16c22cd44da87b10f66172a014ce4f18fa19c430386df0ec23cf408e88af1f9a0f244118681075a14e439589ab148e3d142da83b1195e00a420482ad0dce3f345678b910c8621d402a875313f2300c3198c49106e2e9443b8b5306b2220a3d6c013018a2b02326c103020e2b3446285cb149917ce5c8864d159e21d42de8a150be504767db8a0302391e165678b91141e1e123d3c9f909dd1e862798b948f3f11bc2e5478599ca1b0c2f946ed9dd61bb476b88da8eef28d4536411d8ec2047217ec91d05f91dc65678a0f0fa91afe46a84c30ee21d8479487b90d5a1dda108c6bf04211d461d889668dbb26ac3a841718d5a1b7208ec8af07921e0208dc11d023605c231fc9e5175d0586775816082e3172c0b843198c7e309418c4781973a3edc2c387808c532b3c2e181350c511d9e56a8c4886b31e141ac475f991e236c46a84c30ebe1d8479487b90d5a1d9a3afc5b50e2213943af479d972a2aec394477191aa16d438884e50ee1169e7b38b7f0b4d1e6e5cb81f5106e2294145879119762a923cac59306ba33223c1c0b105211ca65ca88a10e520a4a332cfe30cc91c4679e87108a472d9408843f196ae148a11dc12f026208ec06983f107bd1d7e3b0875e8f031ee446b475f8f721d7a3b8c76107921dc23bbc8af0d020f243aa83908ee332d441185470e5629223b3c8af0ebf1a041e483ad0eab32d43a8c72b0a7109c61388b9e883f003420f46659fd219922a3cfe70a8d1cae7f38a508e4b3f043e446819fde1a02261c4c30ee11c463af87708a8315043b846f789861e72376c75f0f391b7e261879e8dbb1d7c3cf428985121d9a368c2891e651aee145883487770fbc1dd457396ae15ca1dac3b5173d1aae1de87ba8d1f218418987ba8ce71024522406780ce2e5a330ca0519bd18e641087488c1715645c8855706ad16ce2d085b31335034e0698b9a8a47148c13f435791be238c1ab45af926e285c5898b6115cd10ce4cf89e913c21b721c9c5bb122d0ab649982ac855712bc5d982ab0cb2217a156c3930866325a004ca1717362c4c49b880f001204d431c890711ee23a455c8ab509d22f2c5998b2d10d2120c51889e1055a16bc57286610ce60daa0f5cde51bce07ac305424f84a2093a342c8750c862e7c50b88df00121aac2e189f911c623a455a86b509d21cac28146758b962efa318c643172118ae5cf894f143a150a306c8f90ba62812303ced70e110a5e09a829685bb0b743d545fb83ba0a422fcc5fb173d17be3888b410b8329f45668a0f1225))) (q (q (ReplayFast.packedGroup 6 0x1ffc66a843310d628c4375852e81b327e45c88643173a2d0406c83890e1608642df8807045a148447e89ae82cf2e6c222844d08e600245cd8793173a28445cb851706e60f9c17a885d073a29fc5ca81dd092a2ecc058806708960a440b38b9888e711345ce8a11166e2e4448e8909130d11362268b9b088a0dcc1f3800905ea2e443c984231732148c5ca8bb3089511365ce8b9b088a2e44226887109b111365cd8b9706e62e6427c8b43173a283c5c8891d159a250c4c3444b972a2e5c5cd851700ce002424a81dd16ca17a42ee8782884700243c98b970a2e0dcc5ce850b08460e745ca444580122e44061864f0669108e00485d312bd106e62d87891811102e0048557086e10e40b243b9881200242ab885917661eb42e44357996a0d5a1d8c0091722190c3c98a45075b27ec10843ab972221d4239417782ee31e21d2ccb510460d5a0b2c00905da335c0b28c8700610e465c8864313b10db61b988c886af151c4688356829f16dc0a7886c86770ba47128ed70cda1a3c19d43618a8e0d5e3328356854736fc6e98add1a7231242d5875305450cee09c888d0ec2016c3dc88af0d020f243aa833a86af14e419dc3ad1a3e0e4218ecb4311b1097e2ab825e81e72b3c14f80f312c10b8e2db8aff10da1b4c3f342b199a601041e742ad92920ab20dfc1bf09a50ab64a9889c855721d442842978c2a183c25e428995b6283c270426d88461b3a134c77d0edd094e793870911b63c9c5cd88af0eca263c2c2424993ea346211bcacf0631082e3568c9883ff03b43ff878908d907b61d285c8806700cc1c5419b9dd63454376409997222b3404c409b8b9602e204cc0b90f82172a043ca97199d016e430805a807f2e5401f81ed035501a63ff872e80b7262c134809a80ab2e4455d8809063900260048055173a283c5b288c08013015417c809900122e743058069173a283c5cb805b03fe002420d819a80d3021c5cb8b9d00aa0be4175806f159a016c5cd80691a3e00245078aaf15762e544628b410d4628143d689fb02a619dc3ff83aa83ff015417c8b611051016e004805505d62e742f782f9172227e4500861f1682092402d41d3959a242c557408780122e74507819a80cf2e5c04380670a9e1d1202acb91001201543278b9d141e074a0b5cb1b0561015602a816b173e07fc66f8d1f00122e741ab8b9080d32e4400480d9173a04d403441ff973600246824069959a2d045078ab1155223a42e580690ae505ae0048561172101a638b848480b7190c495405597221344004400b959e3052004c00916ca2e74507882e8013002c5cf8b9d0cb20022005cb9d00122aec02a8a0f0016156402d8cdf05f22b34557405b973a2e645cb81f500aa002c2ac805b141e0dcc27c8acd17222d0c3e58943123a261a02dcb61001700245ce8a0f0a5900260048b9717322e540058b9f16c2016c5d980550ba60a641f38b9d141e2b342c48b37076a026417c88e911c6172c3ec84e9054a28bc24e8503084a09f40588a330a9e0aec42e860503fe01a410587e302d6111422687f083ff2e5c5cc859302e612ac14882530896059a04ccb9f16c220a2005c009172a016c5d9805517322e5c2b58d370d1a383c05e86531c4a3704095888d19ba002c1de8ed7051e3d9c5ce858703ea145c1b983ed0956393c63e809916c2347c18f867309f218347e68f3d1dd614ac2988fb702b608dc3af4099972e002402a8b9500b607fc79e8b990ba62ecc28b884b1f9a3b5c2b58d370d1a383c05e86531c4a3704095888d19ba393c63e867103ea12ac14c800b077a0a3c7b38b9d141e161c56688c5013231fc7db86bf11b63bac33982ac83ff11945ce8a0f01a902665cc81f50555016e02d8b9f16c22e443428b9c80b7383c7128d371b8204ac4468b97173215ac1dc86931dae1a3405e865319ba0264794870900160ef41478f6700aa016c5b08d1f063e3f3479e85411c9e32bc3a884e507920ecc3c0405b97322e5c0fa8b9500aa145c2558e0f1c4a34dc6e0812b111a15ac1dc86931dae1a3405e865319ba026479487090ce22e44321800b077a0a3c1f38f67173a283c2c38acd00b62e443218b9d141e035202dc679118a27e47278caf07621d4438884e507920ecc1ac85131456170c359887500b62ae45d189ad06ee1e24775879b0a0902665ce8589172e2e645c8864300aa2e741b981ff16c2347c18f84f91686170c04c41ff97322e5c0fa8b9500aa145c2558ed71722190c1f38b9d141e1ab433c84a11e7a393c0ff82eb159a23144fc8a2b0b8621d455c8ba3135a1e6c1b041ff9c4a383c6e083b9172e2e642b58caf1a6e1a3405e86530256223466e86930ce22e44321800b077a0a3c7b38b9d0b0e3bac37688db051222bc1e483b306b2291c7a286d100b60dda04cc8750f09016e4fc8f011346267463f88f50d7101565cd8055068e2e4202acb9d1736162425c826d00aa347c5ce8a0f0a5a2e5415640559dae09b425c8b9b00aa016c5668b97173215ac7128b9d141e383c69b8e4f18fa22340958dc1028218d447b81fe80b72e5c25c826d1dae015479e84091a6e1a3470780bd0ca6002c1b68297051e2e6c3568f671e4e2e743848acd118a02645ca818d120e016c7e6811c855b0b8c5c842ab8ae2059c53f878883ff2e4419c8753135d016e20482eb1732002414c8b9703ea) (ReplayFast.packedGroup 6 0x41328b4e816700245c8803300aa15845cc8023172e0bd4157842d08ca2d844b580970c022e6c49b8b9d17622cdc50780b3068e2e42059c0b317b20b44069870f0b8102ce5c88b9d17622e6c037800905ea17cc43a86f5047604f44538293152e0832052cb91172a15e202ac03316c211940118b9d00122e442578b950b020262019c009004610b402a8b9b014a0e041be837f018a01bc31c8b9b172a2e745c885ab0065029602a8b9b00120bd4011842d172e0b64299845908c611845cc886f014a12bc022806f113217140598347172102ce063840917b2335c0598348818f2e642688b90814b2e5c004842d05b214cc5ce8a0f014a2e52062c381001210b45ce8b91095e2e542d5803281670c3c17f40a5973a2e6460f8c01172204d42e583f105c22c2a02ac009004610b417a8b9706e61f2c02a82d903f62e5422c84610fe223ca02acb91109e0024011842d172e11143e587af03ee20345cc4033918a2e7468289f917321dfc3db8720804700240198023072202943c98b9d00aa2e445cd8b6100de16ac059800104ca2d3a059c009172e0594022871b16f50296011805508ca2e442d980a31736008c02a8465172200cc2d98b9d001216ac24a800314222b3c1188b6112d62cdc03782f507ce1e44552828b13ba0dac3d984e911ca178c461877707a1028e5b08b9d147e2d3a011cb9d00aa28440198acf04622e445b0896b166e1b0c4ea806f00120bd43a580a5092a028c1d88b9b126e2c4c21385ff11221c8c15f88a700462d3c2f9840b17b2321c24540a3972e0fb40048495054e2b3c5b0846505ea028c1d5896f07ce0dcc2e98a250ca21e4414080c705221724592839f091e1ba415d819d02ae0db2052cb91172a15e2051cb9b12662e444ed8b9d025e04c40694055973a283c019806f172e2e7405280b3018a16ec0908b91023e01545cd843315b6231400480a3019e0a9402281350dce1c6c1708a6f0eda2eb40bb40a3806601bc5cb8b9d08ce2e6405280b3018a04845c8811f00aa2e6c2198adb118a002417a8643026a0d1c373826508162f6416c82d116861e2418d8bad014609fa062c05517362e5c5ce8467173207d400482f51722283c1a389d50816109c062838106fa0dfc0678227008a008c38d82bf067a224430089a6818b01545cd8b91068e102c5ce8a0f13aa2e5c2338b9903ea10240048495118a0bd43218bd907aa0b6467582d1018e03145a18b51128a1d2c18d871b1272103c22d80450b960afc34485a306620c92067c009190e338a059c06f00aa2e6c5ce8b910722190c4fc87530b8621d426787ff1746186c50786e713aa18a43cf80cf198e058202acb97173a119c5cc81f500121d0402a843708720db41c840a580662e742338b9915b623140378b91172a16ac02a8b9b014a283c1a386e713aa2aec37580b307021d4c2138b97173a119c5cc81f515b601bc076874b135e2cbc47f88fb0c6e13cc2ef862c816710245c8884f00120bd45ce8b970c862f641ea82d1018e03142f585c90f120b62052cb91109e2b6c0378b9d0c8627e43a988b508de312426789af02fe23dc09e850e80ab2e5c5ce8467173207d400484451a1a1d040598a27086e10e43a5836d07560ec2019c009173a2e5c0b380d900662cdc508805517662b3419f83c313e21c6c53e8045087605f427e85af014905f65ce8b13126e2cdc00482f51722216425f834717961e4c5ec826505a2034a02acb9d0066119402a8b94814b13b40f6403380662d045ce88c5059d00ce06c8b9903c200cc5cb80091766233c10c403382ce2e7409a8b91172a213c55d80a5173a078406c8b9908462e545c88a0f159a2aec0be88c506fe0df41c0803304410866341843a814b16a4052889a80672e6414c8b9703ea2e740048b9104321ffc14980330f122ec421c82c283c32e647db80d908463c9c7278d370d1a383c05e8b970ca621842b58e25173a283c0b386ad1f9a002417a85870db22e441a38f6717b20b4479e822d07723bac35581390ec21ee41418b9903c10a0e6e0812b111a31f44c588af079232d41b088d1148e3d144ea8221125e16d476b88da845b2e640048b95000e0782110cb910ea508665cb8b9903ea2e743ff829315be106a0f0cb91173a2aec375884f159a2314507864313f219e41108bfb0bd61c843c482c482c32e745c889af128a0a4c31b89250dfd03660b380d9126e2e745898b37141e2e44462813510ba100c5e582650ffd03665ce8e4f1a6e1a3470780bd1722191c6a682dd08f2218418981670d5a3f342c38b9701b20d1c5cc8e251ece15ac4468c7d0e4e0864793822d1316280c0b08b9102ce2e7455d86eb0672213c11681a5026a2b344fc8679141e190c0a08427170a09fc0e28a7b14ee29e42f58cd513c20a0a0b0cb951b82078464a836f02c2082c1e483b30b4e1ee41b08fcd1f6e23445238f3d1e8908b60b382191e4e34dc3468e0f017a393c5c886471a9a0b74189847910c22e5c06c8b990ad638944468c7d0e4e0d1c7b386ad1f9a00245ce8587000e2e546e081e11f6e262c50187610f7208b47078b971c9e036469b8b91192a0dbc5cc856b0c8e353416e8e25111a31f476b8750845b082c1e48cb506c223445238f3d1e8908665cb80d9173207d456688c50cf22e745078b9106e613e468687a30f122474484861514f2)) (q (ReplayFast.packedGroup 6 0x28421b86b5171620844268cf8811f023c07840c5811a02ec5cb828701120fac09285d319a6010415d8a5b010a2084158409d813a2e7c4a48b370f2d02765b280e71682039c04e865b17a21e944378837190e06240468b97050e155c17a810f01ce027400c865b17a207dc437883701d2321c5f68189031602345cb82870aae0bd405d80c50242023405d8b970aae0bd400a839700f603fa090c5c90c761d045cd83e5126604844d28127084e0fbc020825f064623bc49e8b731111043e087819f13e616f44a3854d02b20e6c00082a9044a208442689d3072e01ec3e889710eb5049e437870d042615dc10782090ede2a3c37140ff81760fbc317878c81d32e74073886f011a2e5c5b187a91676306c599887311721f3432e87d7161a25cc0a4409d973a039c0468b97050e0edc05d80e907de01044778127011a2e5c14380bb07de0104477849510de155c17a83730112126434c89690c320494078835b08ce03fc07c809d079e10b4088839705961052093cb9b011a0fbc4378b9716ca06dc09a83470f9a065c2fb83f100a903a61db80e901ce2e5c2ab81f708ce0e643e58b9b085a023405d8b97092a0fbc02080e30226049c1a389b682a7024402240e981ce2e745cb808d12921ea45b1886f07de010450b8ae712e6124441940e781d221d432d8b97173207d40738b43050a155c0a9808d05ea27cc43a865b01d21ac42e28111172e2e640fa80e716860a141b9843b1736204c2a28acf173a25ec5078ce482a7054c513842d173a34342a28b9b13aa25ea0a9c73d12d904460c580c112c103a64ba80e705ea02345cc8b97060a344c05d81f5050e155c24a83ef00820344074832311de055c1fb40e9972e2d0c2ab8c87166e0b62073c0e7129a1e5a073c08d172e2e640fa855701ce03145cc40e78cb621d44f989550d6e17f407389f3129226444b688c309d1039e227803b173624cc4cb84a503720a4c3878b9d0ffe295a01dcb9703ea0a1c2ab83eb0e82145c01d80a10b910316046806712661e5a033c0bb172e0a1c5cd806707d6171a03ec493094501de07886c701cd01a606080c480cf2e6c1f5849e8077030401a82870112286c40a401996ca01a400c8b99011a2e5c14380e9129a24cc4e58b9b01120fac01d8069173e2e5c07489331736145c04683eb129a00645cc8287030e02ec473807705ea12540208067022220e201dc92116aa19f401d8815011a01f40fb869480fb2e7c5cb8b9b0a2e02242ab82871716027c05f807c81d300645cc82d480ef2e5c1438187147a12541f7804116ea03a43f18ca1052101a600c8b990f522cec03482cd13e621c40df4069892a0bd404683ef00820c8c51e801917321ea45b18b97050e061c05d88ef0fc600740d9815f014a193c2be401980322e5c0fa8b9f0eb1007e3fb8b63049a2d3a00ccb9d11ca2d9400c808d16e200765cb8287030e00740af8ac2803b2e5c51e85fa803327bc0468b97050e006400e801f054e26cc0278b9d0c02231403b83e5159a23940a98068824301042b140778c0212dc046870306022e5c14381871366056c03b849516ca02c42ab874680ef02fc03b8375087616245cd40b183c62e7a050cb9f172e01ec1bf80bf072e08d412182ee811b2e7417a820d173e284459b858904e62d8c4ef812117360f9c0468949049a32cc274875d091e0d4c570408d973a08345cf8a11166e25242a186010b122e6c13981f70b4a2e642558b630242277c5c8864f011a061c24a82f5049a32cc27483dd0eba02845ce820d0b122e6c1f3849505ea2e7c4a48273049a13a43ae83210072284459b8b630242277c65988c513de16945cc8b9707fa2b3440982fc81432e445cd83e7064232ac1868b9701620a4405082a904b508362ab8022811b01bc17a8b9d041a347c2ab83d3077e0f1c5cf858904e62d1c23e8b9b03ee023430084ab144a0a2c4c6420d973a083403782f5173a008c5cf858916c61d644a48b9b011a0f9c30084ab144a0a2c4c6420d9732008c2d240c79576031a015c02b005e03c2103cb9b06f2060a06ecb9b0a3a08d406e83a6840702bc1aa41fd961e2e7a0f6c3ef04fa281401b80ac83c7252404641bf9732252430f81be81b7036c13f41e195b6170c43a895d0359009e1d3802716ce28ea0d5c2f905d6248a0cec3811266223a070cc1701c210f420984190881063e103820d153215fc10181e30dc505f65ce8abb04ed05de5ce87ff172e09dc10f862282cf188430f8b990a66092a0b2c8750c862bfa087c66f0cfa149c3228cc481fb1ffc45082930e1e1c7a031c3ef006e0ffc07e810f05ce018c1ec41619342109c4be897f0ff60e4a09fc11f06c904f65cf874d011904865cf89570f661b92076cb95092a1e1a06ccb3b0e2607f407a827881a714ec21240cf851612ea063cb97172a0a1c24e86270e7d0316184818f009102ce095888d1c1d02963f38a5f0dad00ee01d813e81472e5424a8041034d02664f68267025101565ca8287008212543c3809d04da06aa019cb9b07d60d52011cb9d0012008c019805506e60df41bf8b9b166a1ec43d980a300662e7402a837317362cd43d88b610046002425780991729028e0378639172a2b3c04d8b9c80ab00cc5b084650012008c5ce8b9717220154037856117320abc5cd80a5102602cc1c880c5172216cc05140c582ca) (ReplayFast.packedGroup 6 0xfac1b983a70cfe02bc15f88c503ea00d45ca867b0d4a03a437786bb00ca0d7c2f24027813e009a074cb970b1a027a073cb9703ea0d441a5804e803b00745ca40d186fe07ca05cca2116c229c2037c7a910de20ca01fc533085a155c06880b900de00fc5ca40d197362c945cb403f807e2e74256842d060208342ab8b3708ca24dc567887510b22f1c06288f3029e00046068435035e0c0c50a863e80df24dc01f8b9d1576001c43a806f01a22cdc4d288d3121a159a037ca1f00de28745e640d1973a2c4c02c89590d8902e65cb86e11736007c5ce4087966e2b64259403f807e2e5a037caf915fa1a5a01fc0b900de00fc05d85c310ea030c3708b9b13f20fd45ce85ad0d6a285c56a808704ae25e201fc1f501a202e403785570b860bd41f783d709ce00fc05c86e1173627e443a89370ece22cc46e403f972a28f424a8c8715aa31dc01f808e81b32f3460e827e81a300d45ca8a5b173901d603d85cf0f8e01d205cc0d1095e2e545ce8ad5017103465cb86e117362d8447488e3169e2e72062c20d001a004c05f842e81670114584871b04d102c660689ea81432e7c5cd82550e8102765ce8035073a2e5204bcdbf016634e42d587288127283c13b408d89d22e7a01dc9d1007600d45ca89cf15aa28e45ce403b8cba197c2fb8b9c806b01ac5ce8273006a02341f784f1147a01ac01d8b9f16c62e740c08b9903ee023c30080b0811f11ec5cb408b850e057c325851b17b900d601a88750cb62b540458ad50032170c43a8608811723942e189f512322454115817881031ec434b406b803200d443a865b013a01ac124861b15aa170c4fa88750cb620645c489cd19660734419406b973a0204300808d00d612645cd83e508722e5c0ad818912da07dc143803b013a0bd430f808b011a2e5c040851500d612645cd8045054a02744b6817f0cb600ec17a861f18662e64120823f0a1203ec3e783fa81172e6411c81571816129c4dd408180d610e40468499172e01140ad896d03ee0a1c04e847f1656160c04980810a0a0914194408181162e6c01d82f5011a129c4ad406b813a25b40fb8557003200d443a865b011a01ac05f80c1079a172439e861f0c2a30cc5cc8081006a02744b6808d00d602fc06083cd0c3e2e6430a817f0032155c2e4873d03ee2e5c43a865b0076145c5cd808f011a2e5c04e896d00d62f54426861f173200040fb862109be13a42de8a3d09e2164c567824e811f243c567814f03261c3c50a8d0881032e2c04b8afd191a2b3c0dd406b92da07dc01a809d0c3e2e64619808d172e0a1c2ab88750cb600ec17a8cd3147a12541f7804101c60b8c15f84f106462a941a6834f1736013c30085110ac6023c21382a9052204ec09b86b51752171420381110a51013e5cb8593050e0664027406799a628f424a804105762c1c2f6827d005e056c6534035813a188417a808d0176019c5cf8557172e0a1c01a806705ea028430080d1018a03640468b9f172e0a1c5cc81f50102023405d8961060a171403540818876233c2e88504806b2e6c1f5837312d2145c0448081006a09545c54035831600d434f896081b3019c5cf80c5013a30d430b801910de02345cb837d173a028430082f50e3203642e2889881b3044421d88cf0e8a0114567850508c6283c24040c581a22e74050808d00ce2e7c5cb8557017600ec04e862105ea00641cb80c5144e10b421b84390b92110c4b085c515b6039c56d85c516422e7c1628b4319ca27bc4428457118a179448b892d01b22452073cd01173103662418160818b02340338b9f172e027431080bb072e2e7405086010aae33ac28584470c7603140338b9f011a2e5c0fc80d101760bd40008745088625842e28ad5098103165cc886f01b22e64437871501ce2e64437869d0e9e0464083838501422e745908b1b011a02ec32780c481cf2d9441940d995da2d9441940d181422e745908b1b011a18040338b9f172e155c05d809d0c42062c6438397104217245c5800116ca142c223863b173221bc5e88a8716660e1432e8aed0e2a1d3c34e80c58bee08745cb88b107e21bcc24d88650542205c102814881432e745b2808d07ca019c5cf8b97050e155c05d803b013a0bd451e849507de0104477808f0646105405080d1011a00ec0338b9f172e0284143804101760fbc477809d018a239406c40d181ce0c1412f80d1190e054a073cb97050e036423389bf173226ec0fa85d881b327bc54f81491302068c4bf84d6818b155c12f8c870e91028602083ef138226ec248408f811a334c020808f0fcd019e033801f1739019e5b1808d017602745cd83eb01420dcc5cb803300ce0a1c0448517057e2e6409283a70f52187454380af018a1f5c5ce40c597321ea45b18a8710de2e5c35280d911961322050cb9b007602740508b9d17320312050cb630f522cec14d861d150e0c4201dc949014207dc5cf8557172e00ec4998b9b0f960f6a01dc94d011a00ec5cc893300cd0286046803b12922e7c4a6893300ce2e644378872807700ec4e489cb0d2d00ee43a89cb1386253417a808d03ee252405082a50f4a2e6401d8933173502864a3808d013a06444a48b9703ee21d44e489c71396270c4a68117053e16f41c788370d6a010c33e80a1173e155c1f585170fd62e2a050c933173500ee5cb8287173e155c28b87410076)))) (q (q (q (ReplayFast.packedGroup 6 0x1a845cf41a993e22e7a0d1c01f103d067e32a8b9e833714945cf4199849a2e7a0cbc64b173d064637a8b9e830310745cf417f8fba2e7a0b0c01f09e9056600f87ca82af0f0c5cf4153984e2e7a09dc01f0e8104de00f8c828257007c2854127803e2e2a08cc01f1631042e4f38b9e81f7007c27c40f3803e0b62071c01f0a09037e00f8506819b15e45cf40b389962e7a058c4d5173d025e4a78b9e812311a45cf407994522e7a034cc69173d018e3d98b9e80bf28445cf405d942e2e7a02acb11173d014e00f83a0809f1ec45cf4047803e113a01fc06317322e7c2ab8047006a031451e89f9118a014c01f805500ba10dc2e483bb00d2138c027405d973e011c0318b990aae27e44628053007e015417a8b9d141e12541f78041064628f401a8b9701c61d0421887fd173612d43ca805d06fa10ec42687ef00d2332c0e481cf009e13741c1405d97322e7c28080cd04d60a5406f40558872011201fc49507de0bd402083230aae00d40628b97050e28f46698adb0b86245c0d48603154a01742e4803f00a9017600880c105f60b0402e805f058d015643a855705ea10fc06184ee80a723142ab89f9173212541f782f500820c8c66982bf006a03145cb8287147a038c05d879310060f644778b9b0702321c2068055159a1e545ce856d028201e42ab803510060df4062804100a60e2c2e4804480f330c42138b8d08d614d43108611156e094404880f3016601e2031cb9f0aae011c01a80c5172e2e7c2ab8d0505aa2e6c1c08741001e1722023cb95008e0e745ce4047826e2e6409d86ad1dae03245cf8e4f172e383c6df82df017a194c43087bb1c4a155c4fc8f3d05ea0fbc7b380c502320e041be83731e4e04e404b842d0872233c2758475090e2e740a9884d03da0ffc023806307b2042c2ca4097973a04dc5cc8b9f0aae2e5c2188f3d02761ab476b80c91c9e383c6df82df017a194c43087bb02320dcc793813907023d9c5668eeb191e15ac7128b9505ea2aec507858701f614cc3db8fb7028201643b08097118a27e43bf4097925e1c8415c8ce9012e22bc63e83c911b6208c2da80e913560d8439283c50f860ddc1b782a302e6049c44b80b105ea02ec02b829d0bcd02c66a686cd01620e5207dc5871e7a04dc5cc813b0d5a3b5c0648b9f1c9e2e5c7078dbf05be02f432988610f7604641b98f2702720e042ab80c51ece23147758c8f1c4a27e417a83ef1f9a054c05d83d91f6e1d843dc877f172a05047e68587141e2aec5cf83731e4e0df456688c50d5a15ac79e8dbf05be393c4978ce9115e0f2407d88db18fa223409586db11c234e414c8801109e043407a889b03fd054e7e68587172a2314356856b1e7a36fc7758d4d0efe0ad44468c7d00b6236c45783c907661ee407dcfb702820d5c49780fa82332e7c2ab80c51ece231409b8b9902761ab476b80c91c9e2e5c7078dbf05be02f432988610f7615ac71289f91e7a2e5477582f507de113c40183d7173a3edc0a08fcd1a9a03042c382b50b9222343a0811918fa3c9c4d188db0336094c2da8761079203a41d2413b972a2e5c5cf855717362e743a08373086e10e41ce83ba826f2e545cb8b9f0aae0bd46828b9b173a1d041b9839d086e10e43344127885a155c644891a82430b7c05e865305a904661d085010c022d0c39086151791044e63f80fb8b6a03a206ecb61197a21d406e8c030e6e202206ecacf16c221d44d885490aca1c54399857e814f2d843cf88e30f661522041c5891739007e5cb801f16c2029c57e87b10f66172c40740618106018407840b18b5634e203cc3ef087610fc1788a0500f220ea053c11301f6007c00483ef16c22e7450b80a70c022c4c4b98b9b01620dcc32c8b9500820fb423f884d0b1e1acc56a85610ade2a0c3748b99046a154c1ae40a796c22e7454287bf003e002449b8b9b011203ec1c083ef0a2e0e9c0898af315f600cc08c8b95008202c424c884d01e201b406b82bd07ae13dc11980dd071a027c0538ac9093a2a2a08ccb9d003e1962089c01f0012044c00f86591739044e5ca8287172d043e4c4827c81ff18544d2899481f72e7400f8b5f0d5103a679e86ad0aa102de05b86488173080c1d3401f803e2e72037c1df179901962378b990aba108200fc0651736155c037801f00de08340328b9b06e6155c401401f803e030c19a401f803e22045cc406f803e2e645b1803b00dd019650b801f17321ea45898b3b16c2222a00fc01f00ca2e545ce8b131576202405c40458d062e5a01fc0450d061c6c319401f803e00fc2ab8b9d00ca03ec589893705ca12fc59b81a5179500fe5ce803f08ca03a200fcb9d007e284400f80ff0e362a2200fc01f06fe30341068b37173a019458989370876110c14f84bf179503fe0228b96803f007c1068557100503ee00f820d086e10e427d880a81d321d456d8a11166e250c3d3406597360dcc106801f007e2e7450884650aae2cdc03289f915b6250c40180af90ea13ba032c20d17360fac1b98557003e003c5cb859f0a2e07d417a80c501c602c4032830b0aaa172413d84b70a1a044c246853680cb2e6c10683eb172e007c2ab80b1018a083425f8557003e0dcc54682a5034a13fa007c00f00220c24334401f92922cdc5cb8b63041a2e745088465003e09345cd83eb011219fc3ae84e9172e08345cd80890a2e) (ReplayFast.packedGroup 6 0xcc00889a906e60fac44e8d33015200943a240b79736027c1b9800907d601dc5ca8abb016e030c05a8c8a816f01dc5ca8abb191621bc5cd809f16ca0dcc00483eb16a62d6c68f8077172a2aec17c8a9b15422f641ef89fb172e00cc0ac8161057e2d0c38c855f027e2edc2638a57162e23ac4c14085813e2d945cd83730012347c061889d172e00cc0fc80a90109027e03b89bd1729022e00483eb06e602d4566818c8023002405d80c1017e2e6c1b98b970a2e022403b8b950116347c04f88e311d22d5c008825501422a343fa80731521027e00480c1013e347c0048a270141027e03b8b9515762b34557408b818614b462780cb0b96051203bcb9b00ee2e7402e808b01860352045cb9d172e163c48f88df11d2238c0c8407780ee00245cd8499172e004428b82870112021404f8d1f00122e6c24c8b970022145c143808907f201045b288cd06e6050c426816102760e9c25480b701e2035c07040859a3e2e5c00481fb16ca2a0203bcb971736145c00482870112021404f8009172e00445cd851701120fe403b80dd082a0dcc05c4085972e15bc2c788b680ef2e740048499172e0a1c04483f900820dcc42686a911be163c03b82f90c8604a44fd87f280d32e5c143808907f2010405d8125010a17542c9815f0116065c11780690849050e5cd80890a2e0dcc1f580b8820304045ce4127942617b208bc0bb07de0a2c42785d70b62173420a410b8bda009a083cb95050e056c5804103973a2d9408182051739040e5ca80350d5104065668b6511ca1ed40b18035172901165d98045087503760208b97050e2e6c008808907f212641b440998e1e29f4507891281232e5c12c870680fb02bc1f9807c80eb155c057841f00e9019603280ae80eb155c05783730a2e003c0934065817e0e5a011c0af013a2e5c2ab82f507de031401183d7018217240508859007e07d46828b98804702bc04e8557018a2e5c1b9822517360b545cc81f5007e001c42c8b950e061722009c29f172e2b6c0058b9b004602bc1b98517173a09540c182d7173201940098499172a01542ab812680cb0dcc057829f0206041c5cb884d04fa01d400a837b1a3e283c22440238206041c0dc80231722195c17a800b17360f9c0668b95092a27e432640558206041c2e5818c80472e5c56d85bf10ea1dac3b4870f022e195c4fc82f500162e6c1f3829f011202c4011855b03ee01545cb80650082125439c851e80cb03745ca405587fa01545cb8b9b011211744fc88c515b6153c15d8601075221245ca8c230e6e1ccc2bd845102150156426827d0bae050c38e4023973a0bd40058b9b0332107c56d829f022e019443a865701620a2c2df876b03361174462805f004602ec181867d00aa2e5c04482f507ce019c593405581ba2e52011c2f5083e0a2c5cb808907ce14f410c85d70ace150c0808067013201540fe87a08017002c56d8103020e231430a89f90f4602443b4802314c2347c2ab844881172e5c044808b173d009e01383a2802f054405740118022005c10341cf8c5a073a0cec19d170107a63a58b9c83b30a5c5cf41c79a1a117200ac013002a0dfc1dd409381262e72040c081173d04fe096813e8357145c0ec40d38a2e034c5cf41a7880a02ba01fc03f015d034606880ae80fb152c03e4033806602ba03cc0790ae9007e0fa801f086105a648f8a2e82972104057c20d001101ae1c082da8047041c08b810308422e645cb81f510ea195c005813115b6008c035803f015e24cc1c340af978e1e9a035cadb0ed2002c08f812f00d627d44518a6112662362035c1170206041c21585cb004616fc43a841715b6195c0058131054e0a7c03580af0046010c1f78b97093a1cec5ca828702b6069c0f486cf05d6346a057c7bf08761a6c62b89fb015d01ae08381030b96322c5ce400b972e2b6c2df81170206041c03581690296172c0058b990cae1da441f81b918ee2984531804303ea228c488880f093a1cec68f8b95050e06ac0ad89b3198106ae1f7829f0f7e10ec66286a68297052c035816915b616fc08b8103020e195c43a8769107e105c5308a5914c606ac24a822b12c906ae17a83ef0b7e27e4353414b80d6117456d8b771732041c0818cb3029605a45cb855703ea00fc43a8769173a241c48188f7145a13bc52c89a112ed05a6004820d08b901ae56d85bf022e040c083865710ea105c3048169010616fc56d88750c1206ac499806b05562e520d5c083041a0fbc0838117020610845cc8b9703ea00fc2ab88c513f2293c5ce85bf15b621d430484170cae0a7c5e380c50f4e053c2e488ab14f6071c4d7893b11ee33ac1c786a70fca08ac62241698012172c21583ef02d20a4c45d89f90356314c353422b8e6a2e52113c6a3172d08961c082da844327ec4e283d8822300d41f782f5001a004408880c1044e0d0c1ec403f803e00fa06ec0dd173d01be0378b9e80cb01945cf40a1803e0282067c0cf173d021e0438b9e83b307645cf421f96762e7a10ec01f067508661568b9e8053007c0144213803e0d62107c01f0781082600f8780823b007c08e40d581aa2e7a102ca5b173d080e27f8b9e83ff2d845cf41f3803e243a0f6c01f1095078e29f8b9e83bf19645cf41cf8b322e7a0e6c58b173d07261e88b9e837f007c17741bb803e0c7a0dcca53173d06de00f88108367)) (q (ReplayFast.packedGroup 6 0x5417c8a05031a2abc5ca815b018d00560018085172e00545ce802f001200ac68f803307de1ab479e8bc71dd63b5c06480bb00422e6414c8e4f1ece145c79381f51c1e0f5c11083d900d6138c26e8045108e15c45ca8dbf18fe0504090879910c2323c674811d1f9a224c520862101f2085410d846b103603ba019c015173a21d4507860100562b3c00181350b8627e40268085172e005400483ef0b8627e422f887500422e640fa8287008201240b9803301821fbc0e88a4102ce086c2b44049810a2e5c00a8b9d005e393c0108e0f1a9a198c05e865310c238945cc856b0daa0ef476b828f13f2170c00181350d5a3cf443a802b16a62d6c7b38a0f0a2e3c9c68f8fcd023a181c0128a23056a23a46e080d900921c544188596809b2e5402c805501b21c542cb81b50c2a20b2019c085172e00bc0158d1f00422e640fa8009044e06dc0a5843e802b00ac68f802117322e5c042800916b62d4c00a8287172a00cc03080c1018601340244061972e00847078009002a0a1c6df82df017a194c7128b990ad61b540428b9d005e393c43083bd0066353415a80250e4e2b3c5ca818d05f20a2c0ea80030056347c3568f3d1ece161c0fa8be91e4e181c09c811d115e3f3401481a301d201ac46289f91dae1dfc49780910c25012643a8b9d1576283c567800300aa04d42e189f90eea071406c403380122e5c00a8287173a0a2c0ea8021173202140158d1f005e000c5678b951576063417c8033084e02ec14c878f13f201ac024403381762e5468f877902ba05342fa8a09044205d4654401580422e640428b9d159e000c00480330282063417c806100d6005414c80bb13f2012421385bb001200845cc8085172e00ac68f8b9d005e0054001813500662b3c02a83ef031a0be405d83d9053207d4096811f000621d40868bbd08da1c54229827e80932e645cb81f508d614d431080e3049601fc0e081cb07fe10ea00ac0490b6e2e74017802b1a3e02140048021173200545cb80330006050403b89f90122022c7e681ed053e21d4030806b025a2ef438a811b01b101265ce802f0056347c042800900422e6400a8b970066000c0a0807713f202440458fcd03da05cc03d806100d62b3c0c682f91576283c0fa8177084e012423581c302cd024643a8acf031a2aec50780031dd6015409a81d311ee03644d78715025a06d2045c0030066050403b892f172e00847078d4d0cc602f43298e25173215ac36a8085005e393c43083bd00c20dcc793802b1a3e1ab479e8f670f3204746748ed7191d01ee4fc803300ee2e5c0108b99010a2e7443a806106fa2b3c0c6802b1a3e2d4c5ad8a0f00120304061884d009a292c15287630d62186c2e5407780c2000c03589a50c2a27e42354061973a00bc00483ef010a2e5c5678033031a0be40108b990056347c5a98b5b141e07d400181a301be1a6c62b83d7168627ec06186c310ea01844d28615032a16b40d0863d0d9609d43b1406196862e7455d80030282283c042802117322e5c0fa8acf00120a4c4508a4b0b6e25543c4862302f221b44bf82d302aa0c54130816a809b07d40f6837f034500ce5cb80211c1e370416f80bd0ca638945cc856b0daa02140178e4f10c201343558eeb001207d45ca801b0056347c00a83ef00823b5c0198fcd023205cc0f6814b030a0bdc5d98961037a074443a81b11482059c10b8568806702140178e4f172e00847078dc105be02f43298861191e00ac68f8009002a2e5400186ad1e7a3d9c7db80330ec208241e488af19d2235479388db0932198403b404d972a00243818003005e00ac68f8009010a2e5c17586ad1e7a00847078dc105be02f43298e25173215ac36a8e4f10c20ef45ca8f671f6e3b5c00a83ef0082039c3578a2d051e07b41938d4d1f9a0ad4012867100661d8410483c9115e33a4793849905762332017cb65005702140108b99172e07d40048b9d141e14643b886b3093a189c5ca83ef064602b41a2828707da01840178021010a2e7428c80031732022c3b88b9500120fbc24e8a0f0d66189c19180ad068a3bac76b8e4f172e383c6e082df017a194c4308c8f1c4a15ac36a86ab057e0a1c063815f01ea01cc7b385871f6e180428b82290de210447938a7d141a33a401580bb1a9a0ad401288db02e216d43b0820b079203a4109402b972e0a1c1f780a5005603c41488123130d00be04780e306c60d9c026802f0a6214ac0488ba880c300245cb8287018e057c0ad83ef0c4e2e640fa80ab109a01ec148808f09b6018203dc009172e0a1c4fe802b00f62f82045cb97010a00845cc8acf00122e74507851905d62ae43da87710c4e01cc24e83ef120e242c5ca809506461dec5e382870e06039c15f843b0c0221d419b86f11296030c4434085973a162400140218006341200dc0210036023a03bcd4d056a0092039cb650d51014e2e18875082d00ce37b84c30d5a23b2012cb991c4a21ea001c003173900460f881268007000c03b81df1729000e03b8b95157600245cd809f07d60dcc00180c3016a322a001cb9700222e6404f8b9b06e6347c03b8b951576002428b8033028607d404581bb01f6014c50782bf01762d0c0558c8b0abe1b0c426887505f201cc0d7802500062072012c293118a264a008c09f16ca2e6c1b980091a3e01dc5ca886f016e07dc042883d172e) (ReplayFast.packedGroup 6 0x14281404b800a0642024c0050301011e002817e808b00140ab403f800a054a01dc00502d100d600282da80670014066402f800a02ca015c005011900a600280b0804b001404b4023800a12c2010c00500c5007e00281fc8033001402f4017800a017200ac005009d00360068008801f00145c8864303fe0014138400d85f20bb468d4005801600140148b9703ea00fa002cb9d002e040400a8b95001e08941b9887517360014097813113f200ba002c017001e0dcc5ca8101002a21d44ac8b9b000a18043904005802e040400a8b95001e08941b9800510ea25640148b9703ea2e6c00c80af128200340c98b430065003e08083010052155c057801f001e107c2e4812b0a2e2e5a00fcb9b0202005400b8b95000a21d44ac855700522e745cb81f5090e2aec5078ceb01e609bc30a89f6802f00142438b97004600040148005190e155c0958601020200541808acf015e05bc43a869b0802101c4fd818b03122fb400c81f500ea01f4143801f17362e741f28c0b07de005c020859d0646030c1e582a903ce053c2138b8d01462aec5c286150041008e2ab8005031202bc0808c87077500665cb8b9d141e00d400c8b43000a00a40fa80230065006600c828b000a01c4057837d190e10ec4268b95109e009401481370452282a00cc101060200a40fa80751736001403880f50aae02bc00c842d008e04dc3db81f306fe0df46438223045203045ca8abb0126226c1a084c50a7a28b42d8866b075900660808015060200a40fa8075173603d42ab80af0032000421b837d19d605bc208802a8033001403880af109a009400c403582020054180802903ea01d45cd800500e203d42ab80af02de00d41f780ae806b0ebc000843719d610440154033890e038a011c00500e202bc1be884d004500960028c87172a08940808301005207d403a8b9b002a155c057853d13f621d41318237005d008e0028c87172a01c421d8101060200a40fa80751736155c0578601044608a402c853d145a282c4fd81650c8608443ce40198aae0404057800500e20eea00ac301000a00a42668b97173607d403a400d82661bf407e4005972e008c0028019001a00545ca40218bfa036a00ac4390aae10dc05780350775003601481f5007e00640108b9b086e10e4513855702fa005400c8a2700422e6c2ab817d000a10e40578437109a0034012860100b20fbc1f0819d13f600ea012c029003210e40578437109a289c0108b9b0aae05f400281f5037e2d0c1f7819d01fe0aaa00ac27d002a188443a8959084e01140624005805207d400c8439015e10dc4268b9d144e00845cd8005044a0dfc46784e3060e008c1f7803f006e012c2c9808f10ea27e41698b9502fa25640178427115622f453d872d06a625941914019803200a45cb81f5007d00660108b9b00322e5c0578acf10ea00944ac8aeb172a0a1c24a8428804b27e45ce8b97015e0124060804d00422e6c05d802903ea283c2ab8025044a24d46758731005500965ce8b97015e0124060804d10ea2b3c01481f500422e6c0128032809b02bc1f783010aae125c55d862709162e540768323006a10ec1964049815e0fbc43a8557159e00a45cb81f5173a00845cd89f9033a00940198abb172a03b401a8111002d00ce5ce8a0f00921cc41f28033172901265ce8a0f031e297465880f5005e27fa012ca0f0c021edc07189d50639006617a8b970aae02bc0038025172a041c42680190e0610fa022c9330a8900a60148b9b17323412002c005173900ee43a802e80670c64017c95908e10016011802f00462b6c46280af13f200a45cd809d000a2f1c0158935147a1dfc0d68b94805f00fc5cb81f703ea2e64437828880572b6c43a846f179a1e9a014c00b00432e5c2ab8373015e0bd40108035172a00a40118adb05ea155c28b83730056119c5ce402b973207d4095803f038e2e7451381a712860782010c79300ea0314007869b03ee07d42e480a113f60082014c5570a2e0dcc15781a3173207dc437802900762d94419402985ea02bc3c98beb01862202012c437096e001c3fe8b9480432e6430f88711a060ccc5a08805118622f41008bcd07d2051a00dc0c30c86052200ac43b00ca09f2005cb9d003621d400a80030b8604d44fc846f0016036200dcb9d002a02140108b99159e000c0048a0f00e60fbc5cb80bb03ea00ac37388c513f2006c3b886c9031a0c5c05a83d900d621d431980530b8604543a183e3039d006e001800907de021476b802b0d5a3cf40648e4f172e008400a8dd31c1e0ba43298861051e2e640fa8bc71dd602ec7b38587172a370414383ed00820b7c477801b1a3e154c28c849d064602b41ae82c90fda2a4c7db8f27004a087409c8fcd041e14cc6038c7e803700241f780bb172e2e54020828711de370416f80030d5a3cf476b8bc71dd6393c6e98e0f05d2194c4308c8f01920a3c5cc81f51ece0f5c02b83d919be01ac2068f270272006c76b80090192393c5cb8e0f05d2194c430828f1e7a000c356813907de02ec5ca8041050e23bc6e082df07da2e640fa8bc71dd63d9c712851109ba3edc0f58a93111a009410e805b11b63f344578c07005d006e00d8ce9115e00a407485b511b60094549877f0ccd00be0898028805702140048bc705f2346a00ac08500422e645678009172e2e74507803301a2))) (q (q (ReplayFast.packedGroup 5 0x30ec004828b172e02244128bcd01a6012407a801e800f02440078009173a2e5c0228039172a001c5cd808907d612dc180808d002e2aec3fc803500a2281c01e835105760c8c025847708ea107c400827d01ea0a940b68055172a079401688530df101560eb8879006619d2025c0090122122420f827a806b00240228039172a001c5ce87f9006a00540108abb002e023433a40358012003c00b808d172e2e6c04483eb009a30ec300828b00221bec01a8074808b00e45ca808d173a005c296403980722e6c0388b9c8073003c00483eb173a2e5c38180390bda0aec0f883fd00ae07dc0468017009900e60078009172e02240848045001600240078091172e0a1c08280eb07d60c0438183f7069a0d3c01c8c0b1752056c1fe8554808b002400780410e062e5c1438045173a0174004804105d61a42022c00b030e0bcc195810703ba0f3c1fe810e807300240ed800e806700841974023812200240078b9701120c041f58c9f08ee0acc1b8837501760234019809100120acc01a837106ea02340fb8021002a172c011800d172900ce43a8c3b0b72021c3c8868b022e1c12011c0090046110a018c0151665008e03f8008803f2f6c007c08d173a2e6403e802300e60094438806f1065003600b8454801321d45c88643000a2e7456d8099001201542f886bd0c360064462805b001a00145ce8adb01322e4400480550be21d4c00c81e9008a231453485c3010a21d432185a1002600a43ab8bad1252176a006c02f04fe01842b640099722007c13288751722190c00f86c10d7a186c1c88b97001e2e640198b950012204c56d85c313f223140418b9b001a00c41c88adb01062e6c5cb8009126205ec3488039009603dc13f4031922e00c45c8864300c60202018c27f0096062c018404b8002174c13e401f918a2b6c5c8804b003e00145ce8adb01322e443a98293001200cc5ca8643118a00643ff8a750e2a170c0418b9b001a0d4c47b823d0d222ed402c8064803f00145ce8adb01322e443a98293001221d432188c5003200a442a88450b8627e40428d1b122e18dc492823d1756007c54b8cb08097324447188e900950016002845c812300140814083800a020a047c005014e2e7a034c00500d101be002806e811b001448f408b800a1902040c0050101021e00280ce810b0014043407f800a04f203ec005043d01ee00281d880f3001404d8b9e80ef00143154075800a17e2039c005056d01c6002858880d700141da4065800a080a031c00503fd0186002885a80bf00140f1405d800a077a02dc0050399016600281c880af00140d94055800a06a2029c005033d013e0028078809b) (ReplayFast.packedGroup 3 0x3401b810a80172e541438b9d003a010412e80f1001601b4032802b007606ac1d34013800a01aa006cb9700122e6c04481ee800321d40468b97001e002444f8021002a004c426800101822e6c00180bf060e030c014805301120fac21580430d0e039400f889f002a00842e5800d1739007e0338b948027227c5ce80150042000c2e58009172e2dc4083401180122e5c0078047173602241f7889f18761644145803700220ff4013400b804a01dc03986010519001e003802d17362e7400f80150016008c0028acf10ea170c04789f900262314648807b005e258c312401f800a023400f803e805b01c45ce401f809e)) (q (ReplayFast.packedGroup 2 0x540058010801b2e540a4801b0062091a001cb9d011a00640098003172a017c3c54003801e0024001808d173628f4034400b8c020132002c007001e00245cb8005000600045cd808907d602340d2800b0012003c5cb808b011a004c566800500022e6c04483eb173a01e400a803b187606ac1458d33109e) (ReplayFast.packedGroup 1 0x173a01c45ce8009172e001c0018005173621d404680010112003400b8ad510ea02340198079054a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000809000081084008000000000000010084020000400000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000809000081084008000000000000010084020000400000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000809000081084008000000000000010084020000400000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [58, 77, 86, 91, 100, 159, 170, 175, 180, 187, 204, 207, 215, 231, 235] 0x88000809000081084008000000000000010084020000400000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

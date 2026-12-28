import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c698c3)) (.fork (leaf 0xe61ac33863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d239c72869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcb58f240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668c5)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe45c1380)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a433849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3946686d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12581a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc70881)) (.fork (leaf 0x1762744d81b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf1ddc256)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1dc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11e23445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1141df)) (.fork (leaf 0x1e61d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea5cd252)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdfdb824c)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xee1cc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc3d802fe)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x13a2544681d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12e8ac)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3646a895)) (.fork (leaf 0xe61ac31823) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18624c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728e3)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c7250)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x20238440861)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1101ef)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x4f01e)) (.fork (leaf 0x17a2744d895) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce19c23827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d88b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee5d5254)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762bc568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16625449883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc758730c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf23e2)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c69893)) (.fork (leaf 0xe619c31843) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239464869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xcd593242)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1d62bc5588b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe65c5250)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce19c31827) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd4da2246)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb5563234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12a8a4)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722a453889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021e43a859) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11f88e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa3144a855)) (.fork (leaf 0xd219c31847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd159b244)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb155b2b4)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x129822)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11218f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12689c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11e88c)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x6604c)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf85e925a)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x398370680ce18823026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd85a9248)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12b8a6)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x114621440))) (.fork (.fork (leaf 0x10213d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762b45588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe35bf37c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120890)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x15222414809)) (.fork (leaf 0x14227c4781f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfedf625e)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69853)) (.fork (leaf 0xd619c31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23a472869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121812)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x109159) (leaf 0x1288a0)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xa213c2684b)) (.fork (leaf 0x16629451883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10f18d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdb5af24a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x20238460881)) (.fork (leaf 0x1b627c4d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12c828)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee19c31847) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844f899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d632c5586b)) (.fork (leaf 0x15623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123896)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4561234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xeb5cf252)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1111a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e638c59873)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b924c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc4d82302)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfb5ef25c)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35462855)) (.fork (leaf 0x10a163) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x13224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf61dc3a873) (leaf 0x13783e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe7dc8250)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0xf61b435863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc35863)) (.fork (leaf 0x10f1a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0x10d18f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdd5b3364)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d42a835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc157b2f4)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x5702e)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf75e725a)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844e899) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124898)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xeedd63aa)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12f8ae)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea35469855)) (.fork (leaf 0x1c61cc33863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xba1540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xce595242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239c728e3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe6dc6250)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4780f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbf57723a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x87)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4246)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb6565234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xed5d3254)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1da1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12781e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc6d8623e)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x11620c05803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xfc5f13e0)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce1a433863) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd1d9c336)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb255d2b8)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe95cb252)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619268))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdf5b724c)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc357f23c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x73066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf95eb25a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227448821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd95ab248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba56d236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf0dda256)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b45582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x102a03) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xca58d240)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c868))) (.fork (.fork (leaf 0x10218428821) (leaf 0xff5f725e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c69893)) (.fork (leaf 0xd619c31843) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d877) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746689d)) (.fork (leaf 0xde1ac2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x128820)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x15629451883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3945686d)) (.fork (leaf 0x10e18d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12589a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f470881)) (.fork (leaf 0x17627c4d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf25dd256)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f899) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d638c5586b)) (.fork (leaf 0x13623445883) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11a804)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xeadce252)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x10d1a7) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e638c69873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdfdb836e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc4581300)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfadee25c)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 21 3 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235462895)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3b4758ab)) (.fork (leaf 0x18628c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x122814)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe75c738c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x10a169) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc33863)) (.fork (leaf 0x10e1a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x114a27)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdd5b324a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc0d7a2f2)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5602c)) (.fork (leaf 0x13a26c4681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12d82a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be35c698c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124818)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb7d68236)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x110a1f)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d53a8)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16625c49883) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc7d8830e)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f82e)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1aa34c62855)) (.fork (leaf 0xe619c31823) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239454869)) (.fork (leaf 0x12622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe65c5388)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d88a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19626c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd55a3246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb5d64234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xecdd2254)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22a452889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba372)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c63867)) (.fork (leaf 0x1021e434839) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc658523e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfbdf03de)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3544a855)) (.fork (leaf 0xd219c31827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd1d9c244)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61d439863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb1d5c2b6)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1298a2)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235464859)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc2d7e23c)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x6a054)) (.fork (leaf 0x17a2844e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf8dea25a)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd8daa248)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d893) (leaf 0x148860))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf05d9256)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc35867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc024e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc9d8c240)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x19222424809)) (.fork (leaf 0x17e2844f81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfedf63ea)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c698c3)) (.fork (leaf 0x1c61ac33863) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a472869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x121892)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3546689d)) (.fork (leaf 0xde19c2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe5dc4250)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2444788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5)) (.fork (leaf 0x17627c4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c8a8)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce19c31847) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd45a1246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb4d62234)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12a824)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x15229c52889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e634c59873)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11f80e)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef3dc)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1a433863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd0d9a244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1d439863) (leaf 0x1378be))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb0d5a2b2)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe7dc838e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61b435863) (leaf 0x134838))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778d1)) (.fork (leaf 0x11018f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12681c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11e80c)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5d03a)) (.fork (leaf 0x17a2844e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf7de825a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744c821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639471863)) (.fork (leaf 0x1e61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12b826)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe35bf24e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x120810)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f88f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xfe5f525e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe61ac31843) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1101e9)) (.fork (leaf 0x14624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xced96242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe6dc638a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2b452825) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb224a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x4e01c)) (.fork (leaf 0x1422744d895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x620bc1682b)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd5da4346)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec39853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb6d66234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d893) (leaf 0x1478de))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xeddd4254)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12789e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc758723e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x12620c09803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfcdf225c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1a433827) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd259d338)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0xea1cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb2d5e2ba)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe9dcc252)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x143856))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdf5b736c)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc357f2fc)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x79072)) (.fork (leaf 0x17a2744a88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12e82c)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1822844e821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da394668ad)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd9dac248)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf15db256)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d875) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcad8e240)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xff5f73ec)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfd62618a3909710fae3098a610c290f8e33d89d287bf16bc2ba43dd8c9208321edc4cf03b212fa1ecc4cf097d0f564ea848303650f4e72b82211cb10f0652783b6871f1b4436781f4870f200c1c3438b8b76179a1c3c80103e906e60dc89d4870b059410641c7838e0832123cc57048e31621c1c77312f623521c0c31d14860c621bfc6c913bd0df633d89d286f712f44ef42cd859a0b1c0f74191906e064441e4237829e08da1bcc77f106d0dde41f8a85107906ce0d989d486eb231446381f486df17ac4e7436d89c212e21b5c893112e27aa1afc84706bd0da643a886d13d50d9e1e583b106cb0d441a981ee86870d0c411835f909608321aec5ef139d0d6e2708359813208b21abc115022e082a1a5c98f130213021a2c7e90fda07d21a1c81f032e208a1a0c349068a07ba19fc34f069a07ba19ec3230652082a189ce791d1109de13b8cbc861309dc65d42f784ee32e2177c277196d0bb613b8cb4845308a45e842eb84522f3a171c22917990b6e1148bca85af08a45e4422f845e2f0a168c22f17810b161178bbe858708bc5de42c1845e2eea129c25317490afe1298ba2857b094c5d042bb84a62e7a15cc25317390ade0058b94856b09d459e42b384ea2cea158c27516710abe13a8b36855b095458d426584ca2c2a153c2651611099e1338afc84f3099c57d424595da09e41228ade854709e456d429f9392194214dc9cd0aa50a564e685508527272429f409d93960272148c3c30761024604881ee851b08542c087f50ae90a2e08589d08513333c3c18cd084ef32c40008cb284df06bc4ea425d929201544ea425996262c542c642539732085c5cd422f976e2ee40aec65f02ba2752115cba7144e2ea2114cbc504362f1a113c5c113ad03fe5c28b8316ae28845ac40f596da03d45b7400b80162dfc5b68b6f0202002c139827516fe03fc5968b3d169e002c13a825516fe03fc5c08b6516ce2d5c5ac8b4b16760a2459541019682287c5a140ff96de2db45918a151649002e14580ff04ea2cfc1398b3104de2c841328b11020208a4115822f04a6089c0058e871d0a2a82005c00b155d089e1138abc84a70964563422f84a62b52115c22f15c908a61148af48203097458140ff84ea09cc12a826504ce2d4c5aa8b4116862cf45968b2f16462c9458e8b0b15fa03fc122822b15ba2b7c56c8acd02022b2a07fcaed15ce2ba407f8276851709d4139825516d22dac5ab8b5905062d3c59e8b2f05132c6c5898a0f16290a0e5ac8b571682286c5a1427984f22b241088aca84f308ac56642778bfa274213acb3304322cd2139c25504de2c7a12ac27304ea0954122822b15de2bc45748add15be2b6456680fd159509d61338afe84e70994586426f84de099c12e8b0084df0994587426795ee000c57c4265960a0854583425d845209545794229845e08a4571422f84a608bc569425384b2094c562425984b209747428e83153d09760058aac84b3089c55d4255845209145704229845e08a4568422f84a608bc561425384a609547418e81153909560058aaa84a7089c55c4245845208ac5674229845e08a4560422f845e09147408e7f153509160058aa8845f089c55b422b84522afc115822f1cfa39ec54b422f80162a92115c227156508a6114822b1cfe39f454c422b80162a9a114cab5044f272c558400b938e2a8a004c00914ba002a111c00914b6002a110c00914b2002a10fc00914ae002a10ec00914a2002a003c009147e002a002c00513f6001a10dc00513f2001a10cc00513ee001a001c00513ea001a000c00113e6000a10bc00113e2000a10ac00113de000a108c00113da000a106c9cd1392279a105c9cb138e27920fac9c9139a278a0f7c9c7139627820f5c00b138a00220f4c00b138600220f3c9bd001507964dd800a839b255c00541cb914a002a0e3c795000d066e3c9800683331e4400341978f1a001a0cac78b000d06463c4800683131e1400341738ec2000a0b8c75f000505be3ae800282db19b4003416b8cd6001a0b4c669000d059e333800682cb16ac00341638b52001a0b0c5a7000d057e2d28006828b15cc001413f8ada001a09ec569000d04ee2b3800682731594003412f8ac6001a095c561000d049e2af8006824b157400341058a4e000a081c52500050406291800281fb148400140fb800e147c00240f9800e147400240f7800e146c00240f3800e146400240eb800e145c00240e7800e145400240df8006144c00040dd8006144400040d78006143c00040cf8006143400040cb8006142c00040c987f2002205cc2b9000902ce159800481630ac400240af852a0002056c293000102ae1488000815305bc00240a782d60012052c1690009028e0b280048143058c0024091827e0002044c13d000101e609d800080ef04e4000407581660012039c0af000901c6056800480df02a4002406d814a0012034c0a30009019e050800480cb01e4000406380ee0002030c06f0001017e036800080bb01a4002405b80ce0012024c061000900ae02f8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa362e586bd0519068e4e785e914ca0d720d0c9d3034228940d1410f93be130452784bc8217042c08740b5843202d22d2c4c113bd12e625c89de8b47001c3ad458f80021d8a10fc21f12b1088611089ae8af300143cb450184461402074c0e9139d15ce2f389ce8ae317944e7456f8bd2273a2b6c72513ad15ae10c85ac8ad305744e68660813b026c04e429780020a5a2b3c7cf13b115963e689d88283085c0a04563842a01ea071c0e3139d03b607689ce81cb03944e742fb85f627622b0c211005906d60da89d485f30be44ec4175843605d20d8c1b113a9069e0d389d28abf06844e9406b800601aa0cec19d13a515760d189d2834b06944e9428f800e0a3a181c30313b10c0618089d885fb0bf44ec45538f8a27622a8c7c713b1150e11189b68a831f2c4ec453f92e2277a29ec009137d14d64b489de8a5f25cc4ef452b92de277a294c96b13bd042608489d0820f041c4e844bb8976277a293c61313a1149610a85748a27185c4e845098c1a274215ec61513a10ac630789d084cf18444e840418012142201fc041007e276429e89d2817b0af405e8b8d171e2e145c180ff056202f45c680ff17062e145c7862116de2dcc5ae82671682089c5a142b1939e04745b68b7316ba099c080cb4101862d0a05ec51305622dbc5b6810105622db42928513017a099c5af8b45055e12d412c82a704f213941518ad714022b62292c2b116da144c4e78b5916ba02f4133410196ae2d740808266817b2d0405e8b428a47275c53c8724833f067c4e94521818e03140f7451f939e1cbc2c5836e8a3b0f4443983b28a371abc1af418393aa060c0aa826e8a3327540a781bd0371145e60386a31811043608689d089cb139457542b185622dda261c4c31c9914562618e4a8a270ac45bc425984b22c5a25ac4b5164d14463b98889103d143e3e489d88a1b389c4a58e288a17348c1958d24895308541a484a88a0f315c3868c588a0b35cc4268d748a07026444c89d089ff276417d80b905f913f635481d3041a001410544f9992e0a0c64a44f598ca319c62b8c59189628f462144ed875e28641dc42ff85fe2762275c9cf01ca285c07144e993b20c0c4ff82fe836f06dc4ea44e785061d1c3a489d513a2121c02a826e890b0ed452383ae87eb0b241f3848487d3212442289ea877b1fac3f7836d86da277a19dc9cf01da27fc07442b7847208d2159c3bd07c20ee2156c48302f6118a143c9b10a850a0e4eb8283050e1d3c4ea42838ea6274213ac3e707d22744139c5a10c1909561fa89de84a7052c21a422f93b204e409f87c484571a3434781f48297052c32789d284531fd43f881f481eb24bc45b848e81e3348c19d8d24801708ac2738229045e09945da825305660ab4005825504e609d45ca8b83172e2d0414180f116862d045c28b8316262c5406685cf139d03c658d8b2f01ea2d0c5a08b8517062c8c59280f10be6274207acb3d16562cec5a88b6501ea2dea156c2ad16960adc07f8b6085670adc07f82b316ca2df40058b9689cf12dc5ee422b97e22fbc2738bdf04562f82273c26517620b4417582bf896e2f6a132c2bf09ce0ac45be826505662d9a273cb9305622ddc5b68b6f17222e145118b82856309945b18b610506099e1228b4684cb09141568b4c848b0ac427384e904ca099c272824489d3096458c44e7896a2ca2272c4e709ca2744574854d15cd139e4ea8ae900b22b9a272cae700ae2ba226ecca3000e329226dccdd000a337a269cceb05c233b21f6c4d313a236b41f68dae89a736b444e8dae89a3134470f89411c3913464ec84d11c3a250c70f44d193a638742398e1e8987392423d8e46897f39a41118e6a856b39c40048e7285670ab45a882b5096a09cc59642ad856612fc12c82ac897f12d45954259962609644e7808f162912de5e9869113ad098662b826118b112d6591809b164912ae5c18b850c7a18dc10644a9810a01ea24dc9d90f3e21ec29687c6892b16bc2d881f48927236454188da8923054c221448f94f6249a244c4bf13bd121619e820b00960e02240c9df133622f44b4447d916622d40fa447b92fe13444ef415f93a218440af84778c3608320ebc1d503ae07ba23ac97b115225ca233c5ed139d1196508820288c3274c0bd89d3029206f40d2445d84760524102445b83ae01ea22ac411081e07ba227c46508d227a2226c31b063e281c44e89d088971f5c3f0820c88931dcc43987f312f6207a223c823150620920afc9d10c22057c3064445867a0bf20b0c84102c220da221c23b0469028e11682330146110611e820a887b0234072443b8c7218ec4f5443991fe23ec47c88fd041a18cc31a89ea886f37f44808dfe886b07fc505820284a3315c1288c58835f18fc32089ea814327541fe848307aa0c540d780b30142082a219c79903e910be2da886a88531c4438789ea8843275c3a486c90e49107e33889d687c728a40da402f805e0f8c4eb441b918222fc0fa4419981a308a20bcc570482316220ac77f08272104533883a821f043c4e8440d8ce2275a0e3ce31043e38ca0b0c161038d044608889d0880f22641bb410b93a2284c08544058766292c1d7409b8136168c4e844039a8e356a10ecdbb043a36f21fdce5307f50ffe52684c087fb120c18c43d387a639721fdc3d31cb50fe647d88f913d50fde4cb899113d5) (ReplayFast.packedGroup 6 0x1a9660386a518111c3e6ce88891b3d1c3632588ff11a504ce5c28b83025b04b4099820a8e1735ac6c0407d80fa158a384cd811b291c061f389d08def32fc3bb8cc08de7014c33446f19bea381a377c6390ba60f4c2eb82bf07f60baa376c70904191bae1da8a4907611b9e61b8c4a870b1604292419193a2168441e8191070a149a372c58910511b8e2be852482d723540b588dc8dc3276449786df8ee61b762a8813d0acd1b6e299861b08cd1b661af820d0eda209235cc92f114e1ae236ac9d10c32165c29346cd899e12ea365c773131a207a29bc9d90a6e24fc2a846c38b3a1492360c9cf0c3216141b746b98cde1a22288c98d0a211ace05f80c103dd1aae4ec846b007a0bea119c231145208ca354c0bf0182198209ac137026a27a2341c6830d0207d233cc9eb07f224e446c46758cf219d40fa46a783de075c34946a38506026c28446a1828e055c0a04695939e02fc3334693828e05dc0a046458b0226343b986448d23273c2c3861906dd1a2646e88db0ede19fe325820c8cfb22ac45681f48cef1da42c7466f91fa23fc106458d8b1a273a1f1c2830ad900ee4e981c1007606820d9c9d507c606ca21ec9cf04d210f2336c27b050227a2335c29d052d19a601880c102f215821edc3db13bd07860f181e103dd199e4e7826901020392332c7450e4e15b2330c40b081207ba32fc19d145e067a32ac1bd0382082a329c26d084119464ef897b116214a2327c5c30a490b9617282e703dd05ce45c88bb03e905c60b8817311d91916439881e8c8719c44eb44b59c0212d2320cddb1be518fe6ed8dee85df373c6d182ee8c7b35e46c6463b858635a22f1cd4f1ad117466a78d628b9f34a469f42898512344a2e0ccff1a25137667f8d1889a7137426945b198ba31ca2d7cc5d18f116b625b8c468b5730cc62345a99866313216bc2d7184501460288bfe8b4f2f945ff458380a22fe226dcbe517f10bb617685d11b1d0bb617685cf1af50bb616185c11ac90b0e16185b11aa10b0e15385af1a810a9e15385ad1a550a9e14484db1a290a2614482a705860bb4663428985123402153c583054e16ac64545838af616a463a457b8a72169c62f4539896e160c62444b7896e15ec61a44b785ae14e461242d7857212dc60742b980a20b5c5fd405185820ae45f3402d801e00341088051059a00b22adc18d113d13f635281d109f9155e4a9855a89a326a433244c39366155a25fc9b10d650fce4d88652813f0fcc04f4245848a178a13cc24516e609e42688b8a8583091416084bf16e9071e0e384c28bab175426145d9838e176231cc5d50bb118d66fd8e0c8c6737e470646319bf6382a317cdf91c1518ae6eb8de88c4b375c6f346239b320c2230bcd711b0d18566b78d868c2735c46c246119ade3612307cd471ab9183668f8d348bfb348469b45fb85c6342a13bcc7f04ed17ce64082768bdf315463445ed98a631a22f5cc5518d517a66158c3e8bcf30b4620400b8016306a2f2c00b1831178e5b982c0848b178c1228b488bc72d145af42b59cc20ad2175ce5f05690b467308e64857f397c73240bd817a300a151c0bd1801002e05e800b180909961518be8817b178c15f82eb05a202f41328bb28bc70a8c5f645db85462faa15ace6305690f4e72a83d28987391426145d99c86130a28ace410a29175e71f8514838f386c0e345d59c32071a272ce1709c9174e70a84e4896b384c25a43ed9c2212d2184cdab06110bde6d482f6843b369c10e83ed1b69087610e8dc28ba335dc2e7cd610b8335342d8cd3d0b5f349c2d6cd1109b70a2467e42e3999a0b8a16dcccb05b50b1666482c489a73314161428985da134c26d8cc30512334a26dc4db19c1134e2698cee84ef324413b44f9992609da15dcc8f05750abe64682ae89bb322415342ed8b560bb426e8c8709f2326226ec4dd194d16ae63885a998b6169e6228583986215ee6108539981612de5fb82d785722f8a160cb8904f10ae626884b705ae0b045d58b87057112de25b8bd489a32dc425fcb4516b5096656c825886272b5c12c42b586260ad425f8e6e856b0ad473b43138626134425f8e6c89a30ad473a41c7838e38bc2688e24838f071c71c44e589ca38b42688e2289cb071c71b44b5896a38ac2688e20896b071c71a430986120fb46dc4309843a371a17bc2f707da36da17bc21d1b890bbe17783ed1b650bbe10e8dc085c70b8c177828919b50bbe26d8ce885c7134c67b42db85b60b8c1448cd885c7136c67342db89a633d2162c2c505b60a2466b42db89b63392162c4d319e50b0e16182c505123352162c4db19c50b0e2698cf084ef09dc16184f919410b0e26e8cae85770c2415d84f9193d0aee26e8cac855f0bdc15784f919390abe26e8caa854f0bbc15384f919350a9e26e8ca885470a8c17180bd175e0b12151c4b717b109e613c82db05860aec5d64279896e2f5a12cc2af096a0964153827905461392222c539007e273a1f8cd9f079a36720c6c89d07e227420c5c18b13b2063405484448aeb1e743d183e7075d116e10a809908b5130610a857b0ae911d610a85830ae9088e11189b680f70854040807a816f085405b809900f5119611d814908ca1172221c47513bd10ee0a78442887323e447d843b0871002600489be87bf08541ef44bd8d4a07445c28b830c4e188427e812d139d))) (q (ReplayFast.packedGroup 6 0x16cc3a2861d04cd199633289d68fff1af42c0864e8d4305dc35042c788120b1a0e9c7ff03a5169e2ed85a691971adc46549358f4e1e940fa4933933614ba495c773125e154248fc6bf0a51246e14b81ee9227277c22a84ba921b162c486490f92f6277a486c773131a20a2485cd9505ed24260298560920f19843b649058fd6277a481c66f0c96235a473c0cf0fd21dfc45b48cf8f9e0c0a466c98b0a85232e2c08890844f0f9c1dd40c38186089c4e745378ee614da464c3f10c490cd619a833913d1153615c82d708321cf45f9405980b215344ea410d93a20434503811080cf019c0368200918f273c043833a918b35f4460c8131b220872090c0210032110404b823280eb048431089d080e301c403a8200902f01bc03982008a37301c60486ad0a351b1636386c503e9205640a881711a90d5e010801f003211041ab47d38042007c5c28b83026604844e785b713a11e8e6ec8ddf1bee18d431c83d30f460fec2eb87d30ba522ee3a489d08e1335ac38482f68673348c19c8d24917319f43b2858e916f11f43b5858e866b349419a8d228c7b18f417747af9a4a142c3d789d88f3f1e9411544338f3e10ca457c5cd0b96106a456c9d70e861cac2b648a590ee21aa451c9d3034e280c0d24637823a18dc4e746e38d6e167c37145bb8b7615f435b8890913f193449888d4870b0d141c24781989631823abc9cf16b21e02388c8350ca900263ab800886af0d5c38844418476110244ec347099e131244bc9df09c2076408748938ff61ffc0fa48918ffe167c292434d82b2139a163c34d053a0b1c3b648858cde23d21f5c3eb13a1220e4cd844290ff36047038d951bea0bdc43cc8111bc5067e4e9817f033d21d6398893b0a851126046844890df023c0ff486d8b0e0832433c5cd0b9607d2431c107142e042242fc14b11a50f56364899f12e9028602a83fc80bb275405089d5009a120c18c805d07a9012e025810a8b1b1cbc2c58572811f023c2c6419f93a611ac0cf485d8d7e26044ba485b91ae29b446e48598d9226744ba419f807a067a42bc77f0b1d215611a8a130461214e02a89d08f33051c13481fc8143015405046778f3219da3c7c27103f905ce0fa81730f1d21463be883a909f09fc137483f9152266c4ba46dd91521b7241ac28b00d2041a36ec99b070e25d22e2c68513a9157e4ec803d08de0bea0ccc5670dba066410641d38b8a1b0a0e8cc07181207440e9820a88ef186423b40a5833e02942af40a783fa029c100483393b20a84181482f8232046c4f4478181fe0b043c88b6c8e1f27540a881bd03691bbe441888f13d5188e3c0882084cb0c4c5fa89d513a62f8439e826517fa3042286c50d0ddd175628685d487e30fc431142ef8e1e0fc417744b58a1a12d21f6c50d07d908761f8821c8bb70c4c2ed44d38dee134a162c6f705890b6e37b82da8bf71bdc2fd42a386260a8a415c31304c9014612c831300a102f618980bc8587096437b83130586358a144c25906261bdc14445ad862609642d645398626096429c42a784b20c4c37b82a71a7d160e12c83130b0515ee12c83130af631ca16bc31304b20b5a15cc31304b20ae2160c31304b20b0207fc31304b203fa25bc31304b212dc62645e9801617a22f3c00b0bcd18ee18986f704b218ea31cc50d0c71071e28681c68bb314342ec44e58a1a13922e9c50d0ba518ae387862a8c4b1c3c31242f787e20bda184c3f11b360c22409c70f1ba520463878dd4901316e42de81f4900f05640a047f782b608d23f2c41718c91f8e494892d13d51f864e880f30a92057a3efc88b0a851f764108a7f10451f6e3fb87f903e900ce4e783cb006603923c2c8770f091f664ec832900720c02167c2cf05aa07ba2dbcb850c422e0a080cb41168604042db89ce8843275c53b84208faf08343bc81608fab05cc3cb81f48fa7381c21b47939bfa1e4c6ff47d184b20c4c15c841905ae145c5fa47cf864a0c9c4f447cd867a0aa418f47cb810e08f4102443d939e00f41eb843c8f93343c6988d330f8f142c68b87c599f2340a3decd2d1a5e142c67c85c08f770f4c2eb83fb0f451ed6241848d0f3a1eb649789268f2f25ec2f2c76b11a9002e18985e50f5a2fcc3ad879700151eb6151800a8eb71cf45ef470f9b92230c6e54313974e052c5d442598e1e096422283128e1f274c38782590eb6273c29d83128e1f2764189804304b10fc61f8870f13b11ea644689ce8f47399c15a479784ca02f23cac5c50b361492023c51717c100be023802f0ac11e4e485890904191e465c2811d17051d863b088f48f1f1da446a4031806215823c6c527024e1422344c9d9041a1a243b7819b0acd1b6e4e7861b0a661b6c3c5ca630add1e2630e861f13d51b6e36d89ce8f0f1ddc3c2c58b103d1e0653288268b2b274430c85950a4d011601780450ac11dd623f846287bf166c1ef42239266088a3b6c2ab052d1d8e01a85608ec30654476475f8b421c0a3aec331041501f604a807c84f337c470141cf980e073c60442458a2e2fd426d40ff848a03fc13c475b862600fc12c47599a5a1d4e6818d168d5b301c3568c088e9f37f44858dfe8e7b301c0e28c088e73212c2cb883c8e6b377c6f84733985e30da38cc8c90e31058e4138163103d1c96458871b8ee624bc0b547198ece163a38bc2df05b207ba388c0970169) (q (ReplayFast.packedGroup 6 0x134c2d88c57049e3162524c2830469291e3be841294831dcc40e4a3f8d8e28aa51ec99513d528ee33d89d691372fcc44d89d4946f04e41b74a358ed620223accd0f13b233ec2858758946321dc2b94a2d8dc21ae2515c59f107128a617981a09137160c44d4a2786be161c22343af8b6616fc1d74a23911a21dc1d946cb8b161b2a510c53b110e1dcc2a84a1f8afe167432749938fd6264a44dc419008e15323decd0f1a0a345c3de453d913614f21efc57f07bd27b63b889ec943b20444c54a1b8ed6207a297c99b09c214ba12dcc5704b631623f0c4770fc21524289ca670a2527d649a89f3913221aa366c9df068e1b324e2c21904191c663f5877f0e3126ae09385708f0b1dac3c248378b42269441b47d18bae0fea3abc9c50ead1c064fa89aa8a9b27cc4e2854c84b31c044e289f304b109de38089f504ed1e8e4fa87a28c1f27cc4e287d08a1b27d428645cf8e02173a201c7010c1d0bbe380840280a3271402842c38e0227144f982ef05850a264e289f3051116b64e289f30b5914e64e289f30a71160e4e285828af727144f9857a85af27144f982d68573271415c40ff938a03fa20cc9f3083112de4f989c5096d17a64f985e8801727cc0058c2b188118ee38089f3138a0bbc31d43d393ea0f4a1fdc9f507f5285e3808d42942b27cc6144a1393e6309a508c7011a89279e50889d913ce0c0a508c8870a7615ca365c8870d95283e4a8828e94032764397851f1402068a506c5b308ee17c21d7c9d107ce0eba505c11d07ce02ec0854a07876228741dc49e7911a279a32bc65711fe23d2467c3bf119d1bb638386ec940b025c0844a018086223417d49ff934a2102016c035018e00b24fdc035009d1eee29083ae8d5727641e586aa854f27cc38089c51a1e0a9a351c9f50bb21eea248c9f3138a30bc29c84170b5d054e0a9823b09221a8c118485f8296235c547885e93f316bc157491f93be25f448f49f7948a0be20a6c6610989050e23d877311b905060a68143028127d672789a71ca11c0669c87ef1a75179e4f98c290bcd13d662884f484bf0dbc52f835c845f030c2d98701080904fe4ec822f027e2a1c2b2425b84be096c105468b8d1605f44ea48238fce21dc41149f3983a076c60f47e59886313c3f2488991122762160c9c5020227c43ab8b57058127c61e589dc93df21e46fa436986d2209a4f6c8fd11b911162d884d28087111402189d293cf010c2b949e5985e105c61b878093c709a43e549e187ce02ec1d949dd87ce02ec1db458f83ea224c2c749db86aa0eba4e5c87b111a0ee24e4c9c513a22db42db82b8938f27141608756938b2d040618b42932f30e46258996938722341b749c1891a346a4dfc8870b1620724dec3c701760ed24ddc79b0f4207d24dcc92f11b926de35d86bd03e90b0616080ff0b6e2dba4dac5a110852536047808d10411ec63d887b30ae523d64798a8511e906060a588d482ff06040bf83648def277c2008896877f0efc37b452393ae1cbc29142bb855e318463b40a98152082a157c2ef055d0966177825884ef0bbc1f88c5104ee31942fd8c7b0c1a0aec201848d0c22346c4648d310c5e35144a6850c89a70bbc26949b385de0aea2f9c2ef0be526c6177827685130bbc14442a785de0a9a4d7c5b510f621aa4d6c64b08ed11ce4a0847313b126ae6f582e31bea18d428684371c0d013e063804f0ac126a626384cb12a110fe0ad843e934334743e4499d93be1ff429a473398ca13d42838732933326942cf88368d5f301c3578c08932f105c63048ed899a1402236c46d128227623aac8ed151a23ba32ec7550cba1c0a3aecd231a4a03c43ae499392f620fa39bc7290e6e27aa129c97f04a5264604380ee8b330d7c3ed859906ed263e2ce8508931721b41a14357810e0d5a408c84710212606337877d11ed25fe11f823913d1043604b810c92e3164c260496f8476054c42a496d863e281c18d496b9bbe09e24b4cd23089634924b1c48700aa0c52463c9cf022a231a239c4731262274a177cc8504da320a05ec2ef017a234c5fe40bd817a3052469cc0718122fd451a8bf28c5b234c54688d48c4f189c316820c92bb16cc4e849598d0a275a4abc08d04d207f451b81fa92ab16843c645c78b86171c0fa495380aa0f9c18a4951838606fc4f4494f91620e3c4ba48398afe149241bc837151220e205ac20b0882022c033c81700e2019c05a494d9aae381c4a5cd6b1bea3604485887892872f842d389d31822304c39e8bf309b524fe41187dd079a2762483c3e70e2e1012315c2c90c5501663a485b30a4d015e02c805713a1210632e894911d9204e12e826e90231dc431147db86be08343be88408def0f244f4462b87860ee2312c7db116d17be62b825b18b117ae4c2822087e317bc2f58c5718b2313c51e8c42862711ec4bd8896820327445b6810101fd0bb61f882ec86130c2417642c586121892157c2af05890a8e1518c1485df02f460b42ed902218aa171c8111bc9087610e8d791b25096617786f704b20c4c17642db85b61bdc1718d0c8e830b6c684448d85b6341a10ec21d10250bde6cb82f684e3252424689d484db09b44e982710e82273a481c0eb120522e600a89068ef71dec45c48b781ba22da1c2c0d707092436443890c91cf03744734009929a00223f0c0eb0fc11c663cd87189273) (ReplayFast.packedGroup 6 0x36046c4890b061218bc63685b109a62b146aa8861185e09945098b57138e2b0c61c85a9157e310c2d5850513b2142c6878cfb17c220ac05e8a15187a13d463e89b3091a346c6988a11086e37ac2f383f10be617ec306840311fe22b471e899b132625ec57b86d102e205bc2b481810cc60fcc14f87d4915b274c23c848b048e376450248619abe359c6be88c105c637d453f8e070efe174c47b86a3133638f2130c27113ae2bf45818bf5091611e45ab89c715860e4c1328a13187230bc2d48abf13b2142c6878cfb17c220ac05e8a15187a13d463e89b3091a346c6988a110bce0fc42f985fb0c1a100c13048439b1238f424882af0eb2285c6ac8af10c263604485830915d51be621b8deb11fe23f46ec84ab0a722812130ca671c7a273c51f89a5086e30bc4ec8b5713a61cf46f5850517c2383c3cf822b0efe05c447b865911fa12ac42189a5139e28fc115877f11ee1d2429e86f90b421d2447c89a50ada22b439d826107d21f7a421cb6f0a721b8c1e482571bb228123efc8951085098639d872b07f1095e62b8c5904c2095c46746e393b211c45018dd9140a315c62c826104ae29e21c9c39313ae273c2c589d905921a3437180c30b6620244e8816f07ce2be41e6898d103d1b8e48a89d70d1e1a341c989d91a1e142c67d8be1105602f42f38a15160609945098c3d07e22d5c4e38ac3187213d42f985fb0c1a09c454089cf0e5e26343ef89a50dc607d43bf816f11ee23e447d86b50e5e162c2b688ad0e9621844f54a819886265c63e89b3091a346c6988a110806362442e85051c1e31b46af8c770c220abc3ac8a171ab235ac6c0890b06122b92502cd890b5e0abc3ac8a171ab2184c57888c91b022a02466c88b119901d64e88075140921861f4888110510e4e4e789d70e5e162c57e8a091606274c43488610f4a0dbc4ec82c90d1608ac3ff828d13a2026c1f3827f0a32041c084839300ea2b4253fc43715ee381c71e8a7e96071a144eb4b019cce0ad257fc22d00da08d21e0c3c1076528a61788a28879b0f341e08a2295fb275c34289d493cf279c17f4afb98c227e257cc34715a5243648689968953026425447019ada360448583090e0223046be8a259abe359a437c46504da289443785728abb0d7c337855d04192bde1c789928fc3274407987e085230d1c1484af5908e0dda2c6c58d139d2a1e497877311a915962b28a870aa516564e885a1134a1654293878d0cde23d447b86590efa11da579cd551abe359a578cd5f1ad5119623284cf01692bbe44c8a648ad7165c2b5451393a211dc289815e90a32694376835f10a12bb63088d6b119236044858aeb9bd6376421b86f095d326ec3b381f4904b212c4124ae7883216a2203c0f7080d16b62d684170b612b9671e8deb086e18bc31c83d305a20ad41fd85d70ba6381c6fa8dd910f127f61a3862a885f1e7444c842e93eb21dc2da89f48af31e94473455d8efa1dc42bc41a5834a27f42ae4ae384ca284a570c94314252b7e6978a1688fb24bc346868f137611f256ec5b30e922ae256dc5cb12692b666818ac0921b24346304ad787960c1256ac9d517ea1cf41534ad387860eda167c2cf0ec5125623b849508cd2b4619e8302860f2e145c1830702652b3e3a2856c945b26345164acd907207d2565c21b0eb92b1e3c4825e921b141c621416594da05944864863958e134a002c0050c4d19fe0d3814b11a90efe255828884a319fc249424b84fe041a123c9d90592091c128824b077d093e13f88628497315c62c824f04960cf2564c2e31be90a6e02b829a958f2a9c2d84ac599f62764687850b14ad28de51b857295872f844e989d517ea1cf45584ac19a2e164209bcb85026e2e0a55fc41718c112c6258849d03f911f623e89268f2b10643ca42b784f60ada55ecc7b13652aee6fe89011bfd2ae635a872f0ad90f2627883c911d92ade330889694a3276401e8a5082a725bc0a94ab59822284a17cc2f905f520ce19188329567242c6be887911821e8a27ec4fd18111ade2c086b68b2334b450b43078436189a17cc30705f113062c884c087bf20ac05e8a15187a1f9427a86c518720f7c558c4db08312abe0ee81df03dd2ab613d828e87bf03fc3ab83df16dd1e5661c82768d6f1adc3ca4aab8d8e0f7a286cd310c2228444648d570c5e35ac28641ff83fe28941004aa9883230e21dfc3bf06052a9e20c85aa954b0fb4551c51507f52a866828d16953f23046818d7d1a2e359c54ecd2d142e354a198cd230662349254dc7bd142d2a663b989b8952f11c44f4487f82920cf2286c87f0a192a4634289d6951f359c4624a8d92f625d2542cc77055d01fe03f856295072d5c4e789d116da16dc2d64a81921618bc43c8df51c0e29fe2e986a286070c0c4ec4a7b914e1eb253cc9d905920efc3e78300919f276416488ce91db09ac4764a778eb2285a53ac7cf06070c0c50183008de318bc43c86f10a19143e299850e94e337f44808dfe94c3120c5304a67914e299a536c98d0d7129a6261854494cf25ec42c4a6590e61e744354a638b4627aa530c9d50d0a275a06dc0db14bb13241004a5b83ea1ffe2ce87fe85130a2415385cf14b3142c67c485d917a266c42e4a578b82173a3b3c76710ad101e073835f0b2e101a3eec84b0fb929464ec83cb05f5293643189d0927f0ecc202893e9497)))) (q (q (ReplayFast.packedGroup 6 0x184c089845d099e0dc4100807112fe03241b980b50caa01aa089cd491aa635b46c0890b06120b52070c5d71a92355c30986e3142e1ef426985b10b562b0c08082c107ce09fc4ee8cf90a32038468181131a2e025c3ae8d2c8dc7362413485050bae35246a98d6d1b02242c18482d48cc7357c6ec861111920b544858d811ad6355c6a48347078e133c04683db06e213b4271884d031a20f232dc2e114f5175e1e384cf011a0edc10083e112fd16be138879d0f59167e4eb816f02ca1a144ea8475141220e450f809b13a202ec2bdc3e7049514561a383c70dd512a605d88bb0ad911d6346868f15d105960b789d702ca273c2dc85bd08361a34574445b939e221c2c6852d136d110e29084a9120d05c66c08d5f1ad505960b789d71bd609c453d8be1105602f42f38a1516ae271c4a18a13187a0fc40b28c2f186e13d42f9879d1b121e843cd8d0f139e14147078685158608ac2d48a3f157e310c63e84170b5626cc2d7817105b60abc26987411a0a1ef468d89a1142e17f45088d590806184c2218d5f1ad5110e6c0890b06120b521fdc6d104550b566ec843710f218bc6fa8a7e82cb273c443858d0a3e14cc0b24297854a0a5a0b7c8a702de277c4cd8442853f0b5414f43c1810a116a187c7490f19024e062807f812601fa17cce3d0e01095e0bc817703dd093e2bd84d282e331b42d8416f93b2274c1388171007a0f2c16482f9060611cc187892702de030c43483c082df274c4ec8171007a0f2c17c8dd904e2275c239892705920c0c19187d90a162bf46878be1105602f42f38a15160609945098c3d07e233ec2828e0f02de274c4ec8171007a0f2c17c84371bb20b24181830f08e6142c57e8a091a1e2f8441580bd0bce28545818265142630f41f88cfb13ae37ac28282711c1e217471e824f1b120fcc0808ac3187213d42f985fb0c1a095c4ec817104e2275c57e8a0913a600f41e582f908e60b24181830f049e0fcc4e886b5134a09c43ff87490b4214f4115877f11ee23e4332856d0e620fa43ef83f884af310c4cb8c6d18fa31dc4d982af091a340c3ac89a1142e28446ac84030c262324317863907a62c041fd85d70ba6381c6fa887912162bc46c0416f985e09a412d8c3709ea17cc2fd860d02de343c4ec850b19f62f8441580bd0bce285461e83f1185e30dc27a85f30bf618344e98269086e09c4493832b06460f2c01e8deb0a0a383c43287a50f4e1e7c32d87a70f4a1b1412b859f098211d427589d10e921e3433785150ab9196e62181d908ca27946368d4918fa31dc17789b3055e123468187591342285c5088d591aa6184c6b68d81058a18bc53f8df510f20bdc6be8d5f1acd05be1f98101158616a46308c7d1366123468d8d311422100c32d868b0d1e38f44c9897b15ee1e5c0ed816f029619fc4f186548cb7362413489d91bb20b241e5830306461f640ec846518da352463b8d57055e184c3ac88c9142e354c6b68d5f1b02359c55945158cb223d21f9c2c9079627c41c9ca4f13c1093e493879f0ffe0a344e8809b049d0986473822a84af28fc3cf417182e2273c4eb88e704ae1a3440442579a1e27642858cfb17c220ac05e85e7142a2c0c1328a13187a0fc45ab89c7158630e427a85f30bf6183457e848b08f2098413889d702e2249c23989d30792095c61785a918c231f44d9848d1a3634c4508840311ce273c2828e0f0d1e08ac51f8c430b5616bc1578759142e356430989d90792095c21b8deb0a0a31b42d884d3158a35546b68d5f1b02359c6be82f7061218bc53f8df51bb221e214fc17913f5098613889d702e2249c473847313b20b2458189cf15fa28244e9858b0e5e2804123830f0e5e1a2c347822b136e1ffc1f1851900ea0cf2123c9e7139d05c62828d0f13b2142c67d8be1105602f42f38a15160609945098c3d07e22d5c4e38ac3187213d42f985fb0c1a0e4c61785a9157e31f44d9848d1a3634c4508840313ae05c406189cf0b7e0b242d989d107ce2be46a48d570c26362457e8479091637ac4e98437048e10dc4e789d702e216cc5b785bf1a1e27642858cfb17c220ac05e85e7142a2c0c1328a13187a0fc45ab89c7158630e427a85f30bf618341c98c2f0b522afc63e89b3091a346c6988a1108062bf423c848b17ea274c39e8deb0a0a09c47078a671c7a0a7c47f88fd0956210c29c84f10dc6095c37c42479886091c2d58d5f0b5e35ac1578d810eb2242c50b83090c5e098214fc9a511ea23dc32d877f101109866c484790916091c21b8deb1c1e357c1308d55158a134c63685b084c3359c6be88c105c637d470385d3038e0f4c58083fb0a2a0fb47018df11bb2377a0b8c5051a1e27642858cfb17c220ac05e85e7142a2c0c1328a13187a0fc45ab89c7158630e427a85f30bf618341c98c2f0b522afc63e89b3091a346c6988a110806274c57e8479091609841238c430b5616bc1578759142e356430989d704e2383c346868f122a05c434789d308f2122c12384371bd6141470787a518da357c2d88d6b09a636045628d551ace35f417b83090c5e29fc6fa8dd910f105c621b8deb0a0a343c4ec850b19f62f8441580bd0bce28541328a13187a0fc45ab89c7158630e427a85f30bf6183461785a9157e31f44d9848d1a3634c4508840313a611e42458247188616ac2d782af0eb2285c6ac861315e2) (q (ReplayFast.packedGroup 6 0x66441347e181d61f82421cd7d05ed20be49b88f911b92096395836e844f02ec11345eb932a17aa3efc7411a351f5601b81a083c72b2c4b440b783c602da372c84b0dc9138e4cd84e307b11f2629082268f7b161c41241af970a06bc5c1477b8b0e212c414476d870a0ebc57647599a1e34142888d1719f2142c2c8467d83ea19f432388d48b5f29842d747578ed6215a355c9d905a61aaa38cc0c30b92231c4e844bb8d6a1bb437a42eb88f625ec25d42bf857e0baa242c521005a1212384c03508a91c062bf881e8c4f2e143138b828df3273c443852d0b191b8e3668a5307b110ae215842309711ade52984ba8cc70b24113465b8cd20d9a312c0ff09b517ee69883728be70d9448d45e7868e0f0c50345d786ca0db21ecc34707b1173e56c8d528b9b00f41e580e48b63133c04682008b5f01c424389d50d0a275a2d6c2f706110fb66f08df11c12174c0e382d1056a2a8c1f68e051bb218fa2cfccf90a2115ee6178c370b522afa2a7cd6d1b01144626e8adf1a1e170227ecc2f0a72105c222435b853e07bc0f1835a89f3133c44b44d789ae132408740a3812e028a1adc27f06b5134e07b80e7131512562dc8a3e892313f4603448587ce11e61b2848488eb0d443b643cd90ee0f32201c0cf01be18921fdc0cf01ba1dea16dc5f305b50f7e4d882da87a717cc2fd43c9936217ea168c3d305a10afe1e982be875f28442014385942235621b9ca111aad0a8e1518a14817b02f450a437198fa26ca17ccc1314250b5624a89ce8583030c1d742af9572275a14acab913ad09963f68a2a845f16fc11741439282050a12fc18d1132214c18c405980b227420b7c0f71205059606788b6828b032c1c24011802222e209fc73f119904e656e89d6826f1fd435b413588e20f22099c25f139d046e09c813e822f24e44e8410180ae0a5206dc057139a153a06ac14b100d01c6138816f00e21e8453d40b58b5a134a038cd0f13ae05bc03880d5016a05945f0882b017a28542f389d3020203742e185b901b6275c0b7807102ca37ac5f089d301ba170c2dc8b590eae250c509811681b727445b78b590eae30bc3c883f30a9a250c61d8cf914260fc461c84f50b5217cc55f85fb18fa26cc2468d1b0bfa27441f98cf903b2105c13483e70f2230bc5b78d0f1b12030c28282711c1e1a1434589d517ea196c6368af70e7a09fc23c8a090916124429c8519021620d415785b11abe1d7408d87c909a628442e087bd0806173c50b86111aaa356417c84f1149e20bc4bf80db13b9045e06a80b513a20fcc67c882b017a179c50a8c3d07e21e445b7854d187213d42f985fb07ce343c6c480c30a0a383c342868b13aa2fd4636873d04fe282425b8c7b0a3220d448689b31abe1d7463b848d0c1a0abc68d8d031a62345c5088d2d0806285c3088d591ad63604485830905a9044e1e385108203106c23a40e188362ba206ac8af0b9a172c3468ae881a30d1c4de4071914e01c2025c9d1022e012a002cb8517060014099407197c220ac05e85e7142a275c0b780b500e21d5c4a18a13187a0fc46878deb0a0a274c34289d517ea2b0c34784750e7a03741ef85f301a21b1c35e8c6d188630bc63d841713ca16ac2d789b318ee16c46c482db055e134c3a08d050f7a346c4d08a170bfa28446ac84030c260402068cbe1105602f42f38a1513ae05bc05a80710eae250c5098c3d07e21a3c23a868517ea03744e989d50e7a0f7c2f98ac31872282468781651bd614140688be1105602f42f38a1504e2275c0b780b500e21d5c4a18a13187a0fc434784750d0a2fd406e89d313aa1cf41ef85f3158630e423c848b14122d6468781651bd6141470784f1149e31b463d89b305b603540708c2f04d216bc2d48d89157e31dc15787411a3617f43e48a110806196c0ec85d71a92355c3098dd911920b544858d811abe35aa068c11317c220ac05e85e7142a30f41f8868f08ea1a145fa80dd13a6275439e83df0be630e405a8d0f0a0a02ec63689d118f62bbc36187ff1366362461782db0b522afc63b82af0e82346c2fe87c91422100c0ec8d5f0c2203446a48d570201044e0708c2f0b5e16a46c48515157e352463e89b305b6357c6368c77055e1d0468d85fd0f920bbc50886111aae0402068c08f099e206c06841018a0a383c6ec88c905aa357c38440e1870a1ffc04d857b13a103565f0882b017a179c50a8c3d07e21a145fa80dd13a6275439e83df0be631b463d89b305b613c461c8d0f0a0a383c05d83ad13a22db46c486c30ffe023c61782690b522afc63b82af0e82346c2fe87c91422100c06a808f099e206c0ec80d081ab35246ab8613082e035429c85b109a61ef450b8d531ada3604485830905a903560ec8b85170604dc09a897f14b9034613481fd0193052c54340b593be1c641fd848080e3167c0ed827113ae05bc0b28d0f1bd614145f0882b017a28542f389d31c1e1a144ea8bf504ca1a2c34784750e7a28242458479142631b406e8a3f0d7a1b440a283df187a31ec62183f1136601c463f84f880e3279416d8c77055e1d0468d85fd0f92284420185af1b12196c3318d8904ca284c4f28c77055e274c1348417185e2754687850509e2293c0708a4f09e2099450989e518ee0abc4e98269082e30bc4ea8505143202ec06a80d101a6040456185ab0b62134c3de8a171ab2) (ReplayFast.packedGroup 6 0x39e07380f706be1fac41046b181f203dc3c8862713a10a8e1518c07017a20ac5f08bdf146630220e2c9d513a60714358445192021142149c9d900860a4a225c44b13b1025600a8094911f0b2450941238c42048a3d4c7e713e900ce01989ce85af0b5c3d444bb915e275a1bac0fb0975037606e83748d031a044e8457b8fce2bba254c0c30951018e03189ce83bf15ec4ea410d821a27420e7c1df039d18fe455863e8447223c111427384e62742156c2cb0559246e235891a87b30f644ef46e38dc6277a38cc5bf0e31217634289d689af135c4ef44d381f2134a27cc4f913bd1d9e3f487668a7f1fac42e43ff93be0ffc25c452993be14fc5458528869f25cc4ef4083869e020a471c28313f123860c68a1e85630ac44e846f385be1bca168c40905a112563f684948fff1fb43ff48259266277a201c4fb05a6179a116c023003e0722057c2830e9208b2048c8bd14f625ec3478a9911c2238c201894e80c718744124029815e00a4048406180c2018c0ff45779162247a1e8c57707a1028e4b78a5301460fd232fc65f13a52bb617b8d7d0a092ba64548932933b26744ef4ae58cf6275a44dc983130e27aa41ec89b10792b7619e8ad8815306dc01580a895b30c74504831e87bb24c41ee452b8a56277a0bac23b037a05d256bc7770301292e2828611119218bc6c0890b10f237d470385d9057e1f442728e031be2377c4608d7d1ace354c5258a9a930303e4079894913012b464e88477041a165c15e4acb82f6274a560c29d0a41297e16e848312a514064e883e700aa20d2279c4f30a011b6e36d820c8a1f297c2a0444b841a112c28748ad8fce22b2473c8e713ad27361f389cc805706dc015826e957f1a6455cca2f03612ace06185bf076d2ac61e389dc952b24c449789d3007a276218bc48700aa0c5c4b140338d6600cc0f74245848a2b823b6c67113a502de4bd876c8107020c05b4a81811607fa53fcd6d0c2e23243178639056a1f442e98e071bea21e44858a251b05215e497848e8d0f1a1c4eb483d97e627544e98bdf0a2e2ac2198c83d066220ea31fc76910ad0b0e161863d0a0912d631f84b48f531ea4542410d84fe043253cc89906f1091e274824692db25bc105833d055225b2539c68513ad0cb6196897e8fab1f541054a67829e26fa0ebc46d03ad29864be8a5d8ffa20fa52dc9d70e4e1d0c2b64a4593aa05ec241857a86d30fa41b4426384c6080a486c2690882019c0a484348f27275424180550f250c5e5228316848b176c4ea8bf517fa0912399cc370fca314439947f3939e162c43b836e876b063444c83b48f53271c2ed8bfd156a30e425b890d08311dee70386a38ba61a8a3b6c9df0fe614a233fcdd90ed919161e382268b271af4292424f910e1dea0ebc9d3038200dc33f409583ae110404a424b9886093a04cc9d10132092a0d2c1a513a5158e04d810887a3164c292433f8fea19120e8c3d10f51073e006833f010a158a0e4cc07181207444e9851713aa073c0e449f98136180c083415983de075c0ac8234933b1b2429a442f90f61ff4217497993be266c4ce457b838201340d942238e7625e4111422f85ba08ba20cc9c70bb62ff455a84db083215ec6178539082e27e2529c019003600741fa4a47831a0f9c36a4a3f911a281a070c34501c127ce3f389f294570c640598314944f084c1004a1f8f060c5234cc2830d3128661b287ba832322640c845cd939e09a42e64a179262229c2264a1585de184208fc9d104fe0764090809709b2042408f89e894270f2c1b2822694230aa4191832083231e340c84095812a08ca199c441066625fa4dfc17b0caa06ea3acc6b30761192635686af0419113632488ff092504c60988983137d0cc63c1844c81e316443ac833101e2096c222479384fe060a3a7c74f144e1e4a3abc8ab0ead28163a283e88dbf1b7c4ec4a0382ba1d5229bc9d9110e14dc4ec4a018f06254a4fdc35f148e08324f8c5b316b10f7633788db13da0f72033c44100ce082a091c9d100ea048a158c2bd14d60ac24f3c3e1070107260e4820a86b309fc1ac49e5809a0c624e6c521076d220e4ef87eb110526fe42d88fb0261090e12187ce937b082c19e804d0641232e2e588ca93670d1452d469982ba1a6413749b188aa118a350c1dd0d41091612289a18eb62ad203dc1df00f503b604380ec932f26343c3493d926a21aa05cc0b101720c6a033c08700cd24de27d80ad0cf3104449b41318cf224f433c898711a901ae098806a8a13015c02a85088cfb263433e498f89c2056c116494389c210fa3fbc4e10fed250605880b908991e0661b878115090ab623582ac848b169c55a824505f109ce3a4827286eb0dd442b410d93a2045408647bb87ce1eea49cc8b107a924de35983668a5714ac54a852886e331841b8491b88e6229c493490781fe271c5b7813916b1240e47b8a7311e50a6e534829a897703ac32584ba8df3273c2de86f88247048c10548e78b660a522b7c5330add233e48585051b01233654489be918f34c41d748bb888a141c27e48b9837a228a3e1c7c3124d22de1e58a06915f202414a44759a1e142c56042d185b211d215ac2d1056922b62e48aee913b162c4e748978ef619ba430c59b0a11214e0ec889c833326340cc46818e9a1a0434185c7131d1f7601e8ad6833316243ee416382c6))) (q (q (ReplayFast.packedGroup 6 0x277a43ac92f1309204e4a48812906720cc4ec405987ce0162349c98910e915de2bb89de86771fb44b840dd818a0cea067c0cf01b9119e23389ce86f70dec4ef464f8b361b1c32741d583aa1a4a3b3c79b0ecd1d5e3f4875695bf2264449886a90bb19ec42e877493e327c45b749078caa06ca3bacbf505462b8c56f8c6d07be2af457089070ee928861f88a2096372af41ef4a2194420f7a570cc3d0fc92a3662184170bd9239e07f85da8eeb30f461c84f48c8710043ba424598da0f2458e800b15be2c6c1f88c3b185e09144eb874911ce2d644e38a8c848b2dbc07f8ae10c86091258ec9d7017a0a8c4158bf50ce22f824bbcc43082e25da32ec5a1134a197258dcc430016105c2f64adf801630f41f84acb84ea0eca55fc9d715731d24473488989be25fa29cc67b15950126024820a878305dc0aa81b8849714e41254349829618b219dc349078103a619d888901d102664e883e70131073e00981ce935704944d54a2f84ba09c44ea81b1145e204a45dc9d50506057455f44b385922be21f7c1210b0d0a1604684cf0965010614283ef008112ce0ee8798849722ec12544af876e12bc1d943b1895a12cc1d8409993a2015404c4aa38d1a07d22b2c56513b11e3e37981ee896b12d455146e98296023c374878e861f27442e3830e909f2754243815b109e09fc02a8ab89483263452044158fd210522b8c7770ee61aaa06ec0df070e0372127c98d0bc9046e4ec8533023615c20b1c73d13a9042e0b5816280b70d1412740498092016c0854805900a277a262c4cf09f6100426245c195be343c2e042278796089a427c9d500aa121c42749b5939e02042e644f38cf6275a26ac9a51369087e47c821e84d7135413583c509e52c6616984fb08c52c5e134845c8f17273c2df858c88cf1e2c233426f957209ba4d7c411081e1482211c423135d2c5668785fd0c1a296424649af884e0c523bdc8790ef51d7e138894904ba06cc18a89d5063202cc32a419d91321e744d7868d0ebd062e0c5819c94fb052453e432f865e0cb2495c92b13b127861e582c913c12c3e1f38b0e932304544c84a5f94be0b741f3805501660ff2589c9d9007a11ac1e582d309fd2c464ea8bf30a2e28c2510c733157918fe4e785bf115515863cd863e8063276401885611442273a52ac1d10dd50dee2448a5506f5217e0f0836c8c1f183c2d5402790be2752012c0270049163e3bf858e8d43102c35045fd8bfa343c68d4b0b892a038226dc9c709b52c1e1a388f095df056c58543758e5e162c4c6837495af076c2b64aab89e213dc4f44479853e11e2549c9d3026a2c1a47ec05507ce2932291c5bf0a45213e4ea815b109d1436246860d1a360bbc28648a5845216ba3b7c76f11fa2362388c7e7114906ae0d5871094632ff455a486193a2171c43081f48a5f1fac2974979915225e2478c717156123be2398ad68893023c22448ab9462273a2f2c8ab0bc91de64788a9311dd1c564eb87490ad91c4e325816d0e2a1c4c3f188da8ecb1de43b2858e92ef313c63248578f3a215a036c92f00d9009601283148e4b25ec39246af85ba2bba356c6af0d5925d643b85f18b1617c23fac7f5155510665fa89d513a62f8420c458588ee16121fbc3f713d625dc4ba49038cde240a545c1170fc504de09b868d126927de3ce8a7a931f25ec54c40af93a2099c15e809b015d217e0a781bd151502a63bb830080db2a5423989f713b100ae0ad802b0fee263c03680a8904b20944ef485b90be216c46e84730cbd16163978584961f0aac4b14b0b961627520c8c9d10e9216840c84b0d91fe229c478415793aa055c585c48704dd27de4fb89848ebf1a3c449466b8e921d7a315c67b13a5175e2eb89de8683276416483c306820a74335862b06160c0a349c1550d252c263f0869f8d3e1a6c33788f493f307d421989f88b0f0cf424389e50f9915ae2c3856a81930804102847b01912bbe17082c915dd29be26f80418916010244ec323113926162398a9505f5149e4e8861f112a149a33fc50b1a62362471e84750cfd236646e8a6f11b119fe6af867e8ea30a84181453d93461d444a3853c8f13186430d8789130a1ae24fac9f513bd204e1388812960f254445144198e7a1062582c9490cad2b761648adc8b0b16140994b038afa15ca361c8030d85074e2be81d29603015403a456b8c32212c2b549fb81f203cc07d89a513f52bf6296892a95df29ec4ec405993a206342d0805895871a144ea82ad0cf6274a31ac67b13ad0fb631a83ec920f241c56140b783b2076c45880b6917f274c23581bd03411dee6fa86310ef52276150830089d313a444e8246913f229c44f4767917e1d9a546c2450ce62b82545c9d5036e28240dc4a7d83b210d253cc5a1134a29e2519c8bf0f4a249a4e2c9d10b4222643a485c90a4d1ab635689c50391287e1d9818d106d284e0ed86bf06d927d645889f4815302a40a8820a93f3224c31f49f592fa14a24c3c41106c925ce4ec846b007a13fa49dcb8502462e0a499cdeb11c908c604d85a104611f363e6820a923f19ec15689d280d301a411948259336209453e85348d6f277c35b8488915f1fac4588a8c8e77221c4c3893b0e76150a322c3470c8920f62be81328a1f276428785668f23010c4ec448193be0e1c240477582f61dd2307c9c710791536307854d13a5) (ReplayFast.packedGroup 6 0x261434682c90d3a015c1d683910b7605f449a81e70a0206e448d88330ca90a1e4ec8043044e1d244e883e702ba12544d2817d04560f443bf8757123a1d52113c67b13a5010e6ec8d0f0d3a2fd4005860711ce2ff45918a2f07e233ec58f83d313b2142c3068c43030e383c6af828300ae10dc33d89d317c21cf45a486251bd62aa46258b1b1382231c3c58d0314ee345c1c28d6b0c2e0b0471e82f7058238f46878cfb0d3a2fd4303867b17c2189462189d30e7a239c5fe8b231552312c3c58d031a2e2c7c58d89c114ee0e144ec850b001628bc1f883d30c1a231c6af8d6b0c2e015c1418b491bd610dc6ec81871c1e0d344ec83c30d3a05a433d89d30592015c141872f0b7e0eb41cd817d0a32040c2c5804310ee227455b81010aaa0a1c14989750bea089a1a6cd89119218bc3518e070f2237d217bcd490a0a354c6c085ad1ace35f417b42c192fa20fc081868d070d089e091828a82d3089c2a285e70a7e38f41ba898d0b16141c0b481871c1e1cbc33d874913a227644f08b5705920a7c6c486070d3a2fd45f0829b05820d4c1a883650c0a095c1a646059abe14146a48d0f13b2142c00588e717fa2c8c51783f119f61cf43128aa909ea0f4c30682ef0c221fbc40884ab096e0dc44e085fb1ad63604485830915d510c645b843085830b0421845e78cf6274a2a2c2270e9227440b489d90592179a113c9d90a16343c34e8bf50016181c4738bfd164628bc1f88cfb163e0f4c306816918da2af44e088c7188636240c38e0f1abe0a0c02b863502061a344e98be10e7a2d243128aa9169a312c71e8b4114ee1d046b586171bb223244678aea83cf16fc4c687e710ee0dd44088ab7131505b64d283f90efe23dc3bc815d130905a60b4834702d229841ed869d0e5e28ec4ec89a70a8a274414d82270b1618fa0b4c5bf0d3a0a0c39780570b1626343f388771022208c55b898b108a192c31586f5169205b40b488a711ea079c38945ff87860b243e445458d1a040c44986050bfe074c1bc822a89cf1f7c3e344c39a062c3a218ca3f0ae50f463a489d109ce10c418b418789f6061c4ec869d00ae0f44169891f0cf6103c20889d3090a274453585f50a8a130a1e8c9d900ae16fc3f38877156e120c48f86991186100449289210eae23d41e8822a96872aa45a14b4f95522b9a33ac67513a5233661b88cc8f87049c3e143d187a219ba303cb6f0c0e2db25a6c97d0db92d2e3ff80e09693056c243826e968f1f4c3ae429b81fa0a6a2a2c6b30cb5130e397858b034604cc07e8125052615142618100961f2ba458745f1910e17c23c5cc6d168101760c3805c8dff1bfc37d8754823b21dc2df872f023a1e2a55bc127024a17c2021c03d008618fa14dc125053515be093856e94d3040453482928f8704941ae47b98f721f0a14dc29b052510b6216843104dd044655b89de812f274404b81150221208645488208443145c5f989d516da273c5ab85b70b0608825a2c9cf16ae16dc0284835868e0f0c33145ad9abe14146b38d811afa16b2024c8350091218e621841710c5047608e89748f8f17ec3e383728f03105c3c04b4398962d0620b82ba8ef730bc59342f785ee1dea076c9cf022a03b2495c9bb125501ce1d28d8880d301cc034483d8e5e20f22e2c4870b892b866818ae08be31cbc2f8467783ea224c3bf86768b0b16144e741d183a20f0c40f4b3f9a0a13722a0c1250a812cf616983cb16790fb61718df507d92cf627d8758913b22744ec4b3b93a222642e489558e92255259cc67b0de6274a248c5ab154e1f4c2484a11890e01541f38a108d0f008401182c907ce161a25ec1870d0e27520afc9d10b66057a110caa91812301c4e88b6d097a088201dc9d302f611ac01d4b1988d62c624b4c9690a162762567c8d3075d1cae2d9872b159d0ec635483b0966f127425184ec96230be45888be0966b08f4540451797e6145a587c37311a7343c68b404b93a20f9c02542ff93b21f3c17f4791919e21e2110caa9008e217a00bc3e90441005600b80150e2e2c3a2d3c229088d14ee29d879085f3169c55a82f911a6136a599c68513ad07e60f881f901c901ae32a806b041509be13789d4966311ec4be8488965f269c27088f6965b23fc337835f0b120cda595c4d909be1f3a594c9d107ce27444ea850100b92c9e573841705752c964e88b6d0b6e160a591cab50eb603fa590c2e30f452b1e56389ce90b32a9c3ad85aa904325ec3f58858866f2634410432d865a0cdc2204333957a2c52196c32d06652c7e4e387e4963b136c5534b1b9886105c466cc4b06e103fe07f8ab505f2234c312451791ce2ff417c8b1117c218920b1c85f15522f8428b816317bd1b2e3b9898d119a1b2a510c5e914412c262d489c707e21f9458d43f791520fda3b1c69d161100c63b1803080a3239c02843739a660dca1c2cd3307090ebe69983ae8e8334c41c245fd8e8217f2574c7411a39123624685fc95c3123468e4a8598c62a12151c2a3187528be1518c3c80170a8c00540bd817a30ea4e3c0bd187916a605e800a8a9b15342d445ab8a9a16aa42fc54d1871169e4e385a68bb7271c2ed40ff81fe169a3b2c76503e900ae01589d490a31c1c428411b8236273a0d6c85f13bd06ae0d681aa812b006404a4985929228ba113c2c9044d25e657489de91fb23f44e8497192f2)) (q (ReplayFast.packedGroup 6 0x5a44ec410180861cbc2b640fd820203f4216c5b90b7a24bc3b3805c87bb08a453240fd8202221c55b80430e5e015c3b3842d0ada26dc07e85f107ba1864536442d80860404397876708b615b21eeca0b13a10f465738b4087671e0c48143a78b82354a041c08311e10b065fe8b228347274413f82c0823b03e42c24107914e040c33b4101820214fc4ef41018e5e040435e80430b7215b2080c1010e5e010c35a81390d1a12ec15785bd018604741a2877f13a2162c4ec805705920fcc1f383cd13560e9c04d827f020d0406080853f1c7a14146af81a309f6383c6a4811d13b2142c6878c6d1b1233ec34b867b17ea274c5f08ae30eea1cf44158b1f0c1a2af417789c10c2217ec6b58d8112160c2459088c11afa359c6a98a7706ea189426d8b6d07e62d5a1bacc431685068e0d18101023a276402181d186ea26342c582c907a21dac3f4833703a20d7c09380590766030c14a43d18d1a12ea1d3c9a5107621441af86590e05068e4ec81a30b66274406181010b16047416483e71446276c4c6881f0d1a28d21a6c85f0eb62aa20d1c1010a7e38f4282872f0086162c6a4811d1b1233ec4ec8deb1a1e142c0d1835306aa357c1d381a31abe0d541a883530202162c08e89d90e5e0fcc3e188a7131a31b41e886090c0217e41bb835d06de212c1af80fd101e19bc582864b069a24c446f43d1931a204421b89d907e62d5c2ed83e70a160b24687853f1c7a14142c58d491b1233ec6f58b6f1bb20f4407b884b095624fc0288521164607147078411123d0f466ec88a7086e0fcc5ab85db0a1614146c48deb041a0e4458289d315c6095c24281c50f26383a1d3c9d116da239c21b8dd918da15b41e882870de60e9c0e28e0f130e247a1e8cdd9114e10dc473850b0a7e38f42828d491bd61f0c5a28b23038a383c48f8455042226dc3ab876b122e2cb446c43a791ce03fc5918be117fa10345fa428793a624c4326824f0ce906f64738b1f050e1cf45ef885f1635068e0d18c6d020214146a489d90a16343c5b688e70b52010c397811d0b160b244e883a70daa229c3b18bf517fa2c8c4e383f119f62c7c1e9860d05de2af44e085fb0c2610dc2db853f1c7a310c6c48deb00ae357c6b58d8112160c246ec8aeb1c1e120c29c867b123e06cc4e98be10822103c22b81bd0e7a2cf45ab8a8305ae292c19e8655017213a21d3c18d0bee0ee427689c2838b2c7c5848abd0a19068e4ec82c902021cbc021858b023a281c218888d01fa15b435d89b7131a0d143b5881e82031cbc08086bd0b72010c2b641018202068c08089d9023a010c1578139018605a44e841a38d6a040c0c14101820216f40d181010b662744061811d02d227620d1c9df0d7e060a080c10113be1afc0818182827f26a44a884d909110406397804313b204742b682c9068e040c34b867b0456106c1a68101024e04ac4c68ab70eae1dac0d188811116245455888d90bca274447d88f90da614f453141018d2e19ec3bf81030d76010c39781010aaa156425f84d10b1626341a287570ed605bc48a891d06be15a409f88d90bca20a43aa88fb11f21b4c44089a313d6071421c85a28723229c1ee411d90ee162c34b81030b7e010c39780570d1a19ec114834d12ea22ac2b686bd127a06342fb89d104fe02ec08e434d824a29a217bc2870a0e0dc214dcb3111b50a2e533820a850f2aa458d41e583ca28f20dccc4b1681010e38f8042812f274405d809681332744290809903dd047608e828a83071a3424040798b220e1202ec7730cf9010e34e867b13a6015c03c848311760a0c49089251232248c02181b913be1a340818b4b09f60b74241817d13a2089c1f3805d1402031406383fd0526086447984550ede2b0c47f818308960d944e540798086040c34680791695079e43d829a80f3010c4e883e700f21a34081872100ae079c1d388e305ed079e021805703ce24bc45389d101760a0c33d89d307ce05f4390872f050e15f441e87c300ea1d7c53d87b111b219bc19d41e7808627441f3868d02061c8402b88e305ed01e6346810300862d2c4e8804303ce06e41a686cb050619ec4e982d90a421abc4c2807901121b321a6c28303ce19ec16089d285ef03841a288388583274404c871702aa261435741e78d1a040c0218b4b00861b2c02b828313a2010c1f381e701761c840dc89df0e5e0d1c4e5856f13a20f9c4ef8347139602ec33d89d302fa1cbc143857d107a15cc03a875f114e24bc53d87b311b219bc19d429b8f3a2b7a149c42d12c50a1e33d89d30d1a08ac4dd80010a4205544c28a7a83cf010c4e883e700ae238c34681030e42079a113c2dd1651079e0a280e08373040c3468b4c830f2744138898514560c640a780488087010c4fa416987ce12ca06dc2c71399010e68789d90a1633ec34e8bf50016181c4738bfd164628bc1f88c6d07921834021874913a2061c7078d5f0506015c45389a5058238f4113873d050e2614137867b090e2f843128aa909ea2af44e088c7037236241f98b5703ce2764021874913a206e41f9869d02d219ec14d872f134a1a341f382c9149e1d2c1e18ab30206036c2ab88a10b160dd42c683450f8622042ad859883cf352428283750bf618446b58d8112160c2459088c11afa359c6a98a7705ae1bec3b084aa8373010c3a489d1050627640b48227050e) (ReplayFast.packedGroup 6 0x274c59c82dd13b21aac1e5846b007a02b409f82fd082211540f083650d6601f41dd8685062207da1dcc04913a20ee43ff876704550ee648f89d8809304fc1dc83d704fe02ec16e8a5f07ce01543b380a100921ffc1154049890601242808a6687730ee44ec43d78cf6274a0ccc84b0b12066452087ef14a90ee659c891f0822223a080cb3905ba247c207867880ef040403b402b95de00ac02981e0872327641eb82c7113a0784015435b919609821a6c2c915a50d064ec83c30ea10b6616c82df0131077e243817d03bd057e270815b0b6603ac079861b02be02bc141874d03c20cfe0298b4886431ffc34687a8862b0ba419041c3838606fc4ef834707c20f944d48aab0d6d010627b84df00810b5e0058a8c837328b44ec412f8bb62ff40978583069a06e2128c98d13da19bc12842b98ee22072121c243067904764e785b301ee0472143c7771202216a13bc8d30709093e3a48860824f274c09381a0848331641208c56838b008c010875c81f703e407d89688347006400d875c827f277c35f89f4825f268417c412b99f2167c26e838480ef076403b412789fe1952092c12f024a154a068c90b1c7a1bc203bc13f139e03444ec835b07ea0fcc5b68d8910ba33ec5ac873d1a1e142c37982c90c1a357c282853f00ee310c636812701d603cc2a486270cf62fd45f08ae309b60b5c05a81bd1a0629dc26e8ac513822b3c1c28af115e635543088d811afa16b448588c105c6068c707812b123d068e71e87a2824f273c1ad807718da03444ec853f1c7a14146af885d1a1e142c306873d114e10dc1fa83f316da36244c68cfb16b2176c09381a3081610446ec8deb067e383c5918b1f038a2af46a489c113fa19fc0c68d0306ea0c545f08a170722227c1af859710160dda0d1c127139e0d6c03b8c6d01a22764164853f0a0a2174687850b0c1a1bcc39e88a707ea0fcc5b683cb131a33ec5ac85db03460ffc19f840f015a2c8c707887506062c7c4f68323157a0c1c4e0867f1a060dd42c182b917ea10345f0413f8cf6274a095c9370d55049e4e7835b00ee03444ec853f0a0a343c45383f316da247c70781d5139e31b471e89d91abe1bcc28584371b1233ec5ac85db03460ffc6f5833f06822c8c6a48dd9038901de1fa89cf06b603444ec82c90a7a0f2c34689a500ee049c097812b0a8e093c2154077939e0d6c06883f513b20b2463687490d6a141c29f8e3d0a0a357c379850b1a1e00f439e88a7086e0fcc5b683cb1b1233ec5ac85db0b520a1c21681770816104403b8dd91bd60cfc7078b23138e04fc2ed89c7134a168428385051abe16a41a383551a9227ec42882770cba1c0c5548bf50cb2189c2c1413f8dd60ee415b83e507c209b4396865f034e2f84238813f062a35243ca442d934a16843a4868d0d6a229c1e5898d06ca0ffc1dc8001081e02b40c689b310ea20dc08289ed124e1bb44748702850f075406889d9123e383c4e7835b07ea0b24636868d0a0e14fc71e85051abe1bcc2858d0f0e7a229c21b83f316da362467d8b590bb616a402b81a307fe196c6f5833f00020d0415b8b231366352439689c71bb2152c5f082868857087c4d9877f082a287c1f48731056d068e1e583650346175a1ffc3cb06ca05921fac9cf01a227641ad83f313a107e633381f90221087e4a28929043d0d6e1ad8261139e274413f828d013623f21adc7ff04c31e7c13041f793b207dc48f434b92aa2742002c22d00090c565ac89cf0c4a0c5415c433f96b2176c4e78bfd00a20c565fa86b10d3d07de0bd845f08b225cc48341a38812102c0b2410388fe10040e840d183461dcc49789cf0ece034408189d10a8e1ffc02e40d1834603444e74103824a04bc1f983e7017607dc2b282e10a3903464c688a714da2a1c323810316960d144e8819907ce03420d1c9cf02061a3433d89d3169603840d1833e856f1ad425441a393a2191405d81a2850f2fd413b84db1551093e39387430e0a168a0fbc12f0a8107c646188b107fd07b64c6877302d621cc3f386df0dca1a220e8c17b163105961648758820f19ec4e94101820e10b408081070b6627442df80c30086276441a81d082830a7c1b24101820e16f40a08767136e0404365414183b2276408385b301fa27442dc8141050d041e1a586bd020e1d9c115410793b203f41a584e10d7a041c2c580430e5e015c24382c9050e229c0b284090816109c18d8315148e07b43e186a90cb507b64ec832b0646263435a855d043605bc19e876b136e084404a81ee82cb03f41a581db0d6a1af4143814113a20b2429f858b0e5e015c50983bd06a60d4412b81ed0a8e1f0c4db86690efe05942eb88070296245412741ed83b61384087814113a226340ad84d70dae04d415b81ed03ee07c42b587f707220a042188a928283056c270827f002a1a1c1ac835b053e2bfc1fa866104ae05021a5c0430e5e15b2083c58b01fa21dc34687e7156e10ac0ed86b50d7a1ea449e84e102b6041c4e8818d04fe2bfc21c8687062e0fd4213821b069510e64ec8767045510ae021872f0ad90d2e1a58342820f0d1c07e81010d7e076c35b84c7099610ac35e86bb02b6015c083867b0d0a27644e9826f02fa0a0413d81b3027e10c616487cf13cd04061a380fd020216cc4e8827f0186056c218837d0aea26141178a7a886316cc4e885bf0186))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc361414d899e13841a3814c802f10a400b44339bb20c4207cc417188630bc5ab89cf10c6111435285ab092203e425544319bc20c1a216ce07086d011e5a083d1008e020a215c2cf086d0a461698290881b176c58843ff93be1ff445e882487eb07e415a43f193a2005404c432d859e377c0fb830706590cbe4f78e0f065d0e4e1c982f88493383c2e942438492090a1ebce0709c90f063fd8a78877711ec489436389ca079c1b143b98ba20872025c9d10176012a1c9c75b14610e460ef82b486c7077c15f435b95b6224449a405181fe1d6c02840d18c221c2c46480d0865f07dc7038321057d0cb670382b50643174c0ef43119bbe0ada10ecd7d04390b8e1718630860f0b8c6fb42cf90f218c215bc8791bed0a366b68d82850335ac30a427b8bd217b2135c5a907e1002e00583f0849b17a41f842219c7618e20fcce3b0fa107de71e863883cf38f42ec41df9c7a1f420e1c08f0a4905b6459816c8057121c01541b58b6a079a0d6c58f03e9003600682ce830f0f044ea4177850229ba0afcb4913a90516197832c826f0b245084095801a0252093c049096d044e34689d6821f08844e841018e56275a06ac68513ad020e024854c80ef11a4135404985f2217a021c07700860c844e883e700aa09fc526809b051a0982021c049027e040429f808300ee27641f989d10d0a37646c485050a16217467d8c6d16da239c39e8bf517fa2ad44e38ab90fca2af42468d0f1382231c0218d490bf6184c4648e3d1abe37644738bfd156a383c6b58d81121621e43d188c11afa359c6a98a7706ea189433d8be08087020c4ec850b10ba33ec024813f020231b41f98b6d11ce1cf403b89d10d0a2fd45fe8ab5138e2ae43f28abd091a343c4e088c70a7e0b246c48e0f0086043c6f58c6d16da239c39e89d10d0a2fd45fe8ab5138e2ae43f28abd19f6343c4e08dd90a7e38f428284370c6a2f8431283751a0629dc13b8613119218bc3518e071bea21e44858d811abe35aa021c08313b20f2c1648101007a2274285885d19f6012409f8c6d07e62db4473873d00ee27443428bf517fa2ad44e38ab90fca2af42468d0f1382231c6ec80d50de6362428284b31abe18444648915031a2fd44e885b30a7e38f439788a7027e383c089805701fa010c24381df09c2056c0be8ad7148e1c3c0da82510416070c3c6824d0461044e5b688e70e7a2ff455a89c70fca2af467d8d0f138237644ec8505086e049c4c689ed13a216cc22681130a622b42093cbe10c4a0dd46818a7704ee35ac6c0890b10f218c43518e071bea37ac163815b03c227442d984e102be02bc30c8250822726344f6858b0e5e193422688151419035604189d9027e0fcc4e887ff0eae08aa041c13f020201dc3b386cb010627443ff822a80ef049c48a81130ffe09840248127035a2764285885d19f604046368b590bb61cf43428bf517fa2ad44e380770fca2af42468d0f1382231c29f8e3d0a0a10dc7078d89026e376406a898d0092229c09f8101024e06b417081131a1e04dc4f68dd913b20fcc5b68d890a16217467d8c6d16b2176c39e868517ea2ff455a89c700ee1f9455e848d1382231c621803d079614fc71e84371c1e2274183858306ea340c53b8277021e37ac53f8d5514ae02d433d8be081ab35242fd86131192051409f810102261ffc4c686f30d5205f411580010bca078406a86b2828b37ac31786a31c0e37d443c890b1b02357c6b5410f817e27641e586f3090e1aa427082c702ee061c0f084f109ee09ec08784c706c629d209bc049024e06b44ec8d5f10ba33ec0808c6d16b2176c39e868517ea2ff455a89c700ee1f9455e848d1c1e141429f8e3d026e10f44ec41379a920bbc6ec8d890a161bcc21b89c10bf6184c4648d6b1b02242c43c86310d46381c6fa8deb13b200f41e581f88227049c0d689d9027e274413f83f311fa21a43d287a7013626dc0a2826080ef049c48a868d0d6a049c0d689d905c2229c188853d026e1a3c03b8113068a030c15b876b0efe199446c873107f221140fb4311824e06b44ec813f13a20d6c1f941f7912a13520d6c7670f3a1e84346811280a3014455a4113827e26cc08989d0830f276401e82c704ae0e42093c1f7024e02ec4e887ff04c1049e02481f70cf61d5c08081ad13b20f2c01e82c9030e246c346817d0d1e26cc0868126830f012408081ad13b20b240c387ff04c1061e4e8827f07ce01540c341f78eae07dc05d89d10ffe08aa0fbc049027e04046368b590bb619ec3428ae3138e1cf45f08bf509b62aa427a8abd0eea3624379853f1c7a141421b8e0f035a276467d83cb007a0b241f9848d13a201dc1ba8d0315d22b3c23a82770c26357c6b58d8112160c246ec88790c621a8c7038df503f237aa0d6ca7b0d1a1a3c5a589d104fe0f9c02a8985030e055416c4177868e0b1c35481ac810709fc1a38083156205dc0aa88130d5d01de1e5868d027e01dc52783b70d1e06344d9877f106d01de3a48077143e2b2c3bf85c682270b841f989d90f4226ec1a2858102260e4c4ee41ed914e24a44a28926837311cc17e419985de184a080c67b13a5012602484fb027d012609f83b9118619ec4e98571131a07dc49788d50c8e012459c89d10ffe103c20883650d66066445681008333066421981ec8333145452a8199137606e20fbc3b90cf6) (q (ReplayFast.packedGroup 6 0x2166ec8d0f010a355452b8d23038a0514540826c810b141453886130a9e232448582cf03ee0ad40ef85d31c0e0adc6ef8a25118900c642789d10d1e1da4115838f0d862062014c9cf13b202244438773005202144eb802906fa00c4342884e810b230c0878313077a1c02018c9d70d0a00c449280891a9233e45ab85db185e09ac05e837d009213d41e98b6d139e27442db8bf50b06275439e8475091a0bbc2828c6d07a2130c30980310052275c0638dd91c1e27644e888ad1b1223246a48cf90986340c39e8505185e357c38580851216218c2cf8d531ace10dc46282cf1bbe07dc18382bf085a0c8203bc68d04560d14380403186fa275c4ec8089139e00a406388870ee624bc03b835506a6042c23d83130dee0444493827105be276449780f513aa1a2c0298031072a109c01240c781161a14427408b8fd62764443877312f6209c40888b1125e2744045879b0f42253c416883102d6287423b81250561022e3f589d9110e1dcc4bd88b1125e042a044c37d13b200a427081f1068e13144eb86e310a610242058089139e022c3cd89d10851022e1be89d90052275c4e78773110e276449784e103e21b8c1a384c5091e1a3c34688530812102c04489d10aa2022c4ea85b30dc6085436886c3029a177c19f408b83ea033a044c44310ae213a042c9d9092a1e6c115407793b21dcc49786b708f605ac0cd8a9880df093c4e8402999f22d5c2ed8c2f04d602f425f897707a6105c62184371bd6275c1be89d9139e0ff40148d490a0a01bc4e88b6d009216dc4568b1b1896362424682ef00ee1a144eb407793aa2fd439e8c6d07da0aec4318d030986167c3098d530a9e242c33d83091bb22f8431789ef15aa381c2f1836280df00a428289cf1a920ff467c8b570bb630bc13580bd097e25dc1e98c43086e37ac4eb837d00de383c687807718da2af424689c105de1a145fa8393186e312c226808500aa09fc4ec88870ee6229c49785bf0f3a1ed43f3871109361a3407d86e104de1ef410a857f02ba055438b86d90b4e28044168b0c810b36246af8dd901a101de4eb868513a901be0148505139e27643b98d4907fa33e45ab85db185e09ac05e84bf12ee0f4c20b8c43114e24bc21b8deb13ae0df46368abd091a0bbc037873d04fe05ec33d8dd917c20be461b8c4b0576340c2618ae90c261a145fa84db154e218c2cf8d530a9e0b143178077115a2764443879d0fce089c08583a5018a031c1dd407799f236246af848080df275c34289d480530ff467c8b570bb630bc13580bd097e25dc1e984171886275c1be89d9139e357c1b0873d18da2af4246802913a2012462582bb1a062ba4567808b06fa0d8401483fd068e0f6426c84df09c6133c4eb89cf05ba05ec241807700de02144e889d91159021615989510366014c4898085011207fa045ce0f0d0a2fd41f68863033a36246ec84b68113083c10481b680df27442d988a712922c144c0874d0a261f8402b869b041a1d5447086d4805333e45ab85db185e09ac05e84bf12ee0f4c1be836118da2af424683fd0d9a0f642678c4313ae27644e7827f01ba00a41ec84df09c6133c045402980521a144eb402997ea0e4c61b8c4b00520ce43ce84bb00aa09fc1f388a70f6a27dc137868b02aa08941078717021207fc037875e80531abc38b80290112204a1b0c9d70d0a275219cc347056636246af83d9099e105c21b8deb19f20f9c2028a071c1e31b41e28d0f057627046818dd9087a345c20c827706c216440ff833911110ff64cd89d713b222bc3b386d10455022e02a827f07ce0b740bd848300ee0ff452f8a01028a07fc045875f140626fa25dc5b310f61a343478ade8903343c21b8deb089a1204385890b1aa627bc6b38e0706c7231425d8362897f275c4e789d90d1a1a3c58544058d9a26bc20242a799f2340c68b8c2f16ae0a9c4e7426d939e221c0d181e304da119212ccd531ace0a3442183090ba2087412c44198a0a03420cdc9d9110e1dcc49786e10ace0d7c0cd886d1039043e4ec8887116622d40fa89bb15f901264e789d10b6e2db45ab8c3700a2043a023cbe1009230bc02384188977377c13c437d86fa275a25bc4371bd604ac068850484f337ac21b827880bf07fc02f8232896719ec4eb41418d420502255cb5716da0fb442c447f8da2200c29a40fb8ece08aa07bc0190036161a078cd0f19f211fc6818d1716de30bc5ab80f101ee1f4c2d540f7985e2d5c17c8c37189633e44ec89cf090216442d580fb01ed0cfe1f1833e88431084329817d114512466178bdf01061242254c2c9053e2862248c417057509b6136869084c708e413144858b6a15ea214c5b30d1e08ac1c7842883071a3c0c144819a1e2a143a980f088ff30bc5b7824088eb30bc5738438848303fc61b8c4b04820aea22fc07502650d361f3834c84d702f4135445996de27446178cf91a06345c095827709fa11642c88b851706086c31b8968854f14442c88459054e13f222cccf91a06345c22c445b918a141222cc59f0b222d1c12543bf985e2d5c4e78a5704b603ec10d85ef077d0a9e10d80fb095503de0f180f70955096e6178a57038a068c3ae825b054d11362fd87c7038a068c12d82ba854f1f4c153444b8da224f21f6cb57164a273a12cc25907d910f64638acf0a161f12114c229098110e620b83708853) (ReplayFast.packedGroup 6 0x2164307400d801e003204ac0210129058e028816283970f9c4fe41bf90fa24b42a141b18cf6274a0d7c98d143506ae200891e82a3273c43b87e70b7e28dc50e407f93aa01541f382c90702005434384870d420a7c29089cd03de2abc03f82e905e60bc417a84d70b0e195417f815104fa06c2008c3e7059212a40088a06833b26343f887848023121c02a801105560c520cdc7eb116225ec1ea4197868a2024566415b92de0fba0acc3e702b60a7c00a831702b21094353415994a60a7c09b8015088205620c4c36b10e221aa0bcc05711c105d61ac81ee80a30144206415f806a2422087c9d517ea043a0a6cdd9086e12d20a2c27f12ba0f8a099c97d0d1a1b72095c78315b104965ab89cf13a22db42db85aa823b2fd44ea89cf13a216dc255411b8ef61cf4248410f8e7a2c72014c02903b200a44ef81db116214a44bd410980ae057a014c02901f5040649589d8818f053c06340fb93be266c454897b0fd60d3a078c8010ac10356462850481a31ad438386590cd5033e08e86da8117065c0c4841280bb1ffc115402993b200a44eb86f9139e1cbc4ec8773131a273c443858b125e1d9c08d88a711b201743f6889680b71dcc4c689cf110e162c49788a70ece1dbc316870d0c8e0b54299852d00b61ae2044c4c709b20dea03bc9cf0afa0e2a027c9cf13a20f9c49788a70d1e1cbc3ce89f901f615f422f40318e2e273c099857d03ea00040f789cd009e223429d84668053357c06889d701120df40188505139e27646a4802916ae176c617826b017a33e427d868f18da383c68783c9011637ac21b86850ece2bdc5fa8393186e1ccc55e848d13820bbc30880770f3a36240678767092a08aa067cc4318961134385890b061218bc0fb82b503be174c7038dd913dd01de01885051a922d5c2ed8c2f04d633e401489cf13b231b41e480bd114e24bc27d837d011213dc278808b0d0a2fd41c98733157a123417786110ee6221c68789c1186e1d9c6f58e0f0d1e1cec4e8805516de1cf429b87ad0d1a07b45f08271128e1a2c03b8b0b09b6260c6218ae710c606bc20b80fb036603c422683bf04b204840df80ce81a3275c34289d4819f136419a408b810a213c4e84089806214144e789d91a9200a45ab85db185e09ac05e8cf9090a13ec4eb8c6d1b12383c1e4868f1a1e03445fa80d5006235245ab85db185e09ac67c802913b231b41e480bd17ea0e4c3998abd091a0bbc61b837d139e13ec4eb8e0f090a362439e85051a1e270442783ed15ce2c9c226870b121604043cd80cf10c6022c54d8d531bb2359c0448a70820300c4282870b139e276401484851b12242c5b68d0f09f6275c3478e0f18da221c6a485370dc21a345f08345054e1d3c6a98d670116376404440d5872637ac61b8733086e1d9c55e80cf15ee12344e08c4305de312c308844d0e16242c184862f03ee0ad40ef85d31c0e37644f740d18d0a275a067c0d513ad00c645389d906fa00a449784fb13ae00c42678b3501a203ec3ce8d890f421e6c34289d513a209fc5b78cf91a1e31b45ab85db185e02f45fa83930e662af44e0826b0792123461b873d086e37ac707868b0cf6009c5f0875d09b6231c5938459054e033c080837d099e2cd401489d9125e13ec4eb80d1139e03ec34687a116150406621886304b63554024890b061218bc57b81f7056a077c2e98e071592357c6b3845a81f71a144ea89d104fe249c4c2868b02aa0b6407ac3e70ebd03465ab85db185e09ac67c802918da0f2405e89d909f6275c018868513aa2fd41c98733157a123468789c1082e30dc07a8c4318960aec21e8d03139e06746c485b306fa1cf421b8deb1c1e13c427b867b17c2136c431859f0256033c07d80d114ae3554024890b061218bc0808cf918da30bc5ab85db072630dc6218c4b0576340c1be873d09b6218c2cf8a571aaa14144628d5f1acd04065648e070ba6071c15a8aa504f237646ef40fb805213ec4eb89d90d1e1a3429e81ed139e16cc3b988870e7603ec1a2857f0b3a20e4031871d07d22b1c4c1882881eb27644eb89cf0d1a1a3c58540858d0a275a024ca25051900c64eb80f5010a13e4205840900620b841be848702b604044eb868513b20df401484f709e200c44e789d70b66034439e8d0f0f3631b46178cf917ea213c02483ed164e340c68b85910212355452b80d510c5042667c837d00522764018879d1b12021427b84f1139e275c2d980d10a0a30bc427804918da1cf45fa83ed164e340c6878b570bb602f41c9873308ea270468b859104ee09ac1e4848d087a2db42db8dd9082e13ec707854f121619ec48e847d17c212545388c430c760222080c9d107e20f9c427827f00aa14840bc8a2b035606ea07ac68513a9035624a822a81a3133c6918d25038a068c3d781450f5621ba067cd5f0501031e0a481748113184c46288c9065902164ec803106fa273c4eb879b0852274406a884e80632d5c2ed8c2f04d633e40148c6d079213ec70789d709e213dc26789d9125e02f41be89cf091e19ec34689d517ea213c5718be10d1e1cf41f689d116da01243998475164e16dc2d981b5091a340c1258d8915d22b3c2cf812b010a0df44ec892f005213ec247884f13ae273c4e8868d0d1e16cc49383870062143c04489d70446256c4af8101039a14f447583f70396104a044c9b911c9))) (q (ReplayFast.packedGroup 6 0x25dc62180510dce0dc44e085fb0e16242c13583d3091a096c1848afb0ea62a746b388c518da111452b85d10c7a09e202dcd89138217ec385890b06122a7c027c2e303ee0ad46ec81e88063275434289d680570b8c0fb82bf03be0adc6ec83108003018c4ea89d7006200040158055139e1ad445385bb0d1a24d433d89d302fa07b44d2872f037e16fc01482c907ce0abc52d868f04560a0c3a581ad11261dfc02782710d320a4c3bc816d11f60622027c77f114e19ec4e989d5124e234414988f68057273c2dd868d126a27444e280d1045611dc3fd83fa80030cbc01889d700021af413040018062275c346868f1126018c4ea800104fe273c0be802700aa01742df872f00520b241e183e70ada00ac027805b0062273c43b405b84c2273c2df872f0afa164c2b189cf0afa01dc1b7853b113a048a015c03113ae1a343478893139e1cbc0df85bf1132074c3a2893d126a08ac43881ed03ca016a000c9cf13ae00c44e888990b7e000448e87108003273c4e889d70062000435d86bd0f5100064eb8031114e19ec4e9805d00520f0c16489cf13a20bcc44c853d00c627541ff85bf0e5e05f40e981450002273c0e9879e80031a34493891b0d1e08ac56f81ad106600043bf887111a200ac47b80fd132a2a2a031c68513ad01764eb8031139e16fc01486cb10ee1f9c03189d1020e0f9c02e868513ad01764ea805504fe0b24097403193ae04fc01489cf00ba00c455f89d100ea030c0b4407580ea088c4e940758062273c14a89d7139e00c43a38abf13a21ad442786fd0d1e1a344e781970efe1d5c48e86fe80b7180c30583788063275c02e89cf005200c42d980c302d22742018c9d7043e275c4e7872f026610dc6ec813b00ba0d1c6368b570bb600a439e82c9035e09fc02a816907ce0314342868d0cf61a3c3458bf5109e2f843ba8ae3004e37ac26d8b1f06ea2af42fe803118da2d5c2ed89d70d0a19ec5718b1f157a1dd409d873d17ea2f8426d83750bfa06bc4278deb0052142c09984371bb2362468787df00b633ec3a98d5f03d500c60d8816f130a03d40aa8075006106c65b783e700aa09fc01482c90a1636245ab89cf19f62b846af81eb167e02d43e981b11275087e33d89d283630cf41a041af8052142c4eb89cf026604ec6368d8916ae176c4e88b6d0b6e2ccc0288bf5163e2c2406f8abd0bfa19ec05a82a71a1e2a846af89d70a7a229c21b8dd90052273c0ab81eb125e05bc49988d9128a1efc3e086930f12119a099c68f026505be45389cf13ae1cbc0148a7b0f6e1ee4581847c82af01e467d8ac5044e0352099c6bf026504ee4eb868513a9004e00980c508f101764eb868f13ae017409d89cf157e274424a858b00521a3419f81b1068a07d417081af0002220444583e700aa0f3406180c50a420a5412b82830e8e1d0c3a5815702d904ee54889d480bb275c347805c825f26344e7858b0e5e00a428f8a3706861e1c03a833104360cf4239824680c704bc544898d114e14f44e7858b0e5e147c51b86c100c60ae423b861f04a219bc38985eb0fc504be453853d139e162c397851f146e1b0403184470c3e094442487e280bb01746c4812f139e1b2c67d8c6d16ae176c5fa82df16122c7c55e848d13aa10dc6ec89d70a7e14146a48ae5020e2f84427873d09b637ac1ba84c30332232431781f7056a077c15b89ef1216357c385412f8d0a275a05acc4313a62f8439e80b481bf310c097405d93a2275c09d80df00b904f66ec8199062d04ee4c689d10ffe106c4e785b30a7a162c397834503ea204419c876b111605bc19b847706be0d743e1813b027a144c10f8a04835f1a340d781f4867f1a343ab81f48673273c2c581af15450ae64c682b8849325244e788a704910cc64e78331131a134a124c6571302144a121cdeb049108d619e814f048608d214dcb2f05350c5e4648316860f232448583068643376421b82cf13de07dc15b82e983be0ad20e7cdd9086e073a13cc4311bb210dc215832083d701e413c88c90c5e14140f540d58092242c13c8d67119203541744321856e0ac41904335967e0e9a198c8a704a107a618881e884b3141412c43178e16242c124430793de0b3c11082b707e90ba6167831105d109266ec8437060d073e39a8e030c66092418b415f899e0764270815f00be081c0e741bf931206fa197c9d70cf6274a0afc2c90222095c0af432d8cf6275a17fc5050af633ec2618d0f0e161d4c1628a9d05fd054e02b8152864309f4701828105690c5e140827d05690c56356851b06460cc216ace0305a909de6af8276860f18bc19742ff9ace18bc421832e85eb1a144eb42f38d1e1a340da42ef93aa2fd417742f193ae125434687a883d71c2c0fb890b03d60ad2177c73d09f90ba60f382b7072107ae4f781e9856e077a0c4c1e903d6062216fc5db07261032160c51711ce0b02124ce0904910b5670484e483cf381c0f341c79c0e071a15bce0704910ac66ef8640854f341457442819c1e2a920fbce0f03ed0886707822084fb383c2ea4279918e0a0213bc3af050109b6177828084b7231c3084259875e184a127caa909e9092e2e08384844f17046aa42258b22355202ec05d13ad059611589d6805700ac4ea41638796059208dc163023506f602881bc81a3269406842238cf6275a0f8c47f13bd073634289d6801f) (q (ReplayFast.packedGroup 6 0x275a020c9d70cf60102024c9df00261b240c1404196ae273c4e885b716da00046178be1010627244e985db017a0144399843704d600a4687850b0092275c21c82db162a31b402380310fbe01e413b8d5f01460bd417780c51b120bcc5628dd900ee0102062cdd903d501d634289d48093004c4eb88208063273c5ab8be1139200045b689d10b6e011c01889d280830b14190403195421a141774013802619ec4eb40138026000406289df099e07644e98031009209fc4538029026a0f9c1648041029e052421d898504c601d4595812a808300a4164804907ce00c44e9829f0026000406e83c300aa01044eb80c513be07642678b3504fe229c19e83190f6a0c0c1a0829d0caa07bc3428186818b275c02080f88093220c4eb867b17c2274c06289cf008200044e889d705e633ec20b8b570bb630bc05e897718862db42db80510dce0dc4055800f15f62b8413582db091a00a42858013006231b42228b3f00f237640688deb039a2b54112804901aa273c020800113a2275c1798cfb082e2d5c2ed8c2f017a25dc6218b6d0b6e014437383710156003c57d8ae10052142c4e98c6d088a2cfc03c8be1039a2b546af807681ab0c8413b82c481a300a409a82c9099e076459a86e309c213e4163848709ee0eb41cd841d084e057c0638235068226f2062c9cf008227444eb85b511321ff44e7899310ee1b3c22540a38e16141203bc2250092359c5764041808219ec4eb404193ae0104453807713be266c07881f1045501de01480310002274c4eb80410a162d5c2ed8c2f017a25dc135841718862f8417c86e706e20b6c58a8d0f1b1210dc63682bb0fbe01dc0518deb1abe1a140878445154203144eb868f01e22bda062cdd903d501de03b80310002274c4eb8d0f082e2d5c2ed8c2f017a25dc6218be105f21b9c1b88c6d05761f7c014850b024a11145508079139e27442db8b6d04d60b6c58a873d1b1210dc3428bf5051208946ec8d5f01a901de4eb80410d1e03c457b404181f633ec000841716ae176c61780bd12ee310c5f082f90dce0dc44e98041006231b415d8ae10052004c267829f01ba09ac16d848d1b1210dc03b81111bd6357c687850b0ea637640f540778002004c26789d303b22cd4018804104fe00a40e58077094a10ea03bc34707860d3416481cb067a12b418181d5158101d60ec807680bb1d3412440418a0a33ec000841716ae176c61780bd12ee310c5f082f90dce0dc40928afb15c2273c4e885b716da09ac16d848d0062274c39e89d7005236242858c6d1a1e11143a98a5704960964113804912160c246af8d67118a1a145fa82c304f1004e07d80130062229c01489d700ba015403a879d0cf629ec4e987b507ce04d4345804105920c6407a8325064e22b408f40759a9200a400080310026275c02e850516ae176c61780bd12ee09ac621841700ea0b6c58a8d5f142a31b40518deb0ece36246878437018a1a3c57b86e70576139c385890b061218bc0fb82b503be0adc6ec89ee80bb004c4eb89d101a222b402e40d18cf6274a02ec9d70cf6352401480130002275c2858d0f188600c44e789d100c61cf46368c2f0156218c5508a9d082e2d5c2ed80bd12ee2db42db80510dce0dc4273826b05b62c543ef82590d0a2fd46c48be10512178c146890b06121a3c21b87670a0a2bdc02e4013910600a400989d70a163524000841716ae176c61780bd12ee310c06286e706e233ec68789c10bf6357c282870b04d60f4c246826d01a200c463682bb0ea62a746b38843061203e40518deb0641028e13f81d909c204dc05140f992f62974368826081a300a400989d70a163524000841716ae176c61780bd12ee310c06286e706e233ec68789c10bf609ac1e9848d139e16fc43b843713a22db405585b7001e2bec3a98259153a357c28289f31ace153c42187a70f4a0c2457b804f043a17445628c6d0889004e00980fa81572d5c4e789c901560fb2009cb570bb6000461780bd12ee09ac67d83d31a92105c6218437005214140098075091a31b42858d0f138217ec0cc80c50dce0aec6af805a818b2d5c17c82df01572f843398bf480ef10ec0638901165d00ae6c4890b061200aa03acc6d1579018e6178b57139e27442db8b6d00a21b9c20b8c6d05750176462804e8027275c0ec8cfb006200a43f5899b00ba09fc164805507ce010400984ad094a13c4090843b02b62b7411a8783063209c433d875513a616bc0ae829f03aa02ac0ba40139a92141400089d716ae30bc67d805d1abe310c03180290a162d5c2ed8001185e02f44bb826b07a6343c3068a1507ce00c413f8d89082e310c33989d317c231b4009815905f22af46f586e713820aec2fd87530e162a744858d670612231456481ce80c72fd416f86e700c600a42858d0f19f6000420b8b570bb630bc05e897706e227042fd870b04d60f4c3068a151b12242c184803107ce09fc636801302b20aec6f58753153a359c4628ac9039d018e33d89d280bb273c0008505185e352462189d116da16dc6878d5f00ba00a44e8850b1a92000420b8b570bb630bc05e89771886273c2db8b6d00a21b9c1b88d0f138217ec2828d5f0e1609ac1e9848d04b6362448583090ce6274c5f08c6d1392090407c833514ae359c2e888c50c7a09e202ec11d1b1200a42858001082e2d5c2ed8c2f017a) (ReplayFast.packedGroup 6 0x4c4538c6d16ae176c61780bd139e27442db8b6d00a21ccc55e8a210a0a37ac4eb8437000200a46878b15090619ec48f853913a62f8439e89c91bb2046c0168347130e35246af805309ce2854385800d058a01cc1ca80250c5e242c3c189ef020a1cd44628d6701e20bbc4ff8862805b004c21b8deb0002275c0148dd913a2273c01682f11b1231b45ab85db185e02f42db8b6d00a21ccc55e8d0f0cf62f844e4811b0fbe288458a89d305a616cc241874900820bbc0838aa104b223243178505006a35240788d5f001e03d202cc20b0882017c02c405d9a1e273c2db8c6d002630bc5ab8077051101064d288a7139e2524420824902f21652016cc6d16ae176c0098c2f017a273c4e885b716da01443998abd1a1e275c33d8be11392046c3ef8dd913a61cf45108b150a0a37ac21b88631542041c12c80351a9203c400782c50c5e00b46a48dd913a214146f589d7115a2b142f1884313de02ac10e8d5f0ba100b66c4890b1abe00b201ac01303b200a44eb80010cf6274c09a891f08ae14e424189cf13a216cc16984cf07b6022427184df006a00044e7892501a100d614882b312a2068401a891300c2082410781bb036e015c02e40138026275a016c9ef0081004e3428001023e01fc27d8d890052273c4ea8bf50026047c014800100fe100c4e8853d09f627f40c689cf045e275439788a7015e040c07e8117005a24bc3b780a3139e23fc47c80ce814723643e087690f7e2c0c115402d8002047c03f89d5015e376401481031bd610dc5ab8bf505be176c63689cf0806274409c8b0907da16dc5b681bd01be17f46af8d890a1633ec570867b016a2cfc03c827701462324485862f13de141429f81050e6a23146b38ac50449004e6a485050a7e19ec48f81ab13a6103c2088deb005a37644e88b6d086e1b2c67d8d5f16ae004c5f084db05be274c39e824f00620f4c4e785b7024e0bdc2468a15119218bc636813906ea02d426183350e1603d66b3890b118a27bc07a40cf91f61bbc06740af8cf6274a03fc9cf0e5e16fc03f87f30fce21dc2c580290002049423582cb0d9626344cb80af02a2091c10d868d067a044c3ff87a88227273c4e8827f07ce2c02057c9cf13aa01fc08e86bd033a1a0a03fc685023e000427d8001023e27540928029055a104420788c3139e0b2c235864301fa044c095800112422464492868f139e01fc014846b0b7e047c16588990a7a2b7c0da83470786048c438811707f2236447a877702ba0bec01a81e103de085411587650efe2cbc14d89ad015d04ae09189d0824b0cb44e9402d8052000416587bb143205fc0164123868e17fa08fc9d713be1afc0c1411d8a46275a083caa1020d043e68784e6820f01e452c824a81eb079c39a80f4815302a446a410583ce03d616a80f48157376421b80aa8083079c6b38041056903e64eb80430d0a275207ac1df056903764d280dc81e32a8419a8a59153903764e885c90321036e4ec821b067a0c0c17e877708e605aa06ac35f0c520fa2068c8990b6a1c42044c08913bd031603c827701460c1a055c73503ce0b5417440858fce101a041c625002d003e282854e800b160c5b689d1154e0014007407f8e7e06fa03bc95917e901d6063820a80b3000401489d302f60ab438488be8093275c3fa822a808f1b1411481f48083077c462896b07ad00c6005801385be28ba008c2c1145d000600082c90051000600889d70d0a13cc00089d313aa015402340018002004c4e789d105e1000600880010446274c01880550082011e13f817d0a31010634289d68063275c34289d480032d5c4e7802913ae274425989d318da16dc5f0800116da004434282ef1abe176c61780bd00a21ccc55e822d0156005c0238d0f0fbe00c451085fd0092362421b80590a16010202cc9cf002612543b381648093273c2d98023003e004c014867b13a6052432a8420808f01d44eb40118022275c4e78013092a098200bcb4f16810046008867b13ad00464e789d7002612540088cfb0ece08aa008cd5f002e011c4ef802900222d5c2ed8001185e02f45f082f90e6631b455e8d0f13a6012439e805915222fd426d8b4f0f161f7c5108b151bd6142c6c484370ea6031202cc34707861a8406d404993ae1a144ea401196ae176c0008c2f017a2f8417c8733002e274c02389df009231b455e8a210e7a01546af83e70a0a35246c484371a1e2c5450a808517ea136c5a7878b09ce1c2c48583090022293c27b80591bd618bc0fb82b503be0adc6ec89ee802314145ab85db000230bc05e82f90e66277c6368abd1a1e139c5108b151b1200a40088deb0279016601489df026a108c03f401182821a84008404993aa1a144eb404780261fac4bd893913ad005e00b867b13ad005e00b804913ad01066ec8156802f274400b89cf05e2004a00bc9d1002616844d280411bd6229c4e789d70e9216cc29e84950a4e011c0c6805904ea291c1a588370c3a19bc3be877f11d611dc34681f5020a249c0f6892d0fc6226c00b404793a600046178b57139e27442db8b6d17c2020c4e485db017a014439989d701ba10e413582db162a01046f580770a0a357c6878d890052142c21b858718da011c3ef825b0d0a0bbc55080d101aa352206ec68513a9035626781d916690346273870b12160c2454e8d67118a013a03bc0130336)))) (q (q (ReplayFast.packedGroup 6 0x8440538303020a128459b830b0216075404940058236362407e8001011a35246878c6d13ae1b2435f8c2f16da239c05e8977157a33ec4e085fb1abe1414385890b1bb2105c621827b07be2c5413688c912be259c0ed894d000a11cc4988a95001213fc4e981f300cd002607589d113ae03f43918961000224a4496804313aa00243a6854901aa099a002c0f313a203ac3138abb1bb20b3c67d8b6d1a1e046c4eb86c918861afc617896512be076c6368d8901fa000446e8901000a1a144eb400593aa2fd416086e705761d4c54e8d67118a0c4408682b70c7a09f42e882b5158a0a042228e03000a1cd45ac8deb01a60ec4243867b024a250c4e982a900cd018e07680fd000200d404382c9024625944af8967079600f406d806306be02a2031c0fd000200d4043811b07e6274416489d7024625844b2895f0d7e259c0ed83cb007a0c0c06d8105041a0d7c24c84a1093a022c03140ed93ae19ec4e940a98eee2532053c0f31a1e239c05e8977157a33ec4e085fb0e16242c20b8c4304f60f7c58a826d1192274c5ef864901da0aec3a98a9d1ace2314086863d0ba22b1443186250eda2fd201ac0fd0002046c16489d702461afc0ed811f014e02a40fe87cb040a128459b818d024e1ddc01a800308820a6408e86b2806b25844b380fd0002046c1f989d10e720b244b2895f13ae1afc0ed811f079600d44eb86d112c225944b38725131e1f5c1154035806a23740b5820d032a0582093c1230236275c35f80fd023e076c00080a90796081416481fd166e0f8426683e512fe1f2c11d833d0942128c053812701fa000414b811d0d65049e2208039060a19ec23789d2823b275c34289d503aa19ec4e940a981fa0004054803d023a274a054c1230296049c07e800102360fcc4e882c913ae257c35f896703b6047c1e580a9064a0ca41938323088216c410084cd09922cdc1f289e9000e04ac494892d00da00d43bb812901c6188c1f4853c8257048c4eb814b0da225943cb822a8153052c093896512be0bf44778300814f0b244b2895f13ae1afc0ed811f01fa00041e5812b0296029c4eb80fd000200f433d89d2814f03bc09280a7102e049c19e8035015104ae08d89d70d7e076c08f80fd00020f2c0fe84b109461baa093c9d70d9e1b444af892f0d1e05ca092c11b09461274375412392f61fac41f411f81fa000408f826913a5047e33d89d6823b19ec4eb404593b224bc022411b92f629744eb86d104c1045e19383250cda05dc0348a0f0f9d044e6af8505151d0436167843105620adc701827d05020ad2085c9d113aa1524340410583b20ca41918066820703e400940fd93ae264c368822b124a1d5a07acb3b14921e32076cbdf1056274c3738a310ce22fd2074cd490a0a0ee206fc9d7006e29cc4ea4067888209a453e806681a3117410540b588d223b2055c0ef0c420392052c65504d205ec0eb826902f611843ea4037806607640ed8970806702d4019848313a2012c05d8a5f00aa09fc086828a806700dc05a802904d202dc05a86f3004a00a413480a5090602d4379802904d202ac05a803d08d600a40bd8033016a00f4235826901a210bc58940d182f619540d481a10292107c522820a8067034405a83cb007a1a5423582dd04d22c4c19184490fba1e6414c803281a3195433d81a08157277c0e8898708aa0dec04080bf144e01ea052c9d9115211240fe814b125e0e0a01bc47b016a09a40bd80a50156070401b85710cf606840d3846d069102ae23d80b50ae2033c45680aa819f052c0a4862d041624bc58940a588f6120c05a86f305ba00a4134817b0f96052c0a3807d014a11b4235862d0ee62762052c0a509f626c203ec0bf00fa0d9407d40a5814a277a05bc019003e00840334025805209a44ef84fb016e244c22a8024816f277c0408353017e01ec100821306f502d607d80af89f60032055c9d9007a2c4c07c826908d605ec0d486550f96076405b89de80bf277c458805e8147274c4a880a2808724c402140a58ffa25e2051c44f034900165b680048143276410680a10ee20bf446e846f092611ec12940a186561572049c2c90be500d62398034811316842e186c7092a070c072407f86aa1f9c3754077908a22541bb4063929a11ec4bd85a480c3221c074404593b21e74022403f807e1784076405f93be267c4ce4059882e310c61788e7017a25dc02c40298052004a01ac931152a00d202ec9d919f6142c122860c80b303fc466404590e627643b9810a8087274c1348473152a197a020c2e7030a011201dc0bb132100d64ec89d305fa0cf40a480a503160812016c927071206e2014c04313ad0036006868513ad0036000800d005227540d589d6801b00344ea868513ad00364eb800d000200a41698a5f07ce19ec48f85390142274c2078411053e2abc29081ef06ca198c0498655145100960ea8364801b14146f58c6d13ae004c21b8b570bb630bc05e8029139e27445b685b700a228843998abd001a264c0cd86cf0da2310c3d4841700c63624285867b0bfa274c5f0873d1392376443182a71a1e2a840838259119218bc02e8225004a00a400080131326247c25384a108ae19ec01d89d30336076c16983c3166a00b44e78767085100b64198058804b003c6a4890b0bc627bc462873505aa380c0e382b5029a18f46af85d0801b) (q (ReplayFast.packedGroup 6 0xb423d84cd099e016403d80711106040c0ec89e30296276401e88a70fce19ec049847300da24b4494877711ae23ec1b4800716560b2417e4093820627640ec89e3028e1f9c0c086850eee16bc1648a510de60c0c0c9818f00fa024c18681b280e31a144ea40599106040c01684cd08f6014c011802709b2137c22081d90416025c02c814b0436229c45689d907961f9c1348b17010201c40ea80430caa031c166890111ba1ddc2af830308a20c943e784530cda0a3c04f8119013a037411b40978cf6274a03dc67b13a501c634289d480b30164038868513a901c60a488a70086124c48080c680b319ec4e9402d8046220c08181d9121a00b2029c8830046040c0ec8497121a19ec4e9402d8cf6274a011c685012e00b43ce867b13a62aec4418103185e2f8441580bd13b200f413480230a0a3524687805d1abe285402983230f4a1e9c03d81c513aa2fd457180590e7a1ccc1e583030d1a09842ce80b1090e37ac03886e7169e026462140719bb2105c1b8839b18da01c2058c18d0fce02e4284871f032e070c1ce80e48133136c24a8b5880e30aec06a405987ce2742011c053005a1e744ec832300f6025c6a48d0f0042008c02c87e700a6026452180b10cf601c204cc02d0f3a2764191807b15b2026202cc31f0f9a28ac0588deb016603844ec832300ae141402e8d5f142a33ec0e288830206105c617825f00aa09cc5b68c4307960c0c5ef80ff00b21b9c4e085fb0e1631b415d8753153a359c42183090199038633989d48167274c1e5830281331a144ea4053924a00b601680df0cf6274a016c07b0fce014c138809913ee09c44ec83230d0a19ec4ea89d300e2282401e80b1114e00b418e405380f61f9c02980b30fce29940c68a2b01c2015444c89d081c31a144ea40b393b219ec4e9803d01d6246a029c8830d0a19ec06289d513a61a2c0298a65031a0384059825e80a7274c4ec8323007a03ac237847101de274c08181d901620a644a080b901c221ac029839d07ca0f8443b89b512fe07bc0a3820309922a4a077c3cb060503ae4ec83cb09fd0386515831f06462764532889913a2097204cc4870d0a275203dc8830592276404c87e714ca0e841d587170a0601ea04cc2dd0cf6274c10b868513ee1a3c4ea838d07420eac1d483dd02aa0ed44e8827f1309025e04b83c70132276419182a113b219ec4e982c90605026644181030d0a19ec4ea89d3050a1bcc2bd89d101320b641528952812f025c4ec82a10cf61a3434788a4812f09c434289d5090627da013c6850cf627544e9868b13a209fc02a8027012e082a06dc9d304d2051c0cf40d3825a177407140c58cf609a44e940c184722ab203bc065079e01da05fc065017e01ea052c9d30032029205ac0f901b60882002c0c5000a07aa044c7ed011101fe03f8904808f219c02340af89c214bc4ef407789de02d2039c6a900cb02bc000405f8e662884199400d801a0d444eb837f01de1942006c00d068e017a006c05f074601cc1cf806501de275c00680c101a603bc1d1800d017627442d0807713ae1acc07980c3020a1a3c07040d393b2034c22a891f0209034e00680bb13ae1acc63680c3020a27445b688e7002630bc05e8d5f1a921414687805d142a27642858cfb134a03ac4738013185e02f44ec850b00ba33ec350873d1bd6034c2fd89c1157a1ccc07f8a3117c219cc5fa40eb93a62f7c08680ff082a1ccc28d8abd138219cc2fd8bf50e16189408580ea821b2db44738013185e02f46af8d490a0a343c02e8a1513b2142c67d821717be03fc3998abd138217ec385890b05da03ac0898a9d0ea62db45ef80ff13a630bc4e889fb134a16843a48a1701ce189c2438491062a2d6400b84950a2618940fa854b17e9042e00b85cf022503ae48582ed086e0b8c06d82b501d610cc15b40e1842e275c014876701c21b1438a853d0b42193c0e18773125e229c085847b093e20bc46e88fb0e6e07544e9410b8f321ba44e987290261041634289d481fb18bc06d82b701f303ac15a40f38746017c1a8800d03ba1aca02fc9d700be03be1aa880481db2fd44ea8029185e0a8a009c0f9002503ae0fc800503bd0096002802481cf001412140db800a07da06ac00505fd00ae002802a809f0014027405b800a016a069c0050279033600283208153001408840a7800a1b8a048c00506d9022e002825480d300142444067800a12e2031c8b113bd014620881d4806b277c36887f90a55001607e800513b21fac4eb868f01221e6c57b4009810e01a40774005824625944af896701fa00041e582c9006a0024002800300721f64194877705fa2534239816b06bd00164eb80050cf6274a002c0fd0002048c01a808d0012001404780fd0002046c1f989d10592275c4b0895f0d7e259c1e5873901ce06343bb8b37020a0c0a004c9d70d9e1b444b380fd13760242002c50b01fa000401a808d1a92343c08d8c6d13ae048c36486bf185e0fcc5b688e7017a25dc55e8cfb138217ec55d8dd9082e310c13d83df162a0b241e58d891abe1414136870b1192242c002818d095e034c0668b591706014437382bb0ea62a746b388c5021a18f42e88ac5088a16ac33d8be0800b018c07e8001006a02342828d5f157635240408dd902360fcc5b682c90a16275c09186c90d7e30bc1e58c6d1b1200143bb876b071e) (ReplayFast.packedGroup 6 0x76400180390652012c3ec82fd0eee11cc04287e7113219bc24988dd029611ec21a8239047e006c1f283e1072e0e6c019806913a6269c50b87da8037229c164800f065200041e5803905fa11cc001866f092602744ea804d003a006c0ec800900da03dc138848b0cf623d44e98167026a01ac009866f014100fe2e5822a80770b242e489d10b8a25b201ac0090002008c105401f8a0a0662004c0090cf6274a00cc0c30b66173200bc1fb14720812004c0010012274408a8019003e021c134801713b200ec030823d06ae076401a884d0b62032423d8773103a22d4413803f0fda040201dc0bb0001007e014868513a900664828045120a00244e8800104d2005c4ec86510002021c0ed823d00c60322002c7df00090026004800e802b0d9405f81ee8013004c000826901f600d400a8cfb000227641228013185e005c5b688e7017a02745fa82c10e6603ec6368abd091a09a41e5803d1abe141423d8a39099e37646a48437142a0024687850b138217ec38582c50032362448582cf016a0adc4f7801f1bd500266af8001048a30bc00b8b6d11ce02f404e8bf505821ccc07d8c6d157a123428284cf1a92285421b8dd914722754134803d00f6278c08781470e160b14687850b0de61d4c1b2807d153a359c42182cf016a0adc4f783111bd6044c27086611b1200241d6808a803f02744ea848700021bcc45380fb002609a44ec803d13c6051c03e81ef09c20aac33082d1050e10fa00cc001010e0f2c010801f0e32271406989f2802b017c33d800f13b2005c4e88001001e276401e8269079600ec00789d90a160004687805d19f6027407689d5005230bc571873301f6229c6368abd1382024c37984371bb22f846af82690e7a021c282802100322fd45b68625169e2d043a980790e160b14033800f13b200041e5803d04d2021c010801f10d2219403889c505e20052038c2190042006407d800f13b202744ea8001005a02bc02c40679b12242c16780b5056e27bc1888deb02262a746a484cf058e1104557820080bf000407d801304d211ec01ac1d9016d005e000803d04d20f2c01d4015825a038a007c767001e19ec4e940118a0a05c2007c05f045602744ea80290e7a00d46368d0f086e376461780ed17ea19ec5f08ae30e662af4008822b006a31b404e80ed13aa00a4617867b15c61ccc55e8be100be0004379873d1a1e10dc6ec821517ea003c5b68625002e1f7c03388ad0029019e43181070a0a22b46c488c91abe1c2c48582cf009e02d408982b701e227bc6a48deb099e02a2008cb6f0c4a005c4e8800113aa213c0258deb0132004200ac22b006a31b404e89d50e7a00a4617867b15c62f845fa800f16da189400b80ed0e662af402f80011a1e10dc6ec8d891192005414286a11a9237ac27380fd13de242c2828d5f0e1500561158001013a275401480350ee624bc45380671a92133c00a818112ad019e1158215000202744ea86f303de00d46ec805f1b122324636873d005230bc33d8ae317c22fd40078b6d0c4a005c0768733157a343c2738c6d086e229c6ec809d13aa00a46af85050fda125438589fb16b2242c16780b5056e27bc1888deb0226102407882ef0c4e0c4c38d401590362034327400f845600d4636809d01da27540148c2f0cf62b8c3998abd17c2017c00086f30e7a343c21b88a71bb2032c10a8bf5013e1b14007822b0196035c585400f96b2136c00b88ad1b120fcc4648cf900e23524273800f03de00546af8deb0a0a019a04fcc6d013a03b44ea8029185e1ccc55e807b109e37ac4568010801f139c3a9859b0b86000404e89d5005209a40ee86a11bd603f44f7890b001e1fb419d8a9d0386078c11e80c880e30a1458340118fbe000401482691b120fcc4648cf901fa1d4c4f78011121614146af870a80bf02744ea80290e7a08ac63680cb185e2fd402f867b17c22b8c03d80170d8a136c038826516b1017e1158035013a2754014800104d231b46878c2f01da19ec571873300be2af43ef809f0ea633e42858092806b243c01a409f80220962049cd5f0125027634289d680b701ec02d40998b96009a04bc68513ad025634289d6804f008c013403193a6052445c40058ea60012008c1d906e601e46a481c503461192005c02917e6002c01882d700222d6455f8b6e8127096c282407b98861e02038c4db13e21892036c32913c9019e4a580fc808b15dc4eb403388de2a5a016c883020609a4011844103b2243423d85b1000e009c04288990fce22b402283cb005a269402c868513a900b6441810303b2008c486847b08821f9c0138899010a001c01680670046009c6f580071106040c13481d9121a110423d85b10fce01141e5803d005a14146af8d491a1e22b402e8a150a1610dc6ec8417185e007c04389e302961a145fa80ed0066021c27582f1024100ce5b682c10e6600cc3f3808501ba2cec4e2865911fe22140698493122227ca019cc4300121b9c6368371057600cc1d680d480cf082c10d8149029e031c3ed80430462240407a868511ba09fc02a877704de19ec2d74059807a1f9c08181d9121a13342648269088208cc04d8377108e014c10589e3012a00240a382cd0de60d94359839d075a045c03380ad0605014e119809b0436053c106885501e900b634289d4800f008c0138883115a14f44ec83cb00a6))) (q (q (ReplayFast.packedGroup 5 0x9667d8d0f000614146af801d0a160194122860d142a31b40118c2f13ae00041f98b6d11ce02f40148733157a27042fd80111b12242c184802702262a743a989d700060004032801d07e627440118c2f18da00a403d85a116da0b2404e89a513f627545fa80e7004a121c4e98bdf062a020a014c9d700060004032801d07e62db4160809d17e9009e4eb8003000200ac21b402586a20d4c03286a10f1d008e014809513a90086008890a803b000c4eb89d9001d002e126800b185d005e0078cfa8027275c00180011b12242c21b804e800f27545fa873d0105000e25e8003081e10444618013002e076400384fb13ae0194014802102c6276433d877313a61bcc134802503de11ec03e8081014a034200bc01713ad004e0ec80030822019420786b3000e275c1a98987093e0b94009800713ae01940148041121a0072009c9d5002600bc486867113a5000e00384fb13ae019416e88a7002607640118483000619ec23189d913a611b43b981d50de60d9401282eb02860604052890113c601d2011c9d70d0a2752010c9d701be007633d89d280070b4c27d89d700ca19ec00189d301b61acc01b86f306cd005e34289d4800f001c4ea868513ad001e0328029000e008400e84fb13ae0b7433d853913a601dc13485710de60764028802506ca11ec26484ed019e0f941f080a312a208e406081a701b2005a003c9d701be19ec4e94003881e120c001867b13ad000e0e889d2800300044ec800e8003000434289d480030b2400d868f0d1a00040018009000e008c02b805513a20f04037402380120cf4000800306361e0c4cc8260800f0cf412f400184e2000c004800107960b2404b89d5090e003c453867b13a6001c5198927004e1a34347808f0045009e000867b13a600f413483cb000628cc11580271466229c34680030d1e011c49388650456025c4ea801b000219ec4e9803d04d20f2c00480490b361734275839d061e0ecc56e402793a2125427540238d8a0d6a003c001007a11cc021887f05f9000e004809d13aa000c00d833c8007000c04e89d5114e10dc44181d9001200042bc80070a0a003c67d8001048a31b4081809d01da25dc55e848d0a16343c4e080931abe2fd44ea83cb185e00240c6839b07ce27445b685c9010a0b04011807b03921d4c03c870b004e218c3128bdf005a138402c40278a0a33ec0ec8ac5044e359c4218309009e03a405380e6800f001c16481d909c2121c2c383810076097c0a94007807e008c01a8441000d006e000867b018a274c3458030800f02744ea814f0fce00040138007010a22641188af500a5000e453800f059200041e588830206) (ReplayFast.packedGroup 4 0x2ac1f582bd040e0422006c9d70cf601944eb89d30de61a144ea400b804600244eb8065050a19ec4e940078012008c00e8005058e275c03286b3050a19ec4e940059a1e000c4eb800f19f631b40118c2f0002019400e83f316da239c05e809d17ea0b043998abd00ba37ac2858d891abe001c6ec84370009001e4eb80030002019400e83f316da02740118c2f18da12cc5fa82c113a62f84003400993ae1a146ec89d7000600046c48c6d0046019400e83f316da239c61780bd001225dc55e800b05b62fd4160807b0bfa343c6a4850b09ce007c46480110026044c54e80170ea500264eb80090d0a2752004c025001a00840ec807301220e644eb8003003a0b24004801b0b0d0086032801d0006275c0078cfb048a31b40118c2f00020fcc5b688e7017a02745fa82c10e662af424684371bd637646a4850b1b12357c2828a151a1e23244e080fd0bf60082012c00300ca007416489d7000235241e58025149e0edc0c68026804300844f740279a1e000c032801d13ae00040078cfb07e62db404e8bf5058210dc4e883cb004e000c2828d5f00ca00741228c6d004630bc4eb800107e62db447380bd0e662af42468a150a16016a013c8370efe19ec4e9803d04d20224115402580ca00744eb8003000235241e586eb00fe00944eb8003001d)) (q (ReplayFast.packedGroup 1 0x2c00e800913ae000c00082c9000e2be40c68005058e0194011808d099e0fcc4e883cb001a2abc00a809b001e19ec4eb400f93a600f4134801903fe) (ReplayFast.packedGroup 0 0x1106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a000a040000000080000000000000000100840800004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a000a040000000080000000000000000100840800004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a000a040000000080000000000000000100840800004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 79, 86, 91, 100, 171, 206, 213, 215, 229, 231, 235, 250] 0x40008a000a040000000080000000000000000100840800004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63ac5d8ab)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c72869)) (.fork (leaf 0x13a26c4a81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc8589310)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023f460881)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8569236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c457891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x124898)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1be35c698c7)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x101147) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x122894)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10613f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45582b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc157b2f4)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615266))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xdd5b3364)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846f8a1)) (.fork (leaf 0x16625449883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac668cb)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x105145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744a88d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc31853) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x123896)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea35469895)) (.fork (leaf 0x10c177) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe05b924c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da344668cb)) (.fork (leaf 0x10616d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c629451883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ba354668c5)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xca58d240)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xf21d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba56d236)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c457831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd95ab248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb255d2b8)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x131832))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd1d9c336)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc5588b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc357f23c)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xdf5b724c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3785f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239454869)) (.fork (leaf 0x17a2744681d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xce595242)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x5d03a)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b1360)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb6565234)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd5da4246)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x15222414809)) (.fork (leaf 0x1622b45282d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de39c578a7)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12781e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a2334658c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2f45688d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744a88d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x120890)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c460881)) (.fork (leaf 0x1722a452889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb956b236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646b859)) (.fork (leaf 0x13a2444688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c457891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd85a9248)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c437851) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb155b2b4)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c69897)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10c147) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11e88c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f636c6585b)) (.fork (leaf 0x10f18d) (leaf 0x134838))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12689c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16625c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2544681d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5702e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c63867)) (.fork (leaf 0x1722644a889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc56891) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd4da2246)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43b859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11f88e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da394568a5)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f821) (leaf 0x145683286))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe0dba24c)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3544a855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102145) (leaf 0x13a2540e815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbc5712e0)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12581a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x14227c4d897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd2d9e33a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa34c62895)) (.fork (leaf 0x105177) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5582b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc3d802fe)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x143856))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xdfdb824c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac728e3)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1be3646b8c7)) (.fork (leaf 0x20220430841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x15e29c4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xcf597242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x1762b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1171b1) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdcdb2362)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622a453889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11b806)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x15623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235462855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2c45682d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc758730c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224447889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622bc568ab)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe2dbe24e)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10f1cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224446889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc5a8b3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b45282d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a26c4681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120810)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e460881)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c457831) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd7da8248)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346288d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x104147) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b45588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e80c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f636c6985b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f89d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12681c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x202384688a1)) (.fork (leaf 0x1a625449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63ac6d8cb)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x10c145) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1762bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbdd742e6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c456831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb024a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd45a1246)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea35469855)) (.fork (leaf 0x1021e43b875) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d81b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11f80e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59833) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe05b9370)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16629c51883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1da394668c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa3144a855)) (.fork (leaf 0x1f61ec3985b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744681d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1181d1)) (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbbd702de)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c4568a9) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd9dac248)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1d439863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd259d338)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba35469855)) (.fork (leaf 0x104177) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec578ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc357f2fc)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459833) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xdf5b736c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c728e3)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2744681d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xced96242)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x6604c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdcdb224a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15229c52889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba15426845)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4781f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd5da4346)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x19222424809)) (.fork (leaf 0x17a2c45688d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc758723e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c5b8a7)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe25bd24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba344668cb)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16629451883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a228448889) (leaf 0x114621440))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3746a895)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238460881)) (.fork (leaf 0x1d22a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb9d6c236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2444688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xba16c2a853)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd8daa248)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c436851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa25449815) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb1d5c2b6)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc2d7e23c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c4e821) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xdedb624c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744a81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe618c29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd55a3246)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43b839) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc658523e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe0dba372)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846f8d1)) (.fork (leaf 0x13625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102a03) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x103145) (leaf 0xea1541a815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2844e81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xbcd722e2)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a2344580d) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12589a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc31853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4d88f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x123816)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa34c62855)) (.fork (leaf 0x106a0b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc4581300)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e23c4580f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f891) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xdfdb836e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac738e3)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x122814)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x79072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xdd5b324a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c234466891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023fc60881)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x19623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x124818)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x17a2ec568ab)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e891) (leaf 0x146685508))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xe2dbe37a)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa7e3ec829e88eb04c40fe447394a61a2457e8686844733941118ce6884f109c52e4471862a2af4188446f887e297a15bc2b7056207ca236c8a902ee22ba235ca570276084a234c2070c2a196c30744638fae22a222bc8b1161e22ba22ac5a514a1111e1de843988c210ea21ac463142a295a212c8b9084910ce1cc837f08570d141a381f2884f0cf444a8425917a07f2211c5a914a110263568af90d4d101e55a871887df1f2c1f6c97d12750f8e427885303ed0f3e1cc8a50867b2974448819711290ce619e833903e50f2615d82d086870d0c1a081f287770c6c19081fa87733b8c77942a9855235221d4c2a91a8d0e861548d4487270aa46a1426784ce316a1c7c26718b10dde1338c5686e3099c62a436384ce314a138c27118990d7e1388c4a86b709c4624435784e2311a1a8c271188909ce1398c2e869f09cc616433184e630aa196c27318510bfe1398c2685f7002c60f42ed850e2f22175c287178d0ba61438bc485cf0a1c5e142e384de2e9a13ac275172d0b7e13a8b9484ef09dc5c4428984ee2e1a134cb79051209a45b542d985122d9a14fca4d053d0a2e524828a813f293404f42d187220dfa161c419055f18ac35542ad8bde17c453542ab9ab61f646ae42a99a7a000469f42a7810601ea149ca530d1e2b6c3464279973e2e84049c53101262972139cc23040e3092138cc41188618da136cc31154630ca133cc4f046a3142132c57314b109866078c0d17c62a745f240ef81f22fe2005c00b18122fe412f800b04fe0a1c60480ef17722f245ed800b050e09bc60480ef18162fc45f98be317ca2f5c5e38293176d097e5e68a9b179d03be5fc8baf15262ec2005c2a701de0a1c5e5827f177a09e45d68275173a0994130826704da09c412f800b1de23bbc596400b80162cea12fc25f169109c61388b5284db09b45b0426784ce2dc2130c261170109961398b8e81df0a1c13f826f04ea09dc5ef8be1179e2f245dc8bbb17622ea45cb8b89055209a41328b6916d62d945ac80ef16ad0aa65bc85c116e90a9e143827f04de2fd45fb8be317ca0a445ed8bc917760a4e5d38b9f151a2e82148cbe517c62f3454b8bce85130a245aa81ff16ad0a261328b58850f2efc1188bc084ff09bc13c8baa84df09fc143826f04d209945bd8b7d16ea2da45b58b6516b203ac5ab428784ee2e2a13fc275173109e613c827704e62e3213cc275173509de5c18003170909d65c88203172509ce130826f16fd0986133826116dd099e136826716bd09b6138826d16a109c613882731dde3bb4595427380162ce2138c25f168d09be130826916d90986133826116b9099e1368267169d09b6136826f1dda3bac594426f80162cda136c25f168909a6130826516b5098613382611699099e13382691dd63ba4593426980162cd2133c25f168509961308b4b04ca099c7738ee51645099e0058b3084cb097c59f426184c209947748ee7164909960058b3284c32d0412fca4d1679002e5248b2e8013002456c800a84b7002456b800a84b3002456a800a84a70024569800a847b0024566800a800f002455c800a800b001453d8006846b001453c80068463001453b80068007001453a8006800300045398002840f0004538800284070004537800283ff0004536800283fb293c5258a6683f729345248a6483ef292c5278a6283e729245268a6083e3002c522800883db002c520800883c328e400541bf946e002a0daca33001506ce50c800a8363279400541a193c2002a0cfc911001506763f6800683371fa400341998fce001a0cbc7e5000d061e3f0800682ef1f7c00341758fba001a0b9c7b7000505c63d7800282df1eac001416d8f52000a0b5c7a3001505a63cf800a82cf193400341558c96001a0a9c649000d05463238006829f1914003414d8c86001a0a5c641000d052631f8006827f18f400341398c76001a09ac60b000504ce30280028263156c00341278ab2001a091c553000d04862a88006823f153c003411d8a9a001a08dc54b000d046628b8002821b141c003410b8a0a001a084c501000d041e27f8006820b13f4003410389f6001a080c4f9000d03f627b800681ef130400140f5897e000a078c4bb000503be25c800281d712dc00140e9800e12d400240e7800e12cc00240e5800e12c400240e3800e12bc00240e1800e12b400240df800e12ac00240dd800612a400040cb8006129c00040b78006128c00040b38006128400040b18006127c00040af8012127400540ad892a0022055c479001102a623b8008814f11cc00440a5884a0022051c3bb00110276156800481370aac002409185520012045c2a70009021613c800080fb09cc000407984e2000203bc26f000101d6136800080e709a4004406f84ce0022036c155000901ae0a9800480d30534002406782960012032c11d0001016608c8000809f02cc002404981620012023c0af000900fe0568004807702ac0024039814e001201ac0a3000900ce03c8000806301dc000402f80e60002016c06b000900ae0198000805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x168c572842282fb294c0be8aa102fd110e29682310eb223642af443f94be110c565843e891b123452c40b5846202d232ac44314bd10ee21d8a5e888b111452f46518e66295a327c72f14ad19363988a568c971cb452b4649800e1e9a323c69114a50d561aa8a5c8c8b00043dc464384a627a212cc2591439190600287ee8c7f096c24945a18b4229422cfc59f14a118f6118855e8c77224c52e409f8a92027a13dc00104f518e644a8a5c8c2b081c092435986b229721aec35d14b9183e11a864e80f7080c03d40ed81da2942079c0f314a10bc61788a5a8c1b07fc01b42ef85de296a0abc23502ad10a612984288307060c529460b82fa294a038c00300e105e60bc8a528c1305fc52941818302294a303c2070c1d08361068a56841f083c52b420b8416295a135c00704d508461088a5685f30be452d42f785ee296a179c2f314b518163468a528c071a1c52946018d1e294a2f7c68914a510f621e8a5e8663080c28c42e98eda296213bc009093501460288a5a817b0cc405e8c171832303c606826104ee02f460b8c0d0bce303a13bca51021e2fe45fe8be904ee097e5e680c3179d02f62f782e917f2097c1748bf90c0217bc05e827717d62f44173858f04f20b7c14485af05b22d8c5408b648c030ba45fc85ef14a22f945f480bd04ed097e5f18be904be09da05ecbcd017a2f3a2ffce0109fa380a0bdc17b14a517f606380c503e517e652887770a5e11522fbcc930d723252157c6b1055d17d620485590d6a07f22d7c5af16ed0ba61748c008b33166475d45f18b323ae22f7c2e9180509e613c8ba28b1f163c5d945dd8732296a2e5ce9713b63a622e3cdaf064636c22e2cce50e82339a2e1ce01117e380a2e0ca5b05e2026c17945bd8d8e06f40fe800503f516ee69183331a4116de6798cf519ca339c66c8ab719a116d63958a568b670df454a838685eb0bd452d45b194b60be453f82f48b5b0e0c560837c8aff22ec45b8a6a8987214442a84398872297a257ca57042e08421c5c38b075a0e1a1dac41702ba0fca1b4c65b0cc607da199c79914b10bee1d983b505d7151c2e842e3895e297a148c6350d450a1e097850284ff0da445f8a5c84e713c418942718ce219cc0fb426f83fe130a136c66f0cce07da097c12f0c46294a133c85910ae07da077cdaf066636c2005c26d0b62099c1388275187e09cc17582e3001609bc13f8287183e30346108bcd052203bc5e78bcd181e30345cf8ba1019215fc52840ef974e2eec0778bcf181e16b45d840ef97922edc5e38bdd17e203bc60242e385c62f5c17d826117d90bae17d826105d62fc4603800b184116c62ca8c6884db31f463d85b118d609b463645b184ea30ec1af838f069f16546334275869e16c41748c0704ea0bac5f945b1983a0ba46008bf91836303c54f8c0c85d309d45f78bed052209de1348bd284eb09a41718bd884d30ba42d885b304ea09dc2d782688b6709e45d245b18b1e2ed22d7cb7509e22dca2d4cd2f000e34c22d3cd69000a35aa2d2cd77059235e22cece31121a38ca2cdca5b0b363a344e88e8e8b37294c74684051d1d166675b84531d69165e769825b1da90bb676d80091db90bae1718bdd05da163c13f8bb885c70bac2cb827905c5165e2c78bb684f32e7c13c8a51011e2e822cacc5d14b219d462f42098412295a2c8ca570c6a1e3c399423999ca08e4673458f975e15245d84587899616822c2c4d30d21160631586a889eb29441cd839109ea11522bec9c3137115ce2b184cb098515b62da84548ac3153c2b0856303ed157649e8b0d127d156e4478a5c8ab31a8c09f86a68427084c52b44418882297a2abc57b0aab1e4c2e84553923e24840fb45518d16294a229c9f908a6297a2a7c5d5023a0cde2f081fc866b296c10b8219043a07ec19a833714d1070e0e081c303e515361fa83f914d1152e2d38a508a6f086409681ea8a670514104433794b60fd419b82f88a6308640e0812903d5149e1e383c503e5148648683168a37297444a8b0d112d04762ea811d0ba1145e1dd82f28a2b224452e4513843607ea288c08d01d9143e2ff860114d514364bf897b12f225f40fe85f90bf629aa285ce73130239d2284c8d711b607f2283c3bb062914163608a6a8a07079454481e8845333941148ce689f729643bd84fa8a031d243a18a6a89ff1aac57086a889fb233c46481fc89f7296432985650f26123227cc61d128500f601e8a5a89ef24ac49481f689eb14ac52e44f3993232ba277cce5043e339a272c7d709c722cc57488ac89c32964329876c89bf226452e44dd8c2e183a161c63112d5048e20b82c28237046c09185d689b33a841298ea289af39cc73a8987131207f226ac90908ad134658389f2899b0e04563837c8993374c6f444c19c7a08f471f44b59d8212d225fca2b06f912f61de843a89772b2422144b98e6a295a25bc4170621126624c8eca896b126476444b392f625e453544b18f262962257c445156210ea256c5d715c21762255ca530d16053434444a98ac21462253c61d03f9129620b8312894711440e2844089431b94307449f88a2110224aca0f0929127635986b714d5126676282591d8d125e5658384892b18d4395448d960e1db223bc47714a1120e528877b0aca1682240c62f03ed11ee093814f03f911e63518afd0d4911de2d08aed0b3d) (ReplayFast.packedGroup 6 0xa4431a87c28fbf324c3638c948fbb32ec66147db94ae18a435581530971194652b86290ca2054c35547d1823e07f23a7cce50e9e339a284ce010a12380a0a4c64d029216d23e7c2c7058207ca3e6cc930d7e32523e4c63513b20a443e1c1030d55045e39c87c28227295c39d81168223303c6068111022607ea3e3c60703ed1f0e39f8a6a8f8337e470647bd9a960a146a647bb80c21c1214ec29d04f51ee608380fd0ba51ede0a586aa8f6b109445747b3872a0dfa3d8c5ef021218023d7c9d905211eb672e87ab9cd639e23d4c3b30b6509fe13f81fa8f4f1b442ce84990b760d3c25a82ec8e7b1cf40fe47a587062b141bf47a3998633623d0c19d116111d62a388af08da11d42eb4151927205444a0479f8bb62ba42ea479d8bbe14f42eb479988a210f23c0c40b07e51db627586a7021617523b4ca570c6a151c50785b48e3b29442ef852908a913d638e8a56879f0f3c1cc85df09e91d8e3ba84e08ebb02fc06081f2850b1f441428a5c8eb7296c1fe804d05e1083e1068aa5041d1d6605f80c10e011d5e0fb874704dd045e3168650822b045c08a8a688e9b27d452f8453038a11023a3c6690cca07da3a1c15f03e51d06528850d0a6a134c0bf465d94d612cc4e4893c8cb3197432c81f68cff14ec3a2864a8cef19dc33f89388e6b07cc0e1872e8e6704ac0a1c1430c291cc652880bf01011cbe095872d82b21852395c11f024e175a394c65909b91c9e528852b0bbe1152392c57b14a223ac29585df0ef61152390c61f03f9066649f819912711c7e48d891d03ed1c7629d873d0e3712e457d864c8e2f07cc0e181248a6b25f44bf81fc8a3314d428c409381262942388ca530352012c0be46ed85760304376451194a209042884709849e095c5344707850209ea382c0410182056c306470394be11440e684408947128c52f41d183a2073c0f9408194a2090404080ec8e030f0c1e081f28dff05e4553817a8dfb06940d481fa8def294c120812b02f51bb602181650c191b762ba8330859b0b3416781f28397248c49281f682e7072c09581e282e305c40b9896a8db70c8c52d46d99cae39a21bbce4d1c520dda36ace051c2d1b4e6ee8df68c4737746f845bd9b6a372a2d7cd8b1b3d0d5e6c58da485bf0b7c1ab45a999d634022d3cceb1a0d169665f8cd48b4732fc66d436386c632ba15bc2b71915166e6388c8a8b2f0adc642459598e23212250c4910b5233b2248c48f0b4e335a247c48f0b4a3302247c3630b4632c21b1c2ff0b2a326a17fc2b706c6321a153c20300260d0c15342b786a20bfc6394037801e00340ff805f056e00da1afc6bf037216f2131c665123a081c31886190941028613180a085471244151428d891e0a32134c26906bd0a261348bfd0512166c60a435184d20d442cb8bfe8b3316bc2cc44d989b2188a368c5af0c451b267388e7e8d8739bc73f46b79ce239f2356ce6f1cf91a967298e628d37394c73046999c420e8234acdff1c251a4e6fe8e128d2337fc708468f9bfa3842346cdd31bd51a2e6ea8de88d1336ac6e046879b5a3702342cdad1b851a0e1558d968553343415446819a1e0aa233ecce319ed19ee6708cf68cf3338c67c4675996e332a330ccb91999002e0058ca6871f002c652435f97fa0d42134c35f04d22f521afcbd117d50bb676682ec869f3b3476840bd817a323a16cc0bd1919002e05e800b192109d616c8c74817b19841a7838f06be02f413a8c3c8cc30b6463c465b85b231da176cecf05d9126676184988b333acc2cc46239d6216622f8ceaf0be116ee75685f089b33a2c26c45af9d1213622c7ce870b1d1676742858e87533a0c1d443a19c5e0e821c9ce2d0725130671584c10b3a38da260c4c11c850aae6ac82aa86e3355c1b8435b9aaa0d6a1abcd5106ad0aa668f82a8865b347419642e79a360b9a16fcd1705bd16a666985a7997a169665685a3992e1656641836385fe31ba1a8cc1305110bfe2cd859506c60d4461a8c1105fd16562ca8c608b372fec2cbcbd117cd09e65b2827887732d8c13c42ed87720bb42cb8ed885db0bb477043b98772166c2cb8ed68b370bb476f44d989b23a7c2cd8e9489b31364754458f8b1e3a742cd8e928b1f136475343a987523a6c2cd8e908753136475243a18742167471d43a18982391a1c9c3930b3a38e21c9c4c11c890dde1bb859d1c690dde2608e4085570ddc1c982ab1acd0e4e2d38d7486ef16946c1437186e20ddc1558d6486ef169c6b943718b4a36021adc35b06e20aac6b143718b4e35c21adc5a51afd0d5e1ab835b055635821adc5a71add0d5e2d28d7c85530aa41ab85bb1a590d5e2d48d3a865b0ea419685bb1a550cb62d48d3885cf0e8417385bb1a510b9e2d48d3685bf0e4c16f85bb1a4d0b7e2d48d3485b30b641bb80bd18720d6a16cc59518c90a26144837106ae0cb461b42898b2a318a13cc2e70b1e09e416f828905b216ba26dc4db00a229422c2ce270736389219ac21b0669141645d88b70a0a1092092c20702c6050409245198406147c28c45818d6216022b9c39909e9124e52986b50b09096e52989c30c461a3a125c25b0496124a287c1ff0ae5137610384dc8a1b25e44bd850f0a19157e11e88d3122912a610184a8888f111c52f449b8d7e06e46078c0d0bda179c2de811114a1002620a80090762121c24d417f94a2))) (q (ReplayFast.packedGroup 6 0x1a6e52d854d106119fe4a68a57096614d44a9867e8b0b161435243a187421a921adc3a10d350b9e173835a85b30b6465047bd817a328a352c8490d490dc64248e5e85570dc43de82ab1b311e161b88d9488cf0dc46c943939c3e0e4a124ca1508ce295a122c24514a609243c28a50883311c420c48f792e625bc4ee87d9061923be07088ee91c7154c47c47d3802a23da322c7d30c891b5606586d4907f032c47143b994b21e4c1dc40b981c220fa02fc0b900bd241e2b2878b0bc617523b1c76314b11cce37385250db90efe0ac8732854f003415342b187820ac20a1c3bf028509a61348a5685170a14145459b8942166a411c82314ad240e3ff87fd03ed240652f8527087923fe70e839291fb214c2a1845691f307dc136862f0dc2158a47bc701100d23d626d82f091e7214452f48ef8a6a187c49d48ed94a6132c40d45638c32181a267c563099e0bc22b1c4ed0ac523a60cd81fc91c702dc42787d70da91ede30f89391276266c0aa87b691c31f543e481fc87131f0c3f281fc84cb0ecc1c440c38186099452848df8b0a1a6a42bc2ff10ae13cc3f68c7e86df0dbc2e18a5c806b00d401c81e690973824260c84b1c321302107c4b30ab9013e4c78e748093083c52b4047808e013c0f3403b807601240f348dd94a2115456d854a8ff31ad43fc48db8de21bbc0fb48d982aa07f21b7ce0106de380a46bc2851279191638f87bf0c891b562a987c50c890dde36a837691ab294c0c18a830301234e31089c3127100fe0f1803f03d1233e52b8ccf0b8a230e66c8cee821f29445f2810e8f5b21243d645138432144a45fc61d1271226635886290d55225e52f8461038a10fa24aca57101e052423a4341892a295a158c34105020ac440345b799ea16dc6678cd8912b14d44b9428985121d3c0fe418582560612449ca5b05ea2aec17948919c1a39e470e8e6b0726223e4248e5c911b294c0af8880911714ac0fe414382c6050a444c12f126d0a161428a5a910f1e442da488580c612da441c97515f225ba049c7770a5e1682047c08f0125220652983fd10e91066188831508321f644b5487992762bd44a0487787760be243ac04d02f5145e52d82b50a2d21ce3eb864490d7295c1088a910419218e095824103c521863ea88ac906f194c30043c989120f220decc93192a06e40de81fa866f177c19b406b83c601ac0f3481b94a618844e185ee8e07297c40d83c70e06149a40dca5f08a2195422281c906851c0e1a18702821f09841a8810f17f11fce19c87b28f4f296c1778ac305ed1a6622883548b9702ec528826505d1137e52e84df0c75165e2e58e6d0d9220dc3d343b98aca0ba21b1c3b918fe29443f98be50b2e13cc40983628cb7172c3d345998b9616622c2c5850d310dde40d858506ed0ea62e583a88983161426044a18772196a16fc7bd05bd0d6e3de835a84f30ee413c84a11a0d0dc63de83708d071ef434142d987720b6213ac3b904e90ade13c83b9056d02f61dc80bc89230ee413c849090bf09e41dc859690bb09e41dc84a11a01215e1dc827906c50bfe1dc827905fd0d461dc827906a109861dc827904c1123e1dc8279091e336a33ac00b0ce9198600586608da3172c36844d98b9613622c7c5cb0b1d16762e5859c8d4b206c352469b90361a6a1c9c58507250e862c28e230741212e40d8e4e9093206c72848478ad615bc0fb4845828a1852016c17b005a0602337c1470421158e2b1866f04dd210e2778cf2908326ec4df8a6a907f038c275854e8927294c24984d30d6a20fa0b8c6ef0de21e3c31a817103ee1d1c07a82908c8f294c323883f95ea154241eca510732010c076483b99ca08dc67342b985720af40f945e78a7e22b22b4cc0f0bce303212fcbcd179e097c2b48a50907304bc31081ea906f142c73c483594a6132c3c185ee900739cc4018e74906709e41dc82ff09e617da418c2f3105f0c7418f8a68905b0eec14c8316898f139c263826e9057021c10d81ea8a23294402683a30a2120a66cd8dbd1b7e209e2e38da31b0a363a412cdb91b76171c6c285ae9047192c58185b484d31e44378826885830e1c3d282c10eb920862458a5f144e296240fc77b011a294240bc7d90a410e3e3e2893880170ee41c7881f18fe207440b800a903f0b64005481d8fda31aa40dce49125a392a1dccc31025e30ca13cc81b04f2136c1dc481b94a6296c1dc805304f11ef63de8a5a8b0b161452d4819874a294240bc275017915de2bb85410661205620883f2902717dc63640578c521afc355403d80ae00f430648039332265c0fe410f981e043c606419b900625ca0bac19b02ea22aa02fc05f0083010430648118206042c2e9480f8bae04042e847a1830e1e82406c5e30bca29aa29dc5df0a76176a26fcae509bd202e2ef853b0bad015601e80550c19202620983f2895315042544807853609ea1d2c807074a296a403c8fd14b92016022860c9007061c4b548018bd617a453547fb8a8e1cda194c32903f51fe635881fc8fef399c73b428999ca1d2c67342698a8216d2130c26904c20a223fac0890df91d163a286488fe70ee402882788fe336e43f7cd8f1b451b3e64986cf19291fb664981ad19291fae08585508fcf109427184570faa1f9a3f4c42509c51f9e29e81fc8fcb18ac4b981550d551f8e45e853d115d1f8672c8e668f87) (q (ReplayFast.packedGroup 6 0xed420a88150eb6297c53683a511d6163443f82f9142a0cd421581e90c2a112c31b885703761aaa536ca5f14de0cec5364a6f94be10f42288a6d867a2904445412387d20f7c48b8a59147617942f18a23143e268c25989410aba1f2c19b814d0245015e02b8899030128ee0bf89f314761152533c30307012996029854a942b296c4cb83a5130728541c3485794b60fdc20a88571305028e1fb8415014525c6080859e82ef05dc4b84a1b90a60f8c27b82070c6225ac14e81f2860f296c022860d060e0bd24edc547141e011a2ddc5bb0969028e52d80a31307244417c40a3814a244453480a3070d215e20a882e8d171f5c492433f867e286c34546c994361b222cbca1b06e2260c2cb48439086276c42b42a9867e286c1544a639436165a1b1c9db10860d8a419c84313b620ca32dca1b0cb516f619f85bc84f3276c42182788d1b0cfc34644c9867e132215bc9db056d12464ed88430921217e4ed885e90bb276c421885c85ff276c17f426193b60982279c84309e5123e42189db091d19d642186748017210c0058cb71999126650d8498896b286c25a4a61867e373a52ac8431969293e4218cb2949b0cfc6e8406f94ae0874534806f03760844525c6370d5529264da82e8948f0f941ef83e907d60f9c4ec88150c6a245c4de444594be1114559843c948b1e4c49ac4ed1269290e1bf8a99070d2906315897f137928fe01b842a8e7b1cec39e4a3d8a5e1ddc52d8565066e108c2fc89f314770e941784a39941e249201bc045018e00da51bc04500b928d62fe837c8eb7296c1cc875a946713bc667406d94a604b446a806d03d128c64e58762945f001c5344a2d89d61b1c4c443ed8f960fb2444c12f12762c744444a2999e232ec2d24a2592b2182a43aca5b12b2270c43a8a52845f08bc53445a78b4e0b9a510c12f0285287655f82ee94373af45088ebe867f371419f8dc510aa371a19fca5d067e371a330c843196a198250cccdf0b6d08de11b823303f5210e65481c719551bce52b8cd119ba210a0e3ca590de6071c52b494b9cce38244a54a1787320e1250ac30305f1101620289fc9127012c19088929417012c28b4a07911e39aa500c9f305e127f64be89408e8705843a149f98b520b7a09ac13503ed27ce26d805314a527b6311837693d725f443c49e9943e288c53549e7997613bc66188c293cb0904415419d8faa220c0ce84e293c70ecc05d8380870b0ecc05d838493c30d241be49df882e0ad41864429885229a24eec417058a0c321a8c9db17f215a417f410f93b60d4408749db979a030c5e749d7998a33644c249d1874a11524e7c4671b4d27363ea888301ce038c29a49cb8dca1b9c0fb422d877608b441749c994ba156c58b863a86a315a41a849c7962626e24e2c9d9122e26e24e0c6710c0d26f64b88b0f12e526de0b181650855267e0b0815f0855266e30e855c8ed3295c3cd87689333297c1de8896932f152c22a88dd00a609140bd4911871a24424c9c2e719de34124a5c4c11cb11ef6097817a865b18d44bb42e78f7a0b9a154c7bd0cf2337c1548cf30d063424344832d0992119c3478da711be36f43568dd11296196a16fc7bd05bd263e3de832c8d031ef4340498d8f7a0aa24acc95914b5262e19182f2931319ac3c986a68d9339941b88e6b0d92196c2858e7880bb031c02e860c8feb296450f880c86bb0d741ac82830fe91eb6224844d035518fe226863e87bb051c1ee468b9b1e36a441486851ba21a2c6f2868f1bf2237c70686ad11fe1eb432d48299b5220a24c3c9210ac51f7667985b70b8a1f724b7c3ff0ab921ee43d8b1b12dd1f6e52b87db15d6194236bcc930dae32524c2c4ef19dd260e72a8e5891b31ec446c860090ff113c31f487b90fe21ec49b496f90fe21ec49c43ff87fe296a4b6c96b163625b2194c79b0c6a1cda077cdaf1b6203bc194477d8ee21df4535488b911629724b2c00503f9257e21289130a7e115a48ac5430ba1109e52e84270a56244a445c88b084d23e627688f89173297445c89148fef14d43ea8974894b0eec252421d843a085c53446b19cb21fda30dc61b0e761ac4307495d883e018c186495b8c66181a4acc4051386294a2fdca5110922b6c393455f8bf6157a3decd13048a344205ec7bd017a255c64440bd817a32824abcc93192a2ab463f495586761eca2f9c937163624e22f6c78f14b1078e2f685f303f901ce0f1807303c912562a384948dd7151c4074297852e09ea25ec6df0dd21bac52b8a5f08c20cec24484bc9037294c3ba881a80bf058402f494d8aea15e40fb48e580c60ecc18641ab8356069c53440b58a460cc2023c8a9162a22aa01dc8e505920dfa01ac03b008e00d405a494b9bca39e46fc8e6b1c1a252647f888e928b31b42cd8a53193a327c3f68c7f0b2918e631c890f8736296a3c0c2b3121d0fde1fb87808373294c09681b9030124d613686a292671e442b285d6926327643fc86570d5d24be52986b10c3a1802493c909121a0e02492c63513b225aa491c78d0bc6176a48fc50d02fd24563e584de922710940fe87d5116524461cb8a68921f0e441c348499092294247cc79b0521212629585df0a9520c6672823319cd19f64fe82588cf319f433c8ce519ce33746688ab7199d1236246848b14bd06ce49c81b312791a9622989f5112d097e5fc825f04c1) (ReplayFast.packedGroup 6 0x1be16e817c805b01bc52f8099038a19ac07c8793005902661f483e507be0f9c1da866b13b2295c5238635141e1e3c3e185b50a7e14d2016c3eb07ce0f941f483df14be01bc016817b03d20264215830682f7297c1a483eb07ce0f941f483df102a245c1da802d13b205ea04cc12b01320cd20f4c24505d105ee19d88b9148205ea07cc3eb07ce0f941f483df102a245c037802d13b2290407c884d06fa24341d987690962111405c879d08a607f44d180a881f327641f583e707ca0fa41ef8815122e0ed4520866b00de297c171843501f2071452b8635124a1e3c2da853f11c103e61f383e50b1a10f4229802d0f260fac1f383e507d20f7c40a891713b203e41d984be82ef217c125406f94b21dac0374135884a14ac28d406f94be04d41a48417005a0f9c52c866b07ca071c2c683df07d20fac4ec8815122e290410983eb07ce0f941f483df102a04d40e3858d005a297c52c841700de29643b38a5f026a0fac1f383e507d20f7c40a8417005a29640e3858d03d227fc501813514be10b41f583e707ca0fa41ef8815122e071c01689d914b61d6c183842b02560cd431b81f5013226f40f28245011e05da037c43f00de114c39181e880df0f9452f8135038e296420b843f089e112c3c983eb07ce0f941f483df102a245c20a83f7005a296433581c713b2296c3ad8857060e02bc11d842b1446287c3b0806f066a061431b89f3123e26f2109ca57160a291c50787c912be109429a890d0a56146c102c3a511d60e020f4c9d9122e29041a4866b038e22e40bdca5b060e10ac19a8637026e1aac3518103014e07f41d2823110ed04d60168a5902f60f941f381c70876297c1ef83e907d6276440a8917026905ee4ec83eb07ce0f941f483df102a245c0e3843d08a600b452c858d096203e41d98a2b06f904d642684351482213c1be89cd076604d207cc799042e0e941bf402d81f200b20b9c637025e185207cca2714b102662298a030caa07d40f4402d8132297c1a48373005a0f7c1f483eb14b205cc33583b9136626bc122877b099e20fc0fb82070c6210ac07c860682e7148c2a186dc81f300943de40ad944e296204cca59144e29641f383e505c6297c21a89d907ae245c20b8a410cd600b41f483eb015a24942f6829d11c214fc1a081c5040a02640bd40ad87ca0fac1f383e907ee0b8c52f843514ae05ec52f83e707ca295c222844f05c6116c0e284170cd60f5c0568917005a0fa41f589d90f2603fc07c80fb077209143bf87731446268c0b984b3047a0874534821304d606ec52542518ca216440cd87d10b69092e2798813108506066cd8d911b4620920bdca5f07ce0f942228453038a1634171843507ae105c335802d0186288c50f89a30772245c05489d90f26085c520877302f625e44bd84b311e22414125879882f71dec12283df07d20fac1f389d90aba04bc0c0817b14b61d6c4c18a2d13e60e9442481fc84970cdc12588a70bad092e19b857f14d6138c482889b0f3a07f210bc8eb109a1e620e9c217042505ce2ae897312ea04bc31b87d90c2a152a08cc523095100b60168a5881531f2c4fe40a7948201ce45c888a80db1f1428a402d960e00b201fc6bf0d8e07f2016ca5913b20fac1f280c3038e297c1f3802d08a61954501843d068a104448b837313fe0f7c1f4803f017617f409586150c6e26f4036808f02e6079403982430152215a036c0ad038e0f7c1f483eb07ce296c17c8177048a1dec12581e900da02a4116403f93b20f9406181c714be0f9c01684530caa10f42088917086a29041a4819d066e1e4c01f852b071207f201fc3eb07d20f7c06181c7005a114c50183e707ca297c21e834906e6195421a841113b2245c520819d066e296c3ad82f105f2028c01282450ef610ac036812b007e0eea051ca3b14b5026619a85fc805b29640e383e507ce297c0168349087a113c20b866b07d60fa40618411122e10ec053811907be2764426884f086a29044e68135018a02ec0638a4314360e940e9808f0a5e14ac12881fd0006026405141d3922e27344ec8a41038e0f7c1f58a5b01860cdc07f80fb148a265c31b863503a6084a09ac1190f260cdc44d81fd0a7a1e742ed88a109da04d44b5489b817213ac45285da8a9709ec2fe423799ca08dc673402d94b2105c01681c707ca0f9c2958411122e163457283df07d6276445c8a410a96222a3ccc8b91482222c29bc337071302e4275829595d2176a128ca13160a27341c4409994ae08ec12882170a6e07ac09585fd04f60a7414a896b03f618dc04c82128a9719ac0618793066e28b427589890bea04240be80d90ec205fa19ac12b0c29014e19b8454805b0fa452f83df07ce00b40958053074a23ac17c82f1004a10ac181838680a7030c20b8052837308c41dd417794b228ec511850c8247015c2a580fd02121a9a02bc10102161a9a029ca590f2619ac1f383e5038e0fa43ad8a5b07be0fac4ec881502461dec48b8a6d145a1784532817c805b0fa43ad8a5b14b2030c01682450cd61e4c091402d87d21d6c52d8a5914be071c06183e507be0fac1f389d9076a20543358793122e048c3bb877b005a05ec0c0802500a628b419a8a570c6a0a4402b86ab09da06e40dd88db0f8a05dc1d2887f05f2215c1dd844b007d05de4cb884911360cdc29a81768b1b297c19d8798866b)))) (q (q (ReplayFast.packedGroup 6 0x17b4112831b007e366c2798cc51bda3954154409394a2024c2fc8107014d29ce47888409307296c159898294e328ac52c4989884a14d44c481fc814f280c053453781c614da537c1fd000a144a168c33b05a1244650188b884f309e4173409381262942128ca5913b2245c12845e78dbe2442128c66b14ae1e3c3e487af132e18d45078a5104a2179c37788db0a7e14ac42380eb0c961d84093842294db151c507880b0bae203c29a89bd12ea18b4532c7d5066d260e19d83911305292e6f68df894931f942c84a478a7a18f22a7c979096615fc478851a852b0cdc14a854e90c3283c39e842510c129163478df911be383447f85319cca3954285853094770a740234a2989e6168a2a5c0e50a95286e52d82b306760e443c083030bd9285619d8780939b13b435147fd8ffa20fa4cbca0f0fae24a449249898faa1f2c320482394ae283c2a3879b0c6a208a4c2c945149d25ae6dd8a609287363c44842ef85722012052c0a505dd247e27585da893713cc24d8c94904b303c606882502210eae52d804d0756100c2bb49118eee23a658082e884a3295c335878f0c6a0942467c4f5022607f224dcc6d0936294a2d4c5a905bd229600281e28e43060c0978938882b2f8c5288c6d14a62fe42b4884284531c842ae422394b60acc1118229044a1d9a113c98514ad08966728ce7044e08941dd41a7834e105244dc3711cd516a62f885a887db1b841f6459f9b0e296c6cd85c70b3d084e10985a09123368c424488b8ca213bc67746e389e61b8a119c23302ad126e27988430936324a257ca57049e12ba2cbce0d1bc223fc6fa83a11096165a43fcd09131d21de73989811ce911fe23f83970485215e3808896899f296c02684ce8fe3327452745778fe20bc2144c7df05110d7e1af8c948a4b14942bb48499b722982412c23503c51fc617e82ee8fd70ab429a47d18b2a13ca3dec1c9039a07ca371ccc5055115de371857682331bc408c47ab960226e2105caaf0415199e6de868f149a237c6f286ad1bf2199a3ccc10f128a293c52b8c6d04ea02f452a8cc9199e33743ee8cfb1a1107960f28aa103cd0cfe67d833e8ed713cc6624767922217b2391cbf90ad2123a19fc2f5067d17c627985a4896b194467784f3107606f21d4c3a90be212d2363cd911b451afe6dc8a611bc106060c08a608d171f0c2f3403f992632540de8231007d194666286508ccf224432d4651999e233c66c8a288c4f37d442542f59a0a0b9a03fc4f3198a336203dc07f00f5012e52d804b06420bd22f6c5ed14b5184652d82b3122220bc17b46078fb20c52121c24310fd17d607c8a608bdb0be454182f68bcf1f9447445318d5a223c3d5865a897f39cc4c08e7481a7104420b80d2882b08fc30543ed8c66158a1f4c6110c4e27021f3c53d08ad092e12383ab10fd034e52c8a2b097e092c0e280d2849729643358a570f1e092c3d740d381a6009452883df07d20f9c2f3431d83ee09a62a1873281af171c6c240d394b2009452880c1152a12fc1ef83e907ce16c4069875b099e0c0c52984db01ae16cc215841514a6029452d87930cd60f7c1f389d910360c74298887f043a0eec0f381eb0462114c097802d122e0fb2125ca57141e18d43b4826909da1bbc12545e794b616c41cc83030701178622d85bd889619522d5c61f1285167e2d785bc8b23283c47089248a97037c212853d09a9133e52d839905e113363e5894281a7034c06882f0897f297c5138a5889630e04266863888d318c423444a98216167a012c0250aca2962216ca2714b10fde26983af8bc205fa1c4ca530cae270c4974025804a289c52c4369921a24242d9402d855e07f427585f4804b00b452980250ef62962125c1f709ee1a2a11dc7d509c5009652f8025038e07145248a5714b21e3a09bc33702fd00961f383e50712297c0168a5307be0fa44ec8411004a0d244278853087a0da422989c3122e02a409f849303fa04da012c3af08220f9c1f2858d005a0f7c1f489d9004a18d45298657141e270c49784930496257c295853f121a0fdc1d2820511ea0bc42f680d9047605fa20cc8bd0bcd02663788098875f0f9c1f2838914be0f7c1f48a5708320d2426183af074a260a1d7c9d9005a213c529885306d2297c1f383e514ae0d2422289c3122e04fc22980a9075e14ac0fe8492875f2764016884f14a6214c1b48a5f07ce0f9452b8349088a270c48b813f08a602a41c483df07d20ebc09b81fc8833295c2088024826f296c1a483cf1305009601683e707ca16344ec842d005a0f9c1f2838907be0fa41f58a53074a23d432b8a5f13b2270c24989170bde04bc52d83a505f20bc44c18303040a009421586150c6e04dc20c89bc885b10b4295824a885b00b41f383e50b1a27641fb424b94a6195c4e1892f0926245c0fe87d5049510661dd82310a690fde52986571386124c1fb424b94be07f429a88b9049625d21fbc9170a3604fc21243af875e294a09fca5312fe18744de813f05250ebe26987eb0b550e265158a58860f294c35a84d30aa1092e21a823d88a619520dcc1b9083108ee093864a842f07f429a814d0ab905de63f81768427041c22a402d805a29620f4c3af071a0e02016ca27005905ee28a87c5108d03e66cd8a5b1b0e171c3f8402d805a159452c402d805a296205ac6670c5e261a04cc5450169) (q (ReplayFast.packedGroup 6 0x2f8c087859b0096107c63f85950da6332433c848b14a623a452c83d1144e296c1598681028a289c7558a5b076628546eb8e150b8e103420d8a511b0e170c740878f19f612640bd80c30bce32ec3b38cc31bda39544438cdf0b6e13cc43f88a508ce0bd43438d8f099220a434786e111be37e470688ff111e298c72c84c11c1237d46f088491b36368a0bdccfb14b60ecc50a8e1505661f4c6f680b51d56375c52d85c7081a106c6c385c31d021d9c72a888709e6331466f85b710fe119c34384c90d1e237c45282f51b1e20a43708df91c1a23fc4478a631cb213047048df51bc221246cd8da2828b295c230843902f605141b985ed06420c6c289417b94b60ecc15981e907020e5c52b8461081a106c10e83d910d502d63c78a030a5e02d40bd85e691d328ac52c48b185ea119c6c785979b4e36f4346868f0b2d0f5613d83d505c518966078115181916f622c85bc8c27248437786130c4a27023b3ca5b056611fc11c882f0ecd165e6d186e1109237e42cb48a59976330c2d1888a912737ec7064887992606ec64a485d997612444fc8a33032921662288896900f22f4458423988b2112c21f414594ae17f40a2886a845b08b4115882e813315ac04c422f99ca339c11c822e86bf0d7c64947fb929639da2d6c42b0b591f4e52d839b0f320812353c4eb0d4d1f3e53385ec8f330c0c2f642159d56298c10a8e588d030d14403464583fa109431e435d94ba0e8c1ae417191d605c21f4c92b0dca0fa2065c0b701961912155c68105551cd64c682aa8d071a043414499931a1a0a1a7c499069d1a36526868c8e5329346f346e1949a379216cc2d914a902f605e8a548dab342c4c746d3993e293a051c0a314a1179e2f38a5887ef0fdc52845e18bc2297a364c89314b5198607288ee8c6702dc36a460780221f4a292c8590a490fb648e83ec88ff100c23f457791d2296205ac6e10169157e478855e892f1bbc48e86330e51103e4eb8650867f13043698e088613295c37885450f1e0d0217ec4eb0ba90b9e319825085bf0bf418185b285bb02fc0608a950eba1f3c215827b06120b02088cc0f181a229408842db941e292215ec33b072a1e9212fc79111d1094652b8547110d08de50786330ff504ce4de81330ab9012e48b8a590096289c52f40f9857a03e2112c791101d025652981590ded01ee062809500f5085653b84c082b7056c0ac81f2832b217416f419385660e6450b81919596278a07cc15b146d029e3bf87730965024e31689888097296c529804b009a029c0c58195031e296433589d9048205f446a895902561eac4e3848b05921c141cc842b0bda0c0c160404b94b2294411289d90cd6122c51589b912b2260c053840f084206440c58193032a063c0258225107e296c52c8a510566366c5158263108e024a025c5651bae366c52d85c71b0e31b413a80bd0cc229545f1810f128a293c66486791976330c50c86810d061a242648a5312b20acc0258a271d56122c5158a510b863a0411b822301f225640be850b0566171c6cd8e1514a23994740878f05b6097c18d82dd070e0e0472a821481f333444f38d0b131e119c6d38dbd149a379434886c914c203e41738cfb1a0908de6368275017a198452a810f128a293c664867914321a04341895902fa142c1598e651d02295c66787990f1e0b6c66c898f04be0c6c16e8467046e39546778e15070e0cec6f68dd7067d08965288a590aca366c24b8d9b044a094470a8be3021e25145278cbb1986142c52d85c7014e103c21082c918da09d405e8a55199229440c58195031e361c52c8e650b86198452989d91d020e446eb8a2709163aac03782db14ae088c6f68e5519f60aa224bca5b14a60b242f68321044a0c6c11b830304a238545f1810f128a293c65d8cc30a16171c6368275017a29546648d8714b239942e186611d02289c755848b070e0cec6f68dd719f639541544039841200e410842db8f1e28e412f860680df0b6c037425f921a0ecc536425194562962112c2c914a229641128a2b14b108962b2809282e30e6c24b82048127385452c8a271d5629442858a5b0b8e029c0c88193031e361c73285c314a6276474080930bda0c8418d830302e208942458381070e395424582158676375c6f68345006631b413a80bd14aa2f8c0878945149e33245298661038a144c67d82a9198a105451b80fb0e6a10c410a41718eee19ac52b878f0dbe0ba2049c39b0722024a053ca59014e289c52f40a7922e296c0538a5914560e6470a8a271d56122c529804d0cd6361c2e18c6d04ea02f452a866113b23a042e385770566286c4ac89e31bda375c3d58e5504be29043c989451b36293c67d8cc90cf22634341868909921a3c46f853111fe38346fc8de5149a36f46d38467131e34243798a19141e1f242a381710652330c4308cba814f29641288917014d09465138a5e814f294452c856513b23a046368a5904a233ec5388a270916294c50d8be3021e25145278eab014e32ec2778cc304ea02f452a8cc91b0e09d405e866114b6171c5138eab091638547408e5512211b267558e151496378470688ff07421b2453cc4c114ef382453acded1be924466eb850b1cca170c6cd8ded0551029e50d8dd71c2a296c15985c70a16361c13a80bd0cc229546648c7f17c6043c2ca8a511cca170c48880930736) (ReplayFast.packedGroup 6 0x21e4534897912f614d400385eb13d111ae2298938845b0524326872b03f9034650784970a8e1e4402384630fb225344728547101e283c3f18948810f034452d4035810e00d2068ca2b058a1bb40d780d10f2506be244807d078e2242068ccd114ae13bc515819317f2098425080bd001619ec37684890b8e33ec0e28e55058a170c6f68e15144e0a1448a83b51bae31ac4898cc90de621fc15589c301a20d1c1a28717025e361c233868709921a3c46f84c081a3105c51582c50912270c0c983b514ae289c0e285e10dda0e64125828505c616cc3d2834f086a117c48683ad018602fc48b8879130213e449c884f10a604bc30b81f70cb21c5c03a827d035e18840978a5701ea03c42e8811d0baa152429a810b000615442898245107220ac06881fb08d506be2638535046214f44a18047123e1294417822d027606ba27cc7e30186295c14284f91272000c407812f0c42185c2a485430e2e000413e81f70cb2144c26380f109ce17540858551048a20e441580d108d607ea260cbf904c2244c72a85c31d56142c48b893914061a944f38e6505ea1ab46c788290dc237e470688ff111e39ac73c84d905da16ec2c78e771cce39642608e091bea1c7c6f041af835e055a235c46b049e1a6a4a4c535133611d24a2c14b02ce192a3f5c97912f61faa4a1c4f100c61742490c2450ef603b248fc7d9062524561a9834b087919be30e89368137295c230866e8117022c04d85209187330c46182f4876b0ff41da424b87f2092a489c59b0fe217da488c617127123be3c882ea8e4b29442b8877b0e4a0fdc29a48e9876628d2458c4df117e1092376c0610dd922463ae843289f3244c29a84f89117122c5138a5e910f33bc36a470f8aee1c3c38d486b92b2245c3d542e794ae283c173414588ce05121ecc0e10c3e0f623e9c5650bcd1c6e38d8a568f9f36f434647c793f2171442e4799947a29423b9ca53048222021afc74f10760d7a3b3c025081e29423adc39914851d1e42385e68e47151c457471f9b36171c44846c5884a1b142bf41bb837609aa332c7930cca1d1c4a689148e330a4446d453781c214da1c9ce0907251aee3b984548d0302ec13246518f26273231fc22104d51896502867c8b7b1e146d345b7849a18fa2cbc19f0ba10a463c7866909da0a4225ac7470f8d126e0af8334891f282421a817a88371ca43468a4481a707dc38f86191271012e069804a882b1f14439440f94b60aec3ad43d98dbe1cf438c434f88a627d421e419b8c6a066a176c34f05d90eae3ea896c86c7055449b42dd981e078c60642b98d761af4535422380ae247a10ac58d159e05ea0f4c3d707a210ea057cacf087902961598264809702bc0f4848b0096296c52c8a27014a030415c41e994b228ac52d80af0732122c20a8a52814b0f645298a5b015e01341cc80a514b228ac70a8a270b86012c740848b03d20b743ac8cfb1caa107c52b84390676375c6f68cd118da2fe4130859b1b0e296c13a80bd0016294c63f85950836171c11186d30cf6366c66486f309321a2443f84c908ce1a3c6d388df1b7a1b846fc8e0d11fe223c10a8de11092368c6c782f5081e13cc443876685bb294c2458a5b015e0e6452c8a2b082907a6025841f09360f6452c80af144e28ac2e1804b1d02122c70a8a5314b60e640268e551bda07a46eb85c71b0e31b413a80bd00162fe4130859b18fe16543698cc90cf2105467d84991b361a24264868f11be1d6420d83ab014a178416e87670c4a2f944438363198a337c2db848f10fe222c23382f51b1e20a46d186e1109237e46f08e0d1292085224dc04b083e126a24fc7050865126e6c38c6d04ea02f400583d917f209842cd8c7f0b2a1b4c6648679199e33743ee868314a6296c057839914b2289c7558a2b1c2a170c0258e8109160b745f2849b0ca21b54233849f0eb233ec2c68d9b05ea37b46eb85c71b1e1a1c2cb449f9456105652d82b30f9d0b7652d847f04821e441cc856508360acc2f68303070203543ac82dd0bce16f4095822d03d510363bb83b887b329645158a5b032602ba052ca5b080202921eac2610b2905166d380b59b7a1b82057c0af016a071452b40b58096107c52c8a27145638546368be3021e166c6c38a5b0b863a042458275017a002c5298c7f0b2a1b4c664867907aa31b413a80bd00162f8c087859b18fe16543698cc90cf229645288a27160228ac057848b14a63a043c78e15038e361c52d82b303d2375c0a287770b961f4c05a41458b8e366c75585c3197607146618cfb199e37b466f85b719b2126443f81450d12119c17a8d8f0b2d0f5620a8cc51b36337c2db85c703d21a0c3448dd707b229442b2878f0bcd0ae60e68701039a072415c81f308560f521ecceab114a1b5467d8ded11610a2619d8391148508be215843882f70cec24f4145911612d467784f3000a0a22057c04b07a2294c245817b03d2375c6c38c6d04ea02f40058be3021e166c025841f18fe16543698cc90cf2051420a8cc519be16dc3418a5b0b8e29446cd8689099229645138eab1c2a103420d85c31d0211fc3b38ded1caa02bc443868f045e1c8c46f8cef0daa119c6d38dbd0dc237e470688ff111e298c72c84c11c1237d46f088491b46363c67d82f4872f250c6f041e994b60acc50a83910f3105ee5158a58828b31b413a80bd0016))) (q (ReplayFast.packedGroup 6 0x1dc43b2824f120a12ca127c83f12fe25e44be857f11fa115c0fb853d049d074e12d85ef0f62136c3d383bb12fa08c410b4173824a26dc52d86ed08560d143de8417058a26bc4d589a30286288c50f89b302c6197c52b82f914ae105c37682c5136e0d1451189a3135e287c3de842b0ee21d840e98905141e12cc12881730ab90be63c882f9094a241441f8477098e236c12f44a581a2295a0a1c55d025e050c30a8637137911de52b8a0f0a6a19fc20c42f9840e20fc4a641d381a2295a092c2c51116270c2d9890d02c60b8c21a87e314b60e641bf80c30dda0ed432f8079136626bc23b81c5069e20fc0f084c7024a0b144458a5b0326105c4d78163138616cc48682e308ee034432f839906fe030c4d981c5069e10d43f181e1098e20fc2f083b1075a092c03c875f0ec2203c2a4854303ee0be426e863703a504963d8812f0c2e04940fb85430aa111de20b82c51116270c2d9890d02c6034452b41e18a6a24fc05484a682c70b1444589c30692197c52d83b503c2295c222845308ee26bc4458349058a296c0f083990b660eb452b844505c61184227845308be07142f0843510a6213c03c81630a92229c17c81d30c6e26ac4b6416391160b141cc837f018616cc1d6890d0dda064c20b89c30cbe01e42a8820702c604940fb83f3025e26cc50f8a230a9a24fc26380070a6a13b425985eb0bb111de528877b0aca06cc4d7839a88ab20d40fb439b81520e6c30e897f127d0e6e528856508da07f426585fb07c6219c48842f9905e153417c41e1935e151c3c882c51116296c1da834905c610d442789c30cbe07840c983b3148629444f0839b0ef615942e584a511b60d3c265817f095611dc2df846d10da143c02341e18f220b144458a5b076a0d24171843510a6213c4e1865f00f21304528877b0aca12941a781e10f9621b443384550e4e0cdc30e84d283c329442b2877b0a8e21e449c88bf0c2e07dc265817f0c8e11b42f185e50362061c4c8804703c2287c53545518b6610cc4868a3b0eb9143e0c3887889a7236449f44c18a8e222c1718435058a0e6437685b306fe243406180bf008e23bc14e81f3040e07dc276446d94a21dec09b44658baa04743f540358a2600d40fd44278a26140a1dfc5d915e2174a1a6c3ad08e101e603c8a2714bd0d2e02d8310849f131c0fe41d3849e074a004c46504ae002218ec221105d0a361f1831c851707241df4249892e02640fb41b389a605fc085864682eb1d04286852b11b9022e325864f160a295a027c04f1ce5021e16287a880f305d41a5834900f2021c52885650ef60fdc5138285082e0b141a389b7138611b4244841702ea26dc4e18347058a0d2c1a48079011605d42a38349010e294408c8791091226dc4e182c50aca1dec1fb8a27050a0ef432f8809094a296c1da82d5084e154c124890d121611c444284f100c2176c2158143025e096c0d9893d127206c44ff880c8493151c4a1834d0491022e045892d0a4e0344030890d0519022e20b89c3058a0fcc48b8a5b01a20b54290808b051511b652b81c508da24b41de84310a4e018410d890d051911b60e28489082e270c162828507e6245c4588453087e10d415087e7084a2ba4456881705aa296a10dc2a1084a018452b82c508ae152429e804903fa262410c821b000a1b6c0fd803d06ea12da150c61d12fe24f2146c08b13ba0a2e14f828b051a0a82213c1ff099610ac51085ee869b202c1d9847084930a8c43c855d08a6187421f81fd049211b2151c7a103fa187446c4175891205d2065ca510aca1dec065428f8a8e10943ea8a0f1169032e065865903ee132c28785b902fd05d60438a5102ea23ac2b2877b07ee289c142884d12120a3c52b81c50e4a0a8c49688790e9a10d43f3861d138624f2151c28513860b8c48a834f086a19bc213428f9212213452888eb0aca1dec1fb85470232115c24b8a0f084a118c30e81f70996120c4e1887a82eb0a8c0438a5709820ef41628489078e01f4474892d082e270c52885650ef60fdc142817507ee2944142890d051d05d61a6878b0f2e05d452885fb117a14f447d88f108ae12cc434887882eb14d443c893d0e9a187421a81fd13121f9c0ba887110d215b21a6ca510aca1dec1fb879d0a6a21e449e874d0c2e187421a87e707c621c443484cb09050a8e0438489098224b41de82c5078e01f44748417138629442b2877b07ee0a141518a0f0a8e1e442b2880b1266011c29a87d5127a187419b42a3921a0a3e0458387069a0e941458727051e14d4151893d053e187429086db1311130624482c5010e29442b2877b07ee289c14289c305c61544513848905c60b144e1808714a215943bd83f7050a1e4450984a5069e13045218387121a202c29a8547126e24cc023861d14c9154652b81c5069e10d42608387121a154458d897f12fa24e43f383370c2e13e41f14551850a245c43c44f9899605fa260c3f714a20a141d287270a6a245c43c44a5838e15da235c1c705d108b63dc88110c09021e0438a2b058a12245138285082e296c12586ed035e270c116833b068a0d244db842b07e6072448b82d501a21484045828b051e0a8c14f83db02861954097846a845b064c1cc8a0f0a8e1e4414285b30f4a24341d883ad0186011c40785d712861f5448f831f094a071c0e2822c894b245c21e834f0896) (q (ReplayFast.packedGroup 6 0x273a37bca2b14b11bbe1c0890d13b51aee0e386e908711a1e1fe86868d2b295c1a0853f141e18d43ed87c303fa14d43ea89768d0f0ad440a467f85760a7a33bc3c7085519be19d8489086d19b631089c3033108362a485470419196e41681fa8c9f2764157464d80120ed452944639bc237ec34a88df0d5a118c32d420b8416082231cc489058a18e2057ca5f015e1102323ca530cb217ba322c78f09c118e619d83308c5b108c30bc9f314b505de08781768c2320cc4218a528c1b18e414282f08c17039c07282dc8acf13bc3a78a568263159c48484ac824304c409083be8c0b07dc27687568c03296c15a8a0085b30b6464980bd04ea31b46358aab1929092e1258a528093005402441638566058a0d9c1b314a5129e2538a508bb31d1c52c43d981d20f6212fc0c304bd00c60188a50881b103452c43b5856a0ed22dbc3fd10d50e9e1d385b682f705ec52f4215842a297a2e9ca2b14b108e611c8a5e89a3216452f44bb94be12ec21d42cb89a2297a12dc90d04b50b1e16387ba80bf0b2c02f409990a60262134c85304d109fe13f8e008ba3244c4c245cb89120aec14445bf8046007c0de45a78cae15f22c9c04d0ded07965288a53012a1cc40f940318bc61aea017c02f006207922c4c53503fa1f54441456d8dfe294a2aac1c708a627bc21e44db89b6297221ac1c7086a27c421d455180ca1d722a7c2350bfd0a4e30e8292882b27ec4ff8a6a82ef05dc20a4317862a2a1c18b454d938607822a1ca5f0f7a16321aac28506a9086610c81a502ad09fe701836f04fd121e24383b1070d146607380e313b21fda287c4ed0af21552279c15d14a5136e140835489a70b1420b88e4898f1f4c52c44c1872a0e12255c9c314a6013452d430f883e018c187895c894f1d7441e81f2894b294c3bd86530925120e5298653125d11de4458a5888db295c08b86df0e35118e73c8e6b111e23fc53a8e0e886f114c4fb8444883719b452c441598fe294c63585f70fa10b0e49589d905850a5e46288cd14d509f613e8296864b2424231401b94b60ff400c801b14150876192821c87f31e243ca857e831709042898035025a140a0c4c18b03120c32187cabf061d0fd666186f319be1f721c1c90d12120e0a1cfc04d0c15069e0d38a528737395420d4331872a1a02195c6e706610c464a88e64838714640fe404994ae070c2898048832b33440ca42e9873e2062170c9090e4506f60de8a530bed09e608784a119121fc42ca84f3114a32ec24882791466169a152c90d07661e72151c83102210a7e3a183fd07e509761d28a42810f1224043425b8fb20c32127c42b11d1092e3d881e084931f1433b423d9212025a11dc7cb13d5086e4e189170195074e264868e82eb11f412541738c2e247449c4163873210ac340415584ba09da04bc80f08e9012604b80488287144c195821c827f1d741bf41258d9e1b5c0fe41198eea188430040cb8c3a25fc2ae40a394de0a1a050c91b082900260048a2714bd00265158008813f283c20c40798fb22392004ca270012027c1e380a1069226dc21b8431085624b4528877b0aca0fdc4e181ff027e018452d82c500f20f8450f8a23028605fc26d88f506e61832050c009125a0ef404f83c7078a0b14445807911d2028408c8a510ef615941fb83bd125a222c4d983e1143e26ac4d18a23107e028c2ef850d0249028e0bf80a30996164c2918175026607da050ca5b14a21dec2b283f71116295c5078497014208f429a80ca8287018416284170bbe14340f0855d161a187410d8989121a0c8c188413f941e09243e287d705421fa2092c1e10aba1d3430e843501a104660508a510ef615941fb8a1f1356268c5118133073621a40ba40d1884a08ec0fe40cb94a2046424b87910aca26cc4d5883f14da26f40fb80cb0c5a132c23640a194a21dec2b283f707c6132c0bf85df0a6a028443c886d10ce120a050c87110d2120a04fc009078e0f14445875d14b60b14376843280bb24142594009824a222c52d81631366287c4d789ab14460b144e18a510ef615941fb83b50cbe03440e2858d02e60d144db83470286105c16289b707e60fd41fc8347068a07142c685e1138629443bd856507ee0ed432f81ff00c2074c004813f107e1094151890d13be12dc3ec831b06420c8c17084e3053e144c4c4805d086a0a9402482310142027a0a1c42b0e2e081c0a1812f04b617bc0aa84cb084a20fc0fb85430a46146c2c4897d0a9e05ac3224173838a1634171834f088e10d445c813f03fa093c3f340d1858a270c528877b0aca0fdc1da865f14ae1e44235858d02e626dc0e9842b02860344482847681a30b1420b80d082e729442b2877b14ae1e44235858d07ee0d3c45888b90f8a05cc26588db05d10f3e52b88db04a108f61e7823d0fc50be63e288d28547115c47e853d03ee14d40994009838a294403c86a508c200240a388b9095e05cc26d8610849f0f3c11ec90d070d074e16289b70132151c3c889c30aca1dec1da865f03fe01840e9890d13be1f6431981f70dde0ba20e9c1ff03a6187430b842503ee22bc3e28435047a22c20e9c5ef0aba136c151805d101505ce52885650ef612ac236412594b61bb41cc82c511160ed40b1865f00f204941a289b7068e10ac3de8207135e26ac4d1814302e61c5c097812903a6288c50f89b30cbe) (ReplayFast.packedGroup 6 0x1fce05f87f28e8f043c3a38c6c91bb17dc1ea85f090eb31fc43a48d98dc2366c6d146d3907a296a133c57f04b1077e52e82670a35043e08787f10da6255c2ca40ed83b2077c07648cb88a627dc22048c7942211844ba48bf92fe14d445ac4250a5a1b12458c45b08be20ba266c1fd0a6a1332457ca2913260bd4456c4ef10f522a65fc856910bd229e3f8881d04c122962f8881d0b49201e29e88068d8b2974501863a8cd3018c35146518ef6138215cc8bb05721b12299c1cf0a65161e3348650865f211c3bd858682330464529414382860cbc289421d90fe1f720a1c21d0285224641c86f29113096446588c703f9220e2ca85f08c1f1d2c307487b999e17c243cc8b70afe1404365860e84c309843f886d312ae0f5243ac4f319121b4c3a38c6d07a921b62638d8690d7166c3b58c6d0bed174633a85d08bd7184441c86790de617aa3b2c69f0ec90ade27982b68dc336fc37047299b7e1ca2346cdbf0d191e166de87288d0b1e1434248658f0a36a2233c4670d0921862338da88dab33c436a42f599e20bd216cc2d9198d20fe16c8cc880170b6400540bd817a331a41cc0bd1991184605e800a8b4718442d145a58c2216922cdc6111989043e087859a8943043c250426184c2166a39dc73b10c105de0bb8a5e86cf24341b3460594622962024c94d0c09006600c8048836706cc528468185661a0219ac15f0669192e1d9864a8ee3289c52f46f7944e296221cc43914bd15062a086f10db907060e087708143213c05045d18cf217422f5c87f0e6917462f5873489f7295c66884ef0cf513ce13084a0898f13cc52c8cfb093213ec0058839107e19e46638cbb144e29643c88a5f0dbe131c5f2810f094217444c28c6b0e8e1d8c37b848b018615e42ba82b3086608cc4cb88e289f7296405e8275094231b4130810f17f22f9427d8a5f1456064a3d0ca5719a213bc3d043298a8e283c194483f99a2295c00584ef0cf520e60058cc90cf120d6275893089e713cc67d84988fcb0bec1c044f38fca002c41a8679198e32ec277867b19a213cc41f87e5001620d433c8cc709de19ec6688cbb19920b1c3a38985021e20e45f244f389e6043c5f2885994b2210e3c884c6907f1f9400588350cf2331c277867b19a232ec250810f17ca20e63cd84c68fcb02f416c82750fca31fa41acccf14ae002c33d86790b8a32ec66344f3894202f40058c6b0ba2332433c8cfb0931124600484f2832b12440ca483381fa25c2418c39905760e023e3c08d08a2072443141958f8e0652416c2bb08650fa61f481f68ac7158c30c894f127d08964a6822483db07b425944e5909e1392415c55b13920ba41c34829850a103a40cca5f10a22834165481794060e3a408c547121222a2404c4ed0f261e7a27aca570dbe1e4427a480590ca297a2d7c96b1b3616ba340c3990d01134e2698a5c8fff297426987bc8fcb0b1c635476d8fca1db40fe457d922e15f2321c9790c850d9e2a388aa86c30d9c1b081aa8fef0aec24483f2866b0f1c19a46af902213ac35740f781ee03d4204474b8e96087c52b47e98e0208ba10bc53d042d1f8e52f8461111607140bd47db87a21f6a3eecd9b0d0a1a2406b84668fb70f4c18645cf8b9a173c351453394ae118429947d3825a140a269c3a309b50c9e193821c896f0e6415989e28123134c16283b300c6024425b45c194b601341fe8399057617023a3cc7f0bee1ea22f5c3f510fd11be2f5863c88731104568846e82ef074421c402b82ee1692014c02b0051153e2a7827e85171d1c700423387860a2a0d2c1a5025a08ca3e8c395027d1a163428d9b1b4d1eee31783ce8757283c1d5853e8b2b043c2ca43d98eee14bc50183d88b5b03e42d6474f94a611fc3a7466788ce1a246d384c90ccd1ee6507853e844f089c17a47a999121fc23d3c1c5038e1da2093c399027d047e08f812709590e3e48d838e8eab289c52f475194b21e442bb41678c3e059c3aa8751108224fa21ac79b0a8e10d23d0ccdd19e5186e314861a85d71e6c175402980520c323cbc91713b225ca35ec62b13aa1af435745e98a4e0ed2196c9d90659149629283ed120507b60f685e90fd516c64ac88750b62019403e81f285fb14d43f582fc87cf10941f381fc8f1712ac4ac878b14b50d964448879128225642b642979c02380c1b28a2f052d1e565138a5e847b1e442a3823c8a7f07f439e853f0e6d052652b87910a8e05223c5ca1d0ec11e2631586508977297c23084ba845f08bc52f433994b60acc1c8833905021c1c3c083010bd91dc60a0872e8ecb14dc350c6a10d3a14d44de465b8d421a744de434b8776107c1a5865a8e4f14ac39344218566296a13bc45f084209da141c31b05051d864ac84ab05e1136e52e808d08a2136a38fc5e5120a175a1cdc5c71b7a3854755871f07351d7e4a08af712790e6e6f6839a8ce31e4c29b43ed8ce20fb23abc8a71142175a3a7c1ab11a91d1e14b8e028e632764520472b81aa2f9232aca1114121952393c5df117a291a343c0e701c603a450780d088d31b94495846880d7303408880c900d5192e4868547126517563ff826e8b270ef4343410d823a175408681fc85070a0c17b44b98b26294a15fc161057e201221ac4b9086a192a392c91711a51c8e27586b508111c5e296863c8a07071428143258a8e283c19246ff9b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c94212853d10de115a076c10314a228ac0808a5719f6066452d82b3144e170c4368d9b0b8e1a2416387ed122e064c5fc83991406361c5f284a109e208e4076849f074a00041e2807d0186229c74087610bda2244054831b10fe20944e7839b1b1e0d5c17f8c6d0d3e1152081ca511456040452b819914b6289c2e18d9b122e064c5fc864d1d0207045288a5719f63aac52d8ded058e171c2858e151b0e2f94250823901da39941d28339114e375c72a825c820329445158a5b0566288c1cc819907da283c0c18101020a040c27381dd0781060e5288a2b0332296c159811319f61b7c2e28a271d56170c6f682c70b8e366c02687ed122e142c0c98bf9073238546c38be509421844202841302b20f0c1e380651caa39941d28e81114e20e40c1854706921cec19441838f4a0e1c10883b1075a09143ba856d030631b420188cb063e375c3714413941e151c3c883ed0dbe245c1cc8a03085603b41c38001078a01f4486828d0ec2276c07a80a90f561cf44b08736880b29440cc8a2b0226070452d819914a228ac1f682c701da000414684ec8227283c2a3879107da1b7c5118a5b0566013448b839909ea1c6c39c8113020a040c27383c1869a0a343eb84e50dde15fc3bc82108227044c5018a5b119e26243e58405131508e61cc842b047208ba076c3990856026a040c08101da215a1a6c9d31376190a198ca530eea18844e186968333066427542a98b7e04420ccc19914a61dd431082a8863f2f941a682fe8553294c4e1869683332944515831f14b629741988e15122e294452d804d0fda142c52e83a31b36171c0c982bd05660b1c5fc80c3017e37b414185e91d02066448b85ff12fe187a0ccc3a50fe2289c72a8dd91cca33ec6c38be509423aac12e8eab1caa33ec52e833b14a2296c02683a31bb2361c5f284a10c22171436f8751048a1dd4636810f10720aa42cd84db03521c543898543104a07940ad82d50b6206621d2cbe5056e0d3630586a086630cec1d18239144e12ea18fc4f50a6a295c3c886df1456245c5288a5b009a29745078547119e1c6c3ea8a15057a243410888ab048a1c340cb836484930cec340423987820f0c04d422188260ef40ea42118dbe097a0f4c97b12f220020eec76f0f0e1ce432441d9858a0cc20eac15d0fed04fe2a9824881370acc09f403981f210aa00cc56514b603ac0f486df14ae118437386e5145600e4297869f0eee13c420f82b3074a245c04d83c107860f4c189830d054a006407e8759093d006652d83230636280c36f8989046a19841dd87c5139607fc00c81f2813703ac0f481c70dbe00e437386e5074a0acc52b8a270a5e1ddc27886bb09860d1c1a2815b0136139c07e89cb0e0a1f5c319822f108a04bc4d088168137071c52b8461087e280c0a382390df611fc25781d503ba0764393809b0a9a095c1a6874e83d31a7c3bb85768073159401c869f14ae1b7c3bb85768073172451580eb08c21ba452e833b038e02bc224844d0d760f4c36f81e9028e13c452d82b30f020e2c18983b106360c7c190882f0e12084401c822103f50d36159882f069917262b285c88b9b14d419645c98d3e1ddc2bb45b994521a6228ac5af1bc10f6664488a68227295c507811281d703ac5138a5e81d71ddc07586e70d3e15ac2bb40eb911603aa1abccd11236295a075c0eb0d9228ac52d869f14ba0f64501852f056614543e2884f0d8a0d5c21281010c960e0406185e68a2b0fb42ec40eb8aca1b2452e8a271d56170c3bb869f0a5e375c5158e151b0e296c7328d9b0b8e03ac1a383491bda145407583490d9229742978a2b14b61ddc0c980fd122e17342e48457084a1cc228acbf909e6142c72a8cfb0aee1b942dc83a5058e145412e8e810cee19322dcce55122e142c27985c714ba289c75585c31bae399407e891d114e0974740864d0a4e07fc4e580a10f8a269445f875e8a2b098463689c30c42205c22ac4ed0c090e9652989c30c42205c22a40eb81d61b2452e8a5b0d3e1ddc515852f05660e943ce89170ec90e9648685b9070e16cc4e8425d912217ac43f866681d7296c15986c914ba1ddc34f852f1456290c12e83a501d615dc37289cb14060f8c3e285148d9315943648a2714bd232e3d681ab08b61102364c88b0d3e296c51582b3142a0a2415289170ec9153648b854c8c3f296c2a785ff0d920c8430f895911ae17b241bc8cb127d1a5e5298697106d24c652f83bd091208ba495cdd901692126424872886ab1d7c22983548d9b1d7415e425d8eb6097222ec56504b9101e20381c501350ede36685fe82ab11741db815490cb16f437045a19b1e219212ec25d0b41247e159843292371dac48d46598ed628a222aca530cb21152366c6cd051503f608080fc91b3289c52f486590ca2362231cdd908c503f607e842290af215c52f432f816602dc197491d94a22f8c2b482b68b53295c66884ef0b511b8605a88270dc1230e27788c29237336434cc4ef13250dee65d88ae8353023434c407186f6385202dc1a900b601c2430cd8f10c112c64f084b08cd313c4334491383ee09c44ad460994b21ba4206435785d20e4428a40699b220d5a033c06900ce1822488c489027d0a0e1418a5a8dd71e44375490380120b1c52946518ca22962388ca5302ba0ff438848e59ce6265473a47f787fa1fda471c5c714b5) (q (ReplayFast.packedGroup 6 0x45c6eb8d9b0192066402e8121058e20845158a2701da296a08bc9a11406245c0548e55018620845158a5b096e2fe42e3804d10da0e646c382c91bda38545118a1f1d5612840bb83390506243441282b70fe220e4379887f08ce366c4e787cf0d1e237c29888ff1c1a37e43c285f506ae0bfc63686210f2611942ae4081812a00ec4108051145601743f68be50242066467d8075058e268452d84b717f2171c02683991b0e37b470a8a271d56170c50184a1122e142c74082bd1bae39540548d9b01020326732873104ba0b74055c2b70fe102564108a2b00ba066403a803b143e288c4d0801914b612dc1cc82c9122e065c08b8791017e030c108897905f609143ba875f0aba0e1c142812f068a17b40ad8323035a235201dca5b00a2066452e833b1042048402e82c7144e01d41ca803b1caa00641648a2b13c6030c2d9890d11de0ec45fc8ded1c2a3aac1c589a11446287c6ec8cfb17ca128448b850b0fda3a04436804d0b8e04040bb80831cca366c34484c91b0e0a0c0ac8d870b8e013472a8dd914ba128428587ed0c42025415b87f104ba3804701836f000e23341b688c503e2094c4bc865d0e1229a41aa8285047e032405585ec82b331b408788390de6097443f8e011c06273c46480b5104a118c17f83570be902ae18e826a812b303c606860b01921fac1aa407594560174163805102d6289c2e18a0302c606640908be50942245c74088211602287c5118019035e375c52d8399009a0acc0c98095017e045c4ec87ab0b6e15f43c582f318da0a1408781a7050a395452d8ded0b8e01341cc8d871c2a0b1c7558cfb122e142c0ac815b08560b0403a807d05be0ec42228d9b04ba399423083dd130202ac1b2823f0361069e0d381d9068a07920ecca5b056639546f685c7009a361c70a8eab19f6245c28585b305be0ec41808d9b04ba39943ac846107ba11144c080ab06ca06c6126882e822f030c507821111de1dbc482857f096629ac08b867c812b2084028819914b601740268b01058e247c4ec85b70afa02520d7c05103322084580805d058e05ac5138121122e0e5419d82bd017e296c02682b3020227643d585b70afa1e2c179828106a607440ad8441034e22c20b5ca2b14b606bc06185c70566017402680510332048452e816b17f238541638a23072a37640b18cfb17ca12842858e8110422c0450f8a27067200640808eab121a0ec44778ded1caa05dc7328d871b36001c12e80f384c231b44e189c4800f3804701828b06da001c14b882f01e505de19d82b10eb205da0d7c05d0a222972041c08314b905ae19d84c10841048648b819914ae1b7c507816b1406288c3c885470e361cfc39c81210592149452d8193032e030c10887790e160fbc46786eb120a2104107412194ae151c3c8805114460fb40cc80a102c62534245801902420bec52d8399056628ac1c0419787320fb40cc848b0f22006437787e50fae25320c8c191070905ae52b86df0a8e1e440b580c30e1d05ae02e8a5d0a22296a0b1c9171376274c3d5412194ae02ec06182110ef20c7a085c52f0eee280c0cc89cb03ee15dc30c8333080d03ce20082f281db08cc0e2823881131324348408381121eb40cb405d94560664245808303320064501891714a6270c32f81190eea18843d88199143e288c52d81930196092c2ae84250a7a06c44bd88010e2e0efc0b5805c8107066424580510332297419d83950f4a33ec635827501762fe41308a530eea08442168e551d56288c6ec8e150a16197c4e181190c421ec47408a1f010603b4529877504221f8c52b40ed9cca296c6c385c71bda366c12e40838bfe1b2c1db405180a212240cc405180a207640048a5312060b1452d840f033228ac0d74051833229741ca81d902c603b400c83c5078e0cec366875d07060144163852703a20a9c2a4855680a3058c0ec83c5078e1d7452e839506760e0c00c86cd14a618843ba892d01da296c376852703a2080c04182a70a920efc4e1835512fa25fc19b81e301e6014430186470216216c29a812109a9076652d864d14b60ed40cc8a5b14a618840768a5d0cde0cec4e183990be60a140d44163833207640b18a5a83b329740cc833b03b1058e481864d078e058a1b0c61303ed03b652b86df0ed1006600c80ec86bb0a14069435586aa24fa18cc2d306310ce64458a2b1429040e00584fa809f013c47282ad020508a650180a90a6a08a2198c7cb0ab506b60d6834c863b0c741dd41838d9e1b5c0c1419b93b2066a195c55305f1067e0cf84b280b70eec02d81fa863f11b42cb85da849333642cd82a90ed5077651287208397339c3a58ce48383072c40c4199944e297a0cbc36106b9060e4b281bc822729740e483430ffd03b60768330811329740d587ad0dfa02241b5835881db03b40e28a5b14a2295c3c884f5122e03b40e3811314ba092451582bd142a030c108890d1446283c2a3876f0ef21bac2eb87eb119e1c6c3ea873f115623040cb88410ebd044e52b8a2b0225041629c851d0655040e7398e75009e200c4ca88008203100c1d340ed866213ac5288a2b020233ec0cc8a5b144e3aac2e18ded10da366c2e386890fda245c285819317f238545018d8717ca128408180ed07860f1c72a8e65074a3a04453889104ba21fc6eb89cf142a0e6c4868d8f06ae0c7c636821b0a9a) (ReplayFast.packedGroup 6 0xccc46f87c111fe281c361815905da050c25f82388827242c53541a7939e1fbc4248197034e237c6ec86ad0b8611521fbca510f060fda0d3c6bf0826069c226448394a6270c149446d9c2a29e444d446594562962149ca530ff20a4c0fe44499cee1122209cded0825118e5158a588433236c10c445b94b60acc52885fb054a116a102ca5d01ca039c15282050269117607280e7054a04d422dc90f070d113646f844c83b31ab40ec444d8d5a11321cbcd87072d095e65d825700b911563e0844d82b223fc1768a070472050a11fc0e301d208fa080c00d02010f6643a84f307b1112673d858e82ab39e40aa42399cf208e221cce5b1ccd10b672c86d887533a041d441599d02056220ece810b31065e3e7819688271a340cb44078992065a202c7cf0d1d100e346868e88031f3c34843ed8d1a1a421eec76b14310f0e2d78728876f11745284257876e095a19ac6df0669026e1cc809a86bf0edc1af4327864e297a18ec31d14a507060e08a5e8267236c09943c18f1e296215bc2b704dd0efe3358a58805722940154117801e045a069c41d01a50ede055886a874f0ecc50a43a58e86164a036ca5d140601b20eece7903b90e6e1de864c8633131427485d480e7294c3bd8493090601ca09ac13514b9086610c81f685370ecc159828f1486107c031860705360c62084c10909510c9642683248107020c1f143838f8a1b12192c4c3064a27821bdc595054e31b21b8c56514a10dbe6cd886486db13c412d42eb89da0baa1b5c60d0c750d96529878306c902ae055825283f71c440fd43658cc623b21b1ca2714bd0d7e1bd87ed00b9086631784dc827704ec10c42cb94be282448c89f510a20b2a1aac0b511c50cce05a88e280a333445f18bf900a20cca19cc05119b10cd650786350f1e14fa199ccd9044d0cbe224845b08710c9e38084ba834f29d40d34219825a0862192c0c5018e1c020a6c14d06c50bbe52e88bd05dd0c7e4058894863b31b40288cbb04ad0c06484879c85df14ac2ad42b98aca1d4201cc23300710ade5f18bf904ee2292153ca510aca1dec1fb41838f1a1d1202eccbb18d6043c6618a5300ba0bfc0c142978c6a1e6c41a428f856603e41274183932620ec65d88af1326159c0c1415b817a056a0c0cde10b520602145c53d095909460e381c504a109b613688f884cf31fc133426f97c609bc528427797c622a45284135826a07f2138c09f0a6909be5fc8569005509ae44388ad0da907064fa81c084cf294c63585f711050796280826683bb07940ee425f9caa06a20d7ce5b035d095e12b825f0b72204c02e425f8d32095a12ec2bb05a1095e6678cd914ae264c1af88ae84a712843a3424d907e1bca125c2850f1507665038e8103b108fe484884d051d08e6740859c84230e643d2420f9cf2163a105c85b064907c66cd814483bb163c0ee41e5897e153c3fd41dd82aa07720f1cdd70d7d07760a182ec8157098440e80aa83b3056473c82ed0b3a050a0d4ce59035106c61b886b6835f0dc473641ad911e1ada0d4c88f1cd9069e6fd8e0e832f37e434941778c2219ea0b5c6750cf5056e30886788017002c33c41599d561b420aaceab09b1050e75585ba826713dc4894121917e297208bc00d05dd042e45b82b88203004c3f940ed944e296206cc64514b1035612b827681a712140aa40cf83522972064c327028502565158a5881070cbc52840818416295a03ac53314ad017602885a280b7072419a4051821e166a01dc96712d2138a00cc7770dca0ee2003ca2b00ea01440cc805d00b600ec52d819310862fe427980070b8e0b1c6c38cfb1c2a289c75585c31406245c2858e811042268400c8ded0106066452d82b31042006403a89a913422c0402e805b0076064c00382c7009a289c501891706760ce41c582bd020224341d880bf01b605dc04080010f8a07440ad88d311960772040c2691406245c04089cb051a034c2b18987026621f443789531165020e6eb8e550152366c04a8bf90aca098463680cb0105025612e80ed1cc9020e3c982948103280c48b80a901661e4c398856080eb296c4368d8700a2066402d8cfb03262fe4279800704d2028413880f3107200ec42186f310fe119c2b285c71c2a289c75585c31d02208400c8ded00ea375c264868f1b36273c05a8df91c1a23fc1d08531021609bc2c5880880eb01440cc8a5b10420174003803b009a0e6451382bd01b601d44ac89c30f1615b43d382810aa2245203ac269014209c44e2405b94b600ec003877714ae1b7c12f82b3032d001e52d805d00a2245c52e839503320cec50f8a231042006451587a50176030c01d80d5058e289c3bb821114ae01d44d082c90b66243404083b11bda0e2c72a8bf909e6036c06c80cf19f638547558dd90a163a042e3810102ee020c7328d9b1b0e09741418e011c060dbc003836d00b6094c53487090c7d02065fc826118da18843c9846506a901d6028819910420174163803b0032296c0cc8a5d1456208467d833b072a1e9405d8bf909e62c0407987770422058c5138a571caa38547558a23143e37642858e810b8e0ce40bb890d1bda39944838d9b051609746c3403b80a200ec5138eab0b86280c02e82c700ea06640908cfb17ca128448b850b0fda3a044108a2b1342006470a8ded14b6361c2e384b717f202540408e550152))) (q (ReplayFast.packedGroup 6 0x1446f682151cca366c5f184a1197602f43d0815b09de33445fc8a510ad202ac3d1888705561f7452d85c7028238542858e55034e361a09bca2714b1042e3c984c080a301445158a5880a3297402882cb14b1014652c888b1b0e2f8c2508031197602f43d0815b0d06042c0bb8467026e375c52d85c703a2014405a8d9b139d01460188ded076629742e18a571bae13bc6688cbb17c60144635810f0f4633ec4c941d194b600c409b8d871bda171c5f184a1197602f43d0815b0d0605dc2338a5d0b8638546eb850b0b4202243e08199109637d435f8d9b0fdd014652b81c51c2a014452d80f900ea0cf473282330fd1066670a88ff074203fa0bbccfb10fd042e09b8a591b0e222c6eb8be3094200c465d80bd0f42056c3418a5709de3344528856917f202ac3d1888708ce29742e181410b42022452d85c71c2a142c6f68d9b0f821fbc47f86bf0215050665d8be314a215a45fc80ab0f4613bc67d8992821737d41d0810a826f289c52c405194b201445138a5e80a329645158a57038a014452c866b13b2245c52d8a510676289c44587e306e20e9c0bd87811422243428c879309261db2085c84b01ff06c40ac82ed028608e472a81a880a32964515805111162962028ca5b0062385452e85c314ae375c2778be3094232ec05e87a119a2094c3d1888702b60aac6c384670b8e142c72a8051144e2962028ccfb132621841b7840111be37b43e088ff035a05641768143047206a44258df50d7e366c3f7403188ca29640cc8a5110b229644458cfb17c6128452d8031074e2fe452885690156224443f85eb1bda0cec52c85c719a2295c70a850b144e366c3ee80ff13b2014207fcc6b0672361c34c8e55034e399423084a281d70284146405194b2287c02887ed19f62f8c2508a5b00620e9c5fc8a510ad202ac448887f0bd6385419d878106e237b43ee8d9b144e142c48685c714ae3954075803114b2295c51387e281d7399407580ff122e288c5f18a5106a231b431089c30f26071424984c105fa2c3c25440ff86ae069c6c340fb8b420cf2028ca5914b600c4028888b074d014667d8a5914a219ac48b8d8717c61284129889110fe159444587931b36273c0288dd906aa17ac2338ded0a6e182470a80fb00622964528866b1116295c0e28609042903ee73287310bfe0cf2028ca5b00620e4452b82b314b229442b287770cd60ee4373833b11161e043c982a50dca366c6f681c50c12171c67d8e1517c6128412985eb112221fc48b8a591b0e119c52885650f2614dc26b888b0ad239541fb822918da25644d080510142069c0248e650c2e02bc1a982f080eb004c06285ac8063294442c8a59111600c2029c1f1067900c652c813707662944029856f03fe296c1598a5714ba0d94018825502ee243c0b88a4301f60d1421581d102820824218872e8063297409b83b317c612840858cfb14b2014c6c3849914a215bc33981ff14b60acc2e38a270b86375c70a825313b222443c4887f08ce00c44878171148603fc07d842b1bda01d4732833d016a366c4e7403194a22974297877704261094018428f94a213141d7417794ba0a3c58a803082cf29442b7867313b21e4c2768789052904de5f184a1021633ec52c8a5d00a6361c24c8bf914a215a4055889110fe119c2b78a5b0b8e289c2e18dd71c2a39542858a0306ca05dc3f68137162a00c443387251bda31b40e9835111be0d5c2d087c111fe06b40ac82ed028608e40d4884b1bea1afc6cd87ee826f014c528836514b205dc3f68a5d1406142c72a8be30942042c67d8d8709322fe42b480ab112221fc233856f14b6171c51385c31bae38543bb88b91bda074c46f813718da0d441ab85a10f8223fc0d6815905da050c11c81a9109637d435f8d9b0fdd00c652e8a03122e288c528852f0eee17e4109871d00620cc419b85e5045214d40b38625108104de52884cb043604da147c9171446294452e852f0eee17e4109871d0062146c2f28229117621020bbca5d1406245c5118a510ade19cc3bb89d907721e4c4048789143e14dc2ef83370bc61fac22183ef140a1bd4444410990660424354412187062972085ccd114ae13bc0bb405394b2222c52c805304c503f605a8e650679014e07e84c914b229741f18a5704aa280c48b83b314b60acc528852f04d20714146805302420004050890f02e2129414789a1148603ec0a0838f041204bc218872c81fb296452e826307c619ac48b8a510a5e1ddc51185650f260a3450f81210f8a03f4362810b0811048652e8a0301421f144d086c5024216ac21244c994b2297413484f714a215943bb866b0f260ee4131853713960f8c05087c513420fa219ece5501120cf21f4c1210ebd01b605081f680a729442b28a5d0a5e1ddc501806d07d2014a198ca5d14060cc2260c9d914a2245c5208519052912ee73281d8893f296c1c8849e87ef0fdc22a44a9918e20da19ec8df0679127e15988f48927177c145448580d2145222aca030a99113648b822887db170c1f6433d8f8223fc0ec405394a20cf4029444394a229742978917045229cc52e8a03122e07f411487cb108223442ad42af8b022b84157441387ee294410d89171406270c310866d0a9a157419b853d0bf61c9c2218979095a23c447d87530825076672a850b03b10b0e16183e282171b04085433383a6) (q (ReplayFast.packedGroup 6 0xf542fb83dd10fe119c37b8e1514ba376423b81cf1bda399404985ff026203ea0e7ca5f05620acc1d187a50202049c06081cf064d07c65158a58815b28ac52c409594ba296c04a80ad14be0f2424480bf0182149c52e8a5f08a211120f2c0b112690776363848501ae1afa0e8c90d0766151c11241b98af608f20d9c2850d89069631b84fe831f12dc5fc4189865e297a027c04f0516200a049c6530dbe1e3c049814082ff294c63588dc828318d40a041778d6a1a9a0b1c505007504c66688a5702621a620adc4bf03b9055e1ea80f4814f089c05387cd00fd05063e183aa827b195c4ec82ae826321d463f8a5318d617dc1ea807e81ff170c449402b90be00aa069c4fd06cd029e5fc8261049100ae5fc85f1055200aa049c97f0c35020e52e8a51066e18b4212836a80f319a418640758c6a296c00f82b503721a2a031c3bf0f9101460a1884b0d62083a005c83f0015012e1ec883e8063187443c401f803e0acc52d401f803e236452c401f803e28ac52c401f94b6007c52c803111160a22018ca591116296451381d1003f29644458a5d00620ecc03a806314b2007c0258a23031d012e52c8a5114ba0144507803100ea018c51383b3012608d452d841f03e20c3c23887db00f20f6c19182e3069210644c484a4803f29644458075012600c45298a5d14b2289c1d9801f009501d60288a5d012608d44ec8a590cd61e3c31a80310cd20ecc52d891714a201d4049803114ba08d44ec805114b219ac3c787c3084a283c31a83b30b9e23e412884e50fce0f3c445832480eb16444de8a39132e1f6418a83230b9e23e4511855f11b6029c15c403194ba024c11a8051122e294452c8565141e026401889c30ef6125c153842509ca07dc265817f0bbe020a018c051012608d452e8a59007200c452981411cca024c09e841f00a21e44528856502ee14ec39384f1034a0f34186403994a224343258a6513b500c60288a590f22297452889d90cd61f0c04c81ff01262fe452e8d9b14b231fc13b80510f2219ac4ec87c317c612840188cbb017a29442b480ab07ea056c2df865904d60aac3ee82350a12289c6eb8a5b0b8e142c636827910ca02246f68cfb01fd007e52d803914860e34119813d01a611fc07c812d003e008c37e837d00ea17f438082e308b20f2c1eb83db02ae09ec11582e505a610a2049ca591456024a07ac65902c502e64fd8258812702e452d813114be024c144888b14b1024e4ec8ded1bae29742e18a5b0b8e00c40988a5f1b3633ec5f184a1197602f40f28c6b021e174434483f510fe122c70a8d87139e02d41048189017203d452c865f14a229740f28a23143e1dec03183b314b6107c1a5847100f208c4191856500a2283c48b87410366024c4bb42099cca0cf20f2c18914ba02e41d980f500c604c452f8a591446296c24581f1031f29440288099143e125c3bd865f141e245c31a899711ee211c10c850d09f103d652e818913b2245c2d3865700a229445078a59092e02643c787c90f5e03d410c83e30fae027c2e641898262297c05c8a5b03120a244458a588313294c0988a5f0172296c52e83b303ca122c0f8804b80a2245c52d8a390fb201e418b8189031e01bc521834900960b5c16a817c83e300e4119829a83cb02e41d98051122e296c4ec863514b21e3c335866903ca297452d80b900a22964335878f0f92276431a866914a202641d98a0f122e11c419183bb0462262429a8613065a1f5c14881f683cb28e40f282da82c71a640b141e58fb208c4283416390f60bd2098ca2714b103fe2508cbb017a02ac1fa887f1c2a03fc42e86c6817302e43b88a58817304c40288547141e02e4732891714a229643c885651446026438f81f1121a192c17d82a50dd6276c2f185350faa1f5c4b183370c2607dc07a87ab02c626fc420841503c907c652c81f10172399420f8a5b069608c40bb41f194a2014404c85650f22283c05c8e65122e296c4ec866b0a6e0a443d784f1041211c419183bb046214d44c481f1065904c652e8131144e2962098ca59026103fe43287c111fe0e8435f8df51096122c07f417794a201443c885470aca1c7c5118a0f122e19ac29b8535065a1f643ea830d03fa13c44a186bd0f3e248c44e841502ee1fd2104c05113b20a443358a51013215943c8890d054a276c47081f18fae0d820bbc74904b102e605c877114b102e60bb805114a2296432f877b0f221594513846b091a02e452c817714a200c45f184a1197602f45fc856901560fd40ad8cfb10fe1cd43ee8ded14a201446cd8a5b0cbe171c3c8877b0aca28ac2468e15144e07c20ffc7910cbe283c48b864f0f5e109427684e50431020e15380cb03c203444348871010507c652e85c31bae0cf405a86fe82ef05dc3b88a5882ef05040bb8a59026107460288a0f0c6a094405c413180a2283c31a8251091602e619d8451015e0cec52d839100a2151c507891714a2066c398833702620e1c168890d018602e20bbca2714b105060a088d914b105066f68a5914a228ac70a8141091629742e18dd717c631b41a884a1006232ec05e8bf90ad202ac1fa815b19f621fc39a831d0fba0dbc19e4141944e296209bc9d904d902e6028891714a2276431a879b01720c7a028c05114562962028c05114be289c52c405180a2296c24583a7091604dc52b8031038a) (ReplayFast.packedGroup 6 0x395452987ed0ba21f742e18e650a16295c2d486c701ae0fb40178dd703ba03fc1ad86ad008a28ac52c40459c2a23fc6f68048805f00640e28a5b0106296400f800914a611fc32683e10922105c5288565057611442518189091e117c0178a2b14b100be12e838b035605f40228901005e07bc0fa81a309e2042a041ca59144e020c52e8a5b003e118c2e5408394b22974036833b14b60e4400f82bb01da245c52c8a5d00da0cec52d8391003e0aec5288a57094628440418a2b14b1020e1c3890d13b203ec520808281db29643c88917003e294423189ab070e2434536408389261622036c01f14b62944061857104b901265038050806f007c24483c5078e00da01fca07007d006652c8a510aca28ac52d801f056a01b41fe8049136a020c00c83b314ba22f4528852908ee03b450184b1018a031c293810506920d1414f81b30ecd041600f8a5b056a01b41fe8049136a020c00c8a2b14a214a452e88bd01da0ecc23b8a0309620314063852701be039c072833514ae288c50f8a27135626bc3bb8a43105615cc142850d004a19fc14e88c705c5006652e8a510032103437c8726810728ac024847701da03f200cca510eee14a400c8a5d01ce037c0728a510bbe020c40483e281fb007c52d8a510aca172c50a80e1921a124a050ca510f260c02024ca5914a21ddc036804901fa038c070801f1366268c52e8a5b07fa0ad450180a10aca09a4147835d0f3103f600f89a30092113452e403794b6007c15a88e9049e267c01b40fb94a21594338404994b2007c4da89b3135e268c52d806d07fa11dc0768a51143e288c2b28a2b0b9628541c8890d081a1e4c13182fd0dce12f429b875f0e620a140fe87bf0c02012207bc79314a22024276880d03421022036c477003e294452989b3136a03dc03680f7003e294423b80ed14b603ec5158a5881f7172c12e8a1501862434249406d94ba03ec52c846900da15ac2b7813f108d01b60838a5914ba294c0768a510f0614a423480fd020a29441b2806c820f294c52c8a5d14a2159420940f7803e26d44d18a5114a61e0c083801f136a26bc4d18a5114a61e0c23b86210bde1ec407b410794ba0c1c22640fd94b6007c15a8a5106920f8c26583b681f728ac52c40f7803e03b419d86210a6a24fc3af8285093e0f8421b882281db03b452f40d78d8e035a078cd9b10c9035e42480d7078503ae20288270805025663f817e807f05543f080fa807729641b18a5b01e200fc0a0819315960d2419d803b14b200fc0a0833b14ba296c0c98269068a0d1c1a48acb05660e64078804d07fa103c17982850232030c3ae8207134626bc4d98873051a0124404810707d1015e27580570f3d00ee52d804d14ba170c52c8a27000e2fe443a87931bae37b415983991c2a27642e3866b10da361c63f8cfb04c6245c01d8a03122e296400382631caa287c2e18a2717f221d451182690f2637b452d82b3073238544ec85c70cd621b46c38c7f19f6030c2b28579129a0e045f280eb039e1f5c3e2890d1b36268437788070f6e2504344824d012a08a44bc887f10c213ac19984090d46058c732403b81ee2ba46cd82230d1205dc4ac822901ca14b445e81ff02420934146887f03ca273c01d80fc82ef2974501891714b60acc1cc804d14b2001c33584cf05e60a1419187b7116a262208cc2b307020c1418182bf0a4e19fa078ca59000e31fc635827514a617dc3d4883f13b219ac01f8a5b10da361c67d84771456289c70a819306920cec5fc8ded14ba375c3c982af04d205dc1ea85c3084a0f7443f846703a607fc09885a10f8223fc1d080f114b2001c52e8a5313b219ac157879302ee10945118a1f134626bc4d98a5308d219ac22a8621014203ac08c853d0aba253440486b3033e115a078ca5313b219ac25d881b122e15f44e18621007603c440b89cb096907fe3c986df0c6a1a1c3dc40699bda361c03485151bea212c0d48155014e050c224842d06ee167c31141f1922e17320b7c15501f7112407d405182aa37d402880a6815b0e4c6f68df4807f208c52c8a5b000e00fc056839905660e1423b87a5070e030c486816f14b2296c01f80ad07320acc1c28477070e1e94061890d000e1e4c33587230ec6115450189170a7a0be428789ca82df294c02680f784d2288c50f879313b219ac5018263122e07c44d080a902de202428780f700ae085a0b7c1f707c605bc3eb875f100e0bf20f8c2630f26296c2db80eb05e6202428787890646015c29e8988839f280c195413f94a6280c40d89c3027e04620a0ca2b14b103ee0a180a788ee0bb204aca59000e31fc6368bf907aa21d467d80a6812728443f3405389121a0201fca5914b621b46c3800718fe33ec52e8dd90746171c04a81f11c2a0acc50b8bf910ea012c07d804d0506245c0ff8a5f08ee073c6f68e65007e245c3988e6503fe29644ec87930cd631fc67d8723012617fc126887f08ce014a01fcc6d07aa082452c800718fe2fe463683d5122e1cc44ec88750cd633ec3d381410dbe0d5c01f848f0a31050652c800718fe2fe41ea88750f2633ec206814117ca029a104c20918fe0f74126803f141e066a104c87f08ce142c72a8d9b034d029e66880a683ff289c52c40fb94b2001c04a866b03e2296c1598a170f26294c391813d13b2361c4368cfb18fe2fe4025887518d6)))) (q (q (ReplayFast.packedGroup 6 0x31fc2fb81568073072c1514037859e059402a4029821e1e8c03f8cbb00521652017ca5307fa01340bc4029800e31fa012ca5d072a033a003c00714b1006e00d8a2714b1006e00f801b077a296c15d8a5914a227640128a5d005e0d241a28347005210441d28a53094a1dec1c4803714ba170c00c801f1bda375c5f184a1197602f467d82530ba20fd443f8a530bee31fc635859501ea1a140e98a5114b21dec1c489c3094a10444ec8a5b057619ac48b850b0d4a395403981e111d6361c70a85a111be1f0447f81ad0072283c31a878f12be027c1b684788073361c72a8be30b2a170c00c8ded0a1632ec2d484851bea212c0d4816f085a0ddc2cf8622806f295c50786350f1e257c23c84f104b6027c0f8402f804a29744ec8a5b14b2007c00d83bd0cd60b8c23083d707b6295c31a878f005e08843d786ab09e2295c31a801f14b60aec21a830d02a600e2017c01f077a0b8c2308a570f1e0f6c1eb89d914b60aec335891714a2294c25289c30736159403d87af069e13c40f082a5061900a652d839b003d009600f801b077a296c15d833b042a009417181cd14a60f5c1ed87070cfd00965288a590ef6007c00d83bd00da085426881c701b2295a00dca59144e00a452c802500361e3c031401b94b200a4024833b004a006400d8a51094a0114103801f00b618dc48b89d9137a25e4017866b13b2297452885710ffa23ac18c81f70a46048c0ef81090efe0fe2017ce1514ba1f7c2e18dd719f62f8c2508cbb017a094c1fa887f0ba21f746f681d31b3631fc732850b14ae334427787a3132621943e088ff07421ab472a8a0702de1f844258df503ba0dec2d44025922e00a43988a590cd62764024833b14ba0d141a4801b0766007c52d82bb19f629440128a2b14b1009601b8a0f013228e431a899703361e3c4af85890f2e1f6409a807b0cd2096c2958171062a01d41f283df07d6009406185fd05ae04a4103861503ee019c511802e806f385400c89170e620cec52e842513b2170c6eb8be3094232ec05e825307ea21fc2e887dd1bda074c1a383450692366c732801f14b60aec2858a5114ae334427781c50f46264c43287c111fe0e84356805113f2099c01b8045053e016c0128637050a137c22985cf0caa1f9a028ce1514ba170c6eb8d9b1cca142c0ee8df508da212c0b78e550fc10126014801b0766007c52d82bb14b229440248a5d122e276433580510032245c014873114b219ac0248a5d0b86375c528801f14b60aec00d83b319f62f8c2508cbb017a094c1fa887f0ba21f746cd8e650a1613bc0e28e5500de28ac52c406f9c2a290c1be82e9018e03146f6852703a60d3c46f86ad00de00642858e650b8633ec5f184a1197602f41fa887f0ba21f740e988df0d5a296433589d9122e366c52d85c7003e294414280251b0e273c05a87c111fe281c0b787e1109637d435f87ef13261e8c6688a390c6a1e3c3ec807880df0bbc037878f0b2101be72a80190b862f8c2508cbb017a094c1fa887f14b6171c2858cd10f46264c43287c111fe281c0b787e1109637d435f87ef1b0d014652b8a0f147218d43c787d90d161f243348051061a0c5452182d30049014652e884d14a223ac07280e70269012600f8a5b0576006c1c8845104ca031c06285270e06150c2228a1105020a7452b863513b225b200dccfb0052296452880fb0aca1e4c037804913b219ac515801b14ae1da44cb8718809329640148793122e2764335807b009228ac04882db0105006e00c850b1cca2f8c2508cbb017a094c1fa887f14a215a45fc8c7f04ee095c6cd833b1bae21942e887dd14ba170c0448ded0f82385447f83a10d5a007c1a48a5b0b8e0aec2778051040a0dcc00d8d870fde1afc6fa846d1caa056a028cbe30942006465d80bd04a60fd443f8a510ad22fe463f827704ae21943e088ff122e2764732850b05b633441378e5513f2281c0ee80508107020c52b409194ba1e4c528856501f6007c52d82bb01ce124c22e81671142228c161408394ba288c48b87310cd62764528856501f614d40fe8589137a284450286310e9a02a445c89bf01ee0f8a03dc1c7038a1a52024c9170e6229442b280fb091e0124050858880df33ec5f184a1003232ec05e802904a60fd443f8d9b14a215a45fc8c7f04ee095c2de8a590ba21f74732850b14a631ac2fb819501ae1b1c037833b14ba375c6f685c307da07743e08df5015a0e843568a2b1c2a212c44d816f0872167c4f6406f94a22964529877b00521e4c2b2865308d603ec48b89d90e6228ac0248a5d08b60b6c2a6858914ae28443a64049891e03f42c44045803e296c4cf8a3e805329640418029003e296c15d8091076600243268491110a294c1e283c701f21ef42fe81f30856029403d86fd00dd00be528877b0996287c2868422805329645138019122e33ec5f184a1197602f4528856917f202ac1fa887f0ba2020c2e18e6514b2142c00f8a5b1b361f7420b80090c9a12445298c6d0fda0d4472a835f005e0cec33b8dd71bda018443281d30f82045c1ad807106ea00a435688ff0fb2281c0b787e1109637d40ee8a390b5100be5288a59003e296c20b8565057600bc3c88a0f122e29444ec892509820db4536402f99f62f8c2508019197602f4528856917f202ac1fa887f1b36020c52c801f001231b41a8835f0b7a) (q (ReplayFast.packedGroup 6 0x294c32f89c3138a29643c78a5d14560cec00f8395143e288c23b80cf14a6270c16489a9135a290c1c3890d004a05340a88285142218d41508063124a11d43cb889503d21d5a098ca591456297400f847701860af208ac01f08ee28ac15e409d94ba007c70a86cd013a36146f688e302e1034e228833b14b2007c1ca8e65015e28ac0e381c505ce295c36682c1141e151c00085b5029207444b480d2819f033c23b801f003229743e38a5b013a296451586cc811b045401f403194ba0234228833b072a00c2095ca53048204ac44640f780920e7407b411789120124080848900920cec2288107027d042e009833b08a212240e4813e816f247c024409d8022005c04e40b1816e02c409b40699c06042c03441158032045a07fc39914b503163298218805700ac15b40b3818a23ca00ac013002a0d1c04d40a581660292031c0e300c503de23e80f681bf18e40244025804a0122053c0070261027e0e2810b0bc102663ac804981be007a020c349100900ee1fa85d1043900ce019834502ea2962019c03306760452019c115003729741bc80c300e200cc0428a59003603043ae82070d0e296c02485270076193452980410285012600d80bb14ba1a1c5078a590f221d741038cfb018603fc5118bf91bda375c52e85c31b36151c0518687141e02642798019197602f452d85c70092361c1198e6502ca245c05a89cf10fe0fd41308c6d0c6a27640318797112a287c4bd8979096607b424e877d0305026652980990fae027c0aa806281332fe42798019197602f46f68dd714ba170c6cd804903a6296c2e38d87040e31ac13083f510fe273c05a87c1014e044c35f87ef17f2294c343879104360b7402e8be501320a540fb84ec81ff050c31a866b13b224a43eb89770f9209c2053c8ff0b0a142c0d88159014e03fc12f823882ab086c0fe4153939e02d40b24143828618d44ec858711b5010652c87910c9a19ac3918a0f09ca010421241438f220ca431a89d90cd60a4435587c903ee054c0e141278d5a056411c80ff014d04563ca8a58817f0724215408586922012020c9ab113100ee52c80bf0076021415d839901f2278c3c88755078e19dc3ae8041058e1bbc05084f10fae19943d740bf94ba0cec3aa403b85760e6407c89e30a8e00ec19d815514b100ee52e88550076045410180bf020a028452c850f0381045600683b507820aec1fe81f30e86081c40a8a5913b219ac4cb8291122e07dc16d851f0a8100ee1a2815514b1003607c839905760034008804101820a7c1858380803300ec00c40ff8216050a029c10b14be014c24482bb14b2045452980ff078a0f1c29381270406125c10588e7121207dc17540ff94be014c08a848914b20aec1cc866b01fe10ec016403f821600fa067c0cf14bd05d65138a5e82e7042c25d4159821605620b8c10b034d05be085819882cf042c0ec416582160cf20b1c10b12610576085885682b7042c3f14157821608ba0aaca2714bd02be08580ae82a3042c0bd414d821608520a5c10b133105060858444827f042c48041398216225a09ac10b0e0504b608584a28253042c1714125821610fa091c10b08810486085843c8233042c223402d94b2294c0048a11005a00241b485470a1e1e443d280c30dd6276444c849707c611d2016c23f14b21e44016411594be12240ba8a5900a61e4415d83991456090408284870f4a0e1c2938901018624341d6866b076a03fc21d834f0896283c2a382fb0bae011c3ec81150912296451582bb07320e1c48680530a8e011c28788290f221e9406185d70dd6041416f867f0002236c4d189af02a224e44a08475030e0f8c23d8236822b09cc4ec840b14d2045431a87d700ea13fc0fc82010375042e5138a5881fb038c6cd84f3017a1e8443f8d87139e02d43e088ff14ae13bc668816b0e6a1f7420388df003e294c635812501fa264c3f786bf1bea212c08583770c46167c4fc85a517ca129208bca5b0b8e366c6c38a5709de264c3f786bf197616a42cf85c3067d044e6f685c30c4d042e0d681af085a08e473b841d0752029a084c49514ad00c6018835881f715ec07d4107801e004416787d0806b0714190831b006903b60768a5280bf017c215410581be003400980bf105903fe52f8a5d0226163207ecc6b14a600a45f28653094a0a4a065c917019503ee52b8149047903e65158a58806b144c12087d30069022e3c78629128a022c0a9814f0d56267449b404182c2030402040f787f6090a076c24102ba296c076812d110103b652d85c103f5037e244801a819f289c52c409d94ba0d0c2694031813a033a016ca0f109a294c48482e11022152c0168723006226743f381b5125d00c631a802d0e4606fc4ea894700621f9a06ecd9b0b7900e617a89930072169206cc17303ed00ae5fc802a818f0c8c4c440c5869221343d240a594ae03743dd40a3916e241422b40a187320246159892681130c4448b855c810708b43da4081829a05444d889a709fe052c09c893680ff295c2a380750a1e120203dc9c3019501e629a80cb0146157203aca570a8e143c1e7407393b21562037c5490a8e295c230808080db01b429b856514b101b63c98a5880cf14d43fc81fd0c56183a031c0df052d016e3cd86350d5e257a028ca5307fa12e2003c0070031012652d8d870b8e131c344404584c2) (ReplayFast.packedGroup 6 0x14013c72307cd005e024803114b2002401080ec8027005c009824107fa01343a1818509361ae40d2401f878a105c00f800914b1007e0ea8a52802b2f9401540038032174c00185c31bda142c72a801518fe00a400f8bf910ea09340818a5709de334465d87a3110e0aac01c81c51c2a33ec01286851b3616f407588df08ee296c6c385c70fde21243e088ff02de05cc089814d03c5007e52c8039003e296c5158192802b017400f801508ee12dc52d40158006170c6f68007005232ec5fc84f3017a1e846688a5709de05ac01c801500ba33ec43f82ab14b21e4c3358e15122e11446eb845308ee007c6cd87dd084200d416380271cca1cc40b28865004a03cc4d080a905ba02ac5f283370aca1e7c29b865b03fa2604118813b1b0e03bc0a240358006170c01c8007002a11446eb8ded005232ec5fc84f3017a1e846688a5709de05ac02e8cfb10fe0aac3ee81d314b210846cd87931c2a142c48b844f0896114c23b81c514a631ac2fb821b0476098416e802506de05943e08e6502de11840a38113095e07742d482ff17ca129419b856503fa1e7c15284f101aa11c44178a5a804f00e402e84770052295c0e2801f0466055c04c843314b5005623b8007197600a46688a5709de05ac01c8003003e395402e8e1519f637b42e180150482294c63585f704ea02f43d0887f0556009c5fc8261004a1a1402080c1019a036c01a8c0d17ca0bfc2d480dd1b3603ac06b88df0f8223fc0b94041800e00a465d801f002a09046358275017a1e846688a5709de05ac01c805d19f621fc155802717f20984012868514b21e4c33589d914a615f416482450712091c00184770b8637b470a81c512aa375c1b781651cca04e423080af006a010473283d107a6051c52989c3000e000c00f80610fb60c4c48683b101920a1c10680890105009e00f805d08ee12dc52d40158072017400f8a5b0326015402e84770072007c0148a5714b600540038a59004e000c10d80771b3601f4732815d11c62fe4032833b1bae270c2e18ded19f638542858e551976038c16e82c701f9015602e84770072007c0148a5714b600540038a59004e000c10d807700b6366c03e8e6502ba051c0358065008219ac4ec857d0592270c48b81c500f2109402a8457031a01ba03ec00311c6001c0148cbb17f213cc05e87a119a2295c277816b0072017467d887f0556019419d8dd708ee170c6f68e150d12059405a89cf1b0d01ae00188e3000e00a465d8bf909e602f43d08cd114ae13bc0b5803900ba33ec43f82ab00ca0cec6eb84770b8637b470a801f018200d47328d871b361f740a9405b8006009c10d88e3000e00a465d8bf909e602f43d08cd114ae13bc0b5803900ba33ec43f82ab00ca0cec6eb834514b611dc2e18ded1c2a142c72a81c5003e02846cd87dd018201ac02d875c80ef001c0148cbb17f213cc05e87a119a2295c277816b0072017467d887f0556019419d8dd7068a000c0208a5b08ee170c6f68e150a1639540e2801f0c1622f429e84570142366c3ee80c10eba171c02dc0351cca059402d886518d60094431872b0155019602e801f14b60e6401c800714b219ac4ec80270afa0b240148a5708ee287c5118917038a000c05781230b661d6c1bf8a11121a030c28c879300ca22f429e811b023a047c31e846f03da196a032ca111386000c10d8917007200a452b81c513b2007c0fe87f905fa13ac40788c70aba04343cf889f050e0d34156821f017100d60e2815d068e02ba013ca53003e0b1c001805d08ee007c01c80070842170c6f68029197631b413a80bd0f42334452b84ef02d633ec43f82ab14a6385472a8a5b1b0e00541cc804d006a171c25b846702ba0bdc5fc8e6504c20094430802711be059c47f87c1016a375c3e382810d9901765158a5880b733ec13a80bd0f4221fc70a801f03a6237c0938a0711fe1f0405a8865139e00946c2818f04c100e600182cb14b100a601488d914b100a652d802914b21e3c33580390c6a2764001801f03260e6415984770a8e01740328547141e007c1cc878f0cd62764001804100661bbc04887d700b607dc09988db029e08da032c38706d20dfc02787d70faa07dc09988db046e1abc061847b0959018e17d87e5006616ca02ec5470f1e15e4276850f0fca00cc1b4404f921a276a01cc6350006007c50788530a8a245c52c878f0de20c2439b86dd0e6615d4511808f143e1d440e2821f048a05a405181eb03ce12cc52d812f08a60e642ae824b127500a65158a58804f10140cb85c31255009652b8cd11185000e001879514b1000e00f8a5d14b211dc515800301860af2001c02714ae29645158cfb14ba0cec70a8477019e294c32f89c3003e376422880250062071408a815b025a048448b8285017639946f68a1100fa271415085190eba0b2403283690052000c2138018805331ac13a8bf904c2224443f85eb0fba366c16e85ff03fa0594249886517ca029c02e402794b228ac67d8a5d0676007c1ca8a1f144611dc0678a530bee31ac13a878f00c6071c098865109c21d8c5f2881f1976043c2288025038a072405e83f50ba20d64667887f0052009c05d875d17f200e472a80770d0a366c1c3890d0dd6013c069809c804f207c19d83950f66248403b80270f79018e52e8a591456007c23b806301860af2031ca59019e))) (q (ReplayFast.packedGroup 6 0x54002899f091205042298009001e0b144ec8a590092021c3c985b3075a0ec4486816102be2aa4008841b038a045c07b8241013e2974414801913ca296c1cc80b7009a145c17980c30d3608d40db8057084a031c01789c311fa14f40034013891200140af80490012267c04d8a5a8023006448b8021002228440028015038a005c00f401180220914002805914b201241a2899f08561d74529877b003600540a581db0da5004600482c5002a071408b8a5d000a0164097841b0912012400883bd0232052c3528163068e0d144cf81d703b6030452989c30196296c3d884cd08e620c425b84a70b060382008c50b0012003c63f8cbb05b20b1400a81c5022e29742e18dd71c2a37b467d80491cca004c0088345010e39545fc88751b3600ec1fa81d310fe237c3568a5b0b8e014c01288650f8223fc00e4013800a0164024875d0026006a010c50b0012003c63f8cbb05b20b1400a81c5022e29742e18dd7000a016470a8ded091233ec0248087023239545fc8e6510ea0fd443f802100920e6452d40219222004452d85c700a600946cd803b0b7a219407587c111be23fc356801c803f0fc40924017800a016402483450eba005a00ec03f072e044a00dc005133e294c0428009058a00540e2811714ba003c20d848914b2012452d8831121a1e4c0ce813d004d005e002899f14a601642158009058a00540e2811714ba106c2448a590092114c0eb81db0476296c41884b7107a243403685650926120a009c4890012012400280590136296a007c2c5000a005452c849114ba071408b400d81d21874033400994562962002c005001a0f1c02483c5091203e404d8a5a800f143c06c4005802a071400683c700920f143ae892d001e2974002848914b202141a38677085e0b340098015000a29640248007006e062c004401394b600641cc8043007a144c0c5879301420a1c529865300f61c8c01384250f961f544be86410db625bc179400d801e2974006801b14b5003652c804913b219ac3c98a5b001a1c8c5168a5304820ff41cf400d8092296c6c384c7003232ec63f82d914b219ac162848913b200540e284ef0a1639540078a5d0b86375c6f68cfb001a030405d8bf910ea0fd443f846703a6005c1b48d9b006610ac03889cf00263344012812b11be1b8404a82af0f8227e421288ff035a01a200bc01900920034060801f001e29742e18dd71bda296c6c384c719f632ec63f82d901762fe443a83f510fe119c0e980c3002a071448b850b1caa00142448017010a2134261834f00a6385473287310152334401288df0d5a07f441287a30b4208c424987c1037a2f9447f885f0119005e024800d0182007c52d8a590f2619ac4ec8015038a003c52e801d002d007e0248a5b07320b1424483ff138612ac1f9805105e603e421582de801b012452d839914b21e4c335848913b200540e2800f14ba0284059801d002e270c529805101f2003405b4017922e007c0548829002e294a00fc917010217cc4fe812f004e1dca00ec91708a61a9409287310125003e19d80150912003c1e284510281003e00e800f0215007624480490d9a28ac52c40098012294a00dc2bb091229640248009003e294c095875d14560b1c219401594ae283c52c801d0036295c2a38997002900761de84890092296c0108a5b14b21224335801d0036295c3c780490046021401986870142009c4ed8963055d00865298593001a267c010402394b2029452b8547058a122400e878f00920da40118a5914ae12241de80490de2155401480f9010d00a600e8a570a8e0b14024848906d2011c52c80a50cd6006c3c7850f00fe0f8c0b6808b012e06e406180ff0f49008e011804901f2021a011c50f07c603ec08480c30422296a00eca57141e2974162833b0092122406f836914ae296431a8029041601d200dc2c514ae122452c804900362964024800914a628ac163802b058a295c2448a5900920f1c2938677003a080c2d98369141e008a015ca590912193452d401b94ba0cec06f854706d2006c34e8029141e082c03a40298676122452c8049020e045c09a8a1104a1006e52c878f0092155c00d89548047013c3eb807e803b012402f80868037030c54a8062802f0abc0134005800a296a00ac79314ae0d0405888da800b03e424480491bda0b146cd801d10ee005c63f8e15004609fc0028cfb14b20e64082819317f21e4c43a804b003232ec01883f5007621fc00d87a506d2030c06085270cd604a450880150036122407c810500920e643d280c10a4e04a452c866b0062064c162841104fa118433f802d14ad00567328021038a13bc08b80531caa375c668802503a6219446f87c10d5a23fc01f891713b21cc4089876d02220774249801513f100860248a570ed2071c029401b802e2964014866b009210ac095808500621e4c011802107760b14002801b08220a64139852100e6009a00dc01d10ee03e424480491bda008c13f8cfb002e064c5fc887518fe012c00c8cbb07ea21fc19d8dd71b3600a4215812b068a19dc05f8a590cd6004c635804510ca1f0401d81d31c2a23fc1d08e650d5a0f542fb808500621e4c1cc8005122e1cc40138091003616a40ee81131caa00fa009c12b13b2004a014c0490b82005c529813d0912012400b8a5314b2194c16283990182249c04280310f26) (q (ReplayFast.packedGroup 3 0x1f0405681ad00d1002e52c8001000e0cec52980050836002400787930e46297400584530a99002e0008009001e294c52c8007010a0cec002841b0f261c8c00c8015038a297400880490a0600340688a11003d001e00482c5002a12240248007020e040429384510281001e52e85c31bae00240078c7f000231ac13a8a530bee1ea40058cfb107e01240438bf907aa0f7443f82ab000a106c52c87930e460b1424485b3121a38546f680151caa00642858cbb038a03d408c86851cca074c1f889c30c9e245c07888df069e04a421281e10f821ab450888fd0a7a23fc01f84e50a1e044c0628180800300141f880130002) (ReplayFast.packedGroup 2 0x52c87950006001c19d8dd714ba170c6f68009001e31fc0008c6b04ea294c2fb87a9107e33ec52c8085000a106c3c98019197617441fa887f0016039407380270fba074c6cd88bd0a16385416284890092177472a8191124e237c5fc803307aa01142d4886503ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a000805000000080008000000000000010084080000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a000805000000080008000000000000010084080000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a000805000000080008000000000000010084080000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 79, 86, 91, 100, 159, 175, 204, 206, 215, 229, 231, 235, 251] 0x80008a000805000000080008000000000000010084080000420000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

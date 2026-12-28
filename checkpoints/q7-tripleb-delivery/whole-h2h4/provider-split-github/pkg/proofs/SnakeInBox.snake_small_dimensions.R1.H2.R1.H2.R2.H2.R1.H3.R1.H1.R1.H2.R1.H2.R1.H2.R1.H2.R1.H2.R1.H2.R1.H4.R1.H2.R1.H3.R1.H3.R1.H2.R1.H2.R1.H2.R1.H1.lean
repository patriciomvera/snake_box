import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744680d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12620c09803)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1da3ac568ab)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c53867)) (.fork (leaf 0x1822844e821) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb5d64234)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a23346284d)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15e2b45588b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45a839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba35469895)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622b454831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1b235c6a8d3)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622bc5382f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13623c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x87)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11d88a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1622a452889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d85b)) (.fork (leaf 0x10d18f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc54831) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1ea3946a8c5)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a2744a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15224444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d452895) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb9d6c236)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3346284d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13625c49883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5589b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c718a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb1d5c2b6)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x105177) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e29c4782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec4e89b)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744688b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x79072)) (.fork (leaf 0x17e2dc59897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xc2d7e23c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 5 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15229c52889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102159) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1722dc5a8b3)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c69897)) (.fork (leaf 0x18624c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16629451883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xb7d68236)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3446688d)) (.fork (leaf 0x10a16f) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a22c448889) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1722d44c839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3ac728e3)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1722644a889) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17a2d44e895)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1962ac45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5a034)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d239c54869)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc0d7a2f2)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xde19c2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d22c454889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622bc48831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39462865)) (.fork (leaf 0x17a2844e88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1a233c668cb)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c69897)) (.fork (leaf 0x1922a444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20238460881)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xbcd722e2)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1cc31833) (leaf 0x123896))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762d459893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422744c821) (leaf 0x139842))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11a804)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x10c177) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d88b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744888d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xc4581300)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2844e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1de3ac578ab)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762cc5583b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x10f1b3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14e29451883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb6d66234)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446688d)) (.fork (leaf 0x10716f) (leaf 0xced96242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e2b45582b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xde19c17827)) (.fork (leaf 0x1722d454839) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea354698c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822c456831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1be36c6b8d3)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3345688d)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15626c45883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x5602c)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2b452825) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbfd782ee)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d22a452889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0x11518f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xde13c1780f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c457831) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1de39c678c7)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x116a2b)) (.fork (leaf 0x16e2644b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10aa13) (leaf 0xee1cc33863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3646b897)) (.fork (leaf 0x15226444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e460881)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xbbd702de)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459833) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1822844e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb2d5e2ba)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0x108177) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce38c51863)) (.fork (leaf 0x1762744d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1da394568a5)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2dc53897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xc357f2fc)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc35867) (leaf 0x120810))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722a453889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x19222424809)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ba354668c5)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1da2b45288d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62ec5589b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10ea1b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15629c51883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xb8d6a236)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a23344684d)) (.fork (leaf 0x1021c437869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12e25449883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43a83d) (leaf 0x12a824))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x10e1b1) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb0d5a2b2)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c668c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d639471863)) (.fork (leaf 0x1722844c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ea3545a895)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2444688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x6a054)) (.fork (leaf 0x1722dc4b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1131a5) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11e80c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1da3ac668cb)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x103175) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623445883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbdd742e6)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da394668ad)) (.fork (leaf 0x1d62ec558a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043c861) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16a2cc51833) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1c22844e891) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xb4d62234)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c234467891)) (.fork (leaf 0x1021e43b869) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11f80e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x14620c11803)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43a839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17e2ec578ab)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1121ab) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c22844e821) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb6565234)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374688cd)) (.fork (leaf 0x10616f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822c456891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744681d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1ba36c6a8d3)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x114a27)) (.fork (leaf 0x17e2c45788f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1722644b889) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15623c45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x4f01e)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbf57723a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722a452889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x11018f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c457891) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13a26c4681d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1be35c678c7)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1cc32855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0x19224444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xba56d236)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a3144684d)) (.fork (leaf 0xf61d439853) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10f1fb)) (.fork (leaf 0x16e2d459893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c71867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb255d2b8)) (leaf 0x19a31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0x106a0b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c71863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2d4568a5)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2cc4b837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc357f23c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1622a453889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x15222414809)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3583b) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc56831) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ba2744d895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1da2c45682d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62ec5983b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0x18628c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c629451883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb8569236)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1021c43786d) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762b45588b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45a839) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1de3ac738e3)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e2bc5582f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ba3544e895)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5b036)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1111a5) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc157b2f4)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d22e454889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45b899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c457831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1ba36c668cb)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e31c4784f)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de39c678af)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee35c698c7)) (.fork (leaf 0x11e23445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xbd5732e4)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe618c29833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762d459833) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c53867)) (.fork (leaf 0x1822844e891) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xb4561234)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43b875) (leaf 0x12781e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea39471865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1de39c578a7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xc4d82302)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1101a7) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e2444788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x12222408809)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63ac5d8ab)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1da2b45582d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1722d4598a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15629451883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11b806)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0x108a0f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1762b4558a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee19c1b827)) (.fork (leaf 0x1f22e45a899) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1e22c456891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1d239c728e3)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19626c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c64869)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc05792f0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722c454889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45b899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x112a23)) (.fork (leaf 0x1e22c457891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394628a5)) (.fork (leaf 0x1422744a88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1ee39c6b8c7)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac678af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19226444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c460881)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xbc5712e0)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1da3344684d)) (.fork (leaf 0xee1cc31853) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5983b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1141fb)) (.fork (leaf 0x1762d4598a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1c22844e899) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb355f2bc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x10a177) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ea3945a8a5)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744888d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xc3d802fe)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x120890))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1d22a453889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239462865)) (.fork (leaf 0x17a2744d88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1da394668c5)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1da2b44682d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3646b897)) (.fork (leaf 0x13224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16629c51883) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb956b236)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437831) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d62b45588b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13625449883) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235462895)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10d1fb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb155b2b4)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678cd)) (.fork (leaf 0x104177) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee35c5b897)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2444688b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x72064)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3b47586b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11e88c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346288d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762bc568ab) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda19416825)) (.fork (leaf 0x1822e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xf61ac2d83b) (leaf 0x129822))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c4568a9) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2544681d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63ac6d8cb)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622bc5388f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023846e8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c63897)) (.fork (leaf 0x19623445883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11d80a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xda19426845)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227448821) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb5563234)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c234467851)) (.fork (leaf 0x1021e43b859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1622bc568ab)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744680d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11620c05803)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11f88e)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164e47b84828b2309f423e407580ea1b5a2c7c0cf01a212022c3ca8108891616448889308fd15c657688b906b622f22b7c27f0a1915b616c82d708f915ae7a68f5c89d313a46e2456989d2370a2b3c4e91b8115962748dbe8ac713a46de44bd897a335a2b0c4bd19a9157e25e8cd28aa312f46684539897a333a265c4cb199114de2658cc68a6b132c66245338996330a298c4cb1981134e2698caa8a5f134c654452d89a6329a294c4d31949149e2698ca28a4b002c64d44d789ae3142291c4d7189d148626b8c4c8a3f135c62544c7898e30c2267c4cf184114762678c1e89a3134460944c389a2304225fcc03097e130c5fa451b897e2fc228ccadd0f85145e56e85e88a1f2b84287426395be098a082cadb0209023656f808c80fb2b6c03e404595b6011228ac7d91385143619583188a172bbc3dc89d5134914262498547113214ea282c0c715c513a66dc80011b75139e65685e5195d1396385870d0e1e1c44241888b111a2bf2271c91106720c72270c18b15cd047e56f8603023d137e039806e89bb2b9432c8b610cad136e6148c2b09b3154457444d3993e128c65044cb997a32fc30144c9995a2c8465744c599b2336c260c15115cd12f666584ad199912e66468c8b163a319a005c00b18fa3222005c4d909b6135c62984d5188a134c61a84cf184e132c25e84c1098a132425c800b1eb63d645db400b80162f1225cc4b917a513262648bdc898b13145f544c189822fea25ec4bd1815132e2658c1889b7315463244d989ae13542638c7718f2319c62a8c6118a2310c6188c29163230aa25fc4bf17be12345f044bf897e2f8a26bcc470956312226ac4c709a630ca263c4d509ae131c26184bf180a301c5ff8bf317ea2fbc5f181b117c1135e2688c1489ab133c61144d389a613442658c1689a7133c61244d1981a000c60744cf9836124c60e44cb897a131c60444bd898212f45fc44c1898a13045f444c5899213145ed44c98992132c7ac8f571769132e0058bc2899312e45e844c7897a130c5fb44bd898212f45f344c1898a13045ec44c5898a131c7ab8f551765131e0058bc0898b12e45e744c3897a12fc5f244bd898212f45eb44c18982130c7aa8f531761130e0058bbe898312e45e644bf897a2f5425f84c11ea23d3c5d644c180162eea25fc4b9179112f625e84bf1ea63d445d744bf80162ef225ecbcb09732b7c5e3400b95b62ee2004c00916be002a25bc00916ba002a25ac00916b6002a259c00916b2002a257c00916a2002a003c009167a002a002c005161a001a256c0051616001a255c0051612001a001c005160e001a000c001160a000a251c0011606000a249c0011602000a246c00115fe000a241cae115ba2be2240cadf15b62bda23fcadd15c22bd223ecadb15be2bca23dc00b15a60022235cacf00151176565800a88b72b1c00544379586002a217cabf001510b655e800a88572aec00544259536002a20fca6f00151036536800a880f29a4005440194ca002a1fdc96100150fc64af800a87c7257400543d992b6002a1ddc95900150ea64ab800a87471fb4003437f8fd6001a1aec7e9000d0d6e3f3800686b31f9400343578fc2001a19ac7df000d0c563ee800686271e9400143118f46000a187c7a100050c2e3ce800285d31e6c00142e58f32000a170c79700050b4e3ca8002859b1e4400542cb8f1a002a164c61b000d0b1e30c8006858b185c00342c38c2a001a160c613000d0afe3088006856b183c00342b38c1a001a158c60b000d0ab630480068553173c001429f8b9a000a141c5cb000509be2e3800284db1714001426b8ae2001a134c56f000d099e2b6800684c315ac00342438ad2001a120c567000d08fe2b28006847b158c00342398ac2001a11bc55f000d08d629c8002846714dc00142318a6a000a117c533000508b62988002844714bc00141ed8a52001a0f4c527000d0796292800683bf148c00341dd8a42001a0edc51f000d076628e800683af146c00341d58a32001a0e9c517000d07462748002839f139c00141cd89ca000a0dcc4e3000506d627080028367137400141b189b6000a0d7c00709b200120d6c00709ae00120d5c00709aa00120c4c00709a600120c3c00709a200120c0c007099e00120bdc003099600020b7c003099200020a2c003098e000209fc003098a0002098c00309860002097c00309820002096c4b5001104ae259800882531204004412788fe002208ec47d0011044623d8008821f10bc00440fb8856002207cc35b001103d61ac800881e709bc00240f184da0012077c26b000903b6134800481d7099c00240e384820002061c23d000102fe11c8008816b08dc00440af846a0022052c22d001102860988004813f04bc002409d825a001204dc129000902660938004812f03c4000408b81de0002043c0a1000901b604f800480d70274002406981360012033c09700090196035800080c701a4000406180ce001202fc0650009015e031800480a30184002404f80be0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x131c62e8525097231ba005c525097213546398c87001632723f3c4c519c9132667c8cf70fce339c2648ce88fcf133c65b85370ac214be2628ce2899f14bc3f38521190e133c26a8c748fcf32642908c7d190914862678c7118aa134625f8c58899f12fc2638c5e897f14843f387e9099e13443f284be8fd3136c61747e78f4230f23f2cae317fa01745ff47e39b56001c6d647e19bca00146f347df9be61fec6fa47dd95c63a6c1a88e9c8f873bec51a8efc8f832bc478e84551e35148e79e84b71e7d135e7a280091e8d13562638c6309ae1e8426a8c40898f148c3e084db098d1f063d08c3e8f53375c3ed8dd88f4b178c36b47a395ce067402685f48f4330dc2ae8c388f3f322c646879d8b7e16e4241479b9c4638d471b8e291c5638745a48e148f3313c42d4418f900624c4279883a83172b9c0c5809b031d1e5e27e89310ce11e5625584808f231edc421478f927624d457e478d88aa111a3c5c70f0e1a173a3c2c00104f61e123c4c3a309051dd643b87748f0f290c5138a1a8f0b093412247838a921b823c0c6dd15d11df62f186dc8ef7279c4e647799dc20ef4771477590fa120a3b5ca2d14351d963fb8a2b14351d6657482b3055a1b623a8caef134a2e444d3471f8e461c7c3254727916e2bb236ac6d515d11c8e39187270b9d115622a872d15dd110e2218af08e6b25a44b5847e8cab1954572472d94fe2ba2395c34d06351c8624f831a8e3b1f64476471b9012203c23f405d80ba2b9a1dac3b5076e120237cc37906ee11f2378caed117a2e4445f46cf91722bb2365c9a115dd1b262dd85bd15f91b164eb89d313a2275424185b50b6f16dc57e46c39dc2276477146bd95da120c2a08593117d1aee08086368d5b088409a81f8886710d421981ee8d5717042e18afc8d4f15142d446a38d4e1a8c57e46a58ffa11fa34ec48313c6277457e469b920a240424146999646064234bc71b15f91a564ed89e115f91a3e4b8896f08fd032e3ff883a80af3454695402581962b8a00cc01900ae0094347469391822bb2348c36105051a3e3418ae686b723b45b788ea806700cc1ad85a68d1b099c12185a68d170f0c57d468995ce065459285f48d0f271c5ca89ca8d0b192c41e4035806a2b92341cae304420332340cae5006200d438245d98bb2174233fc8ff15f919f678584b31e1919ee59a81f08cdb2b8c10e80cc8cd7086c32f466386ce111a330cee11dc6279c4f484828c732b8c11380cc8c670334571462389061edc46040c795c62c6c063462186362d2c18b45f99c8e3962257cea7095e3aa2172cf2705c914f65718221018d0bd62c988e6803300645738057004a0bd2288cb4d088913361b3843e862720f4436864f0c450bd6282822115c500a6014803113910ba63368f3085cb19b479742bf85ea2bb2141c453088d072e1898638838f0d741d188388387070c0e38ae8811b2b943b1808c80bf096402f41c78e1a1c1a060c857109e20f2046c62d006d017e3e08aee806f2b9432a82bf0ca500a60148ae4806709840194035858a0b04328403385ca120a018c66b15c900a616382c30ca1009e4a28931063100660188af115c603042ae8033006a017c01b802700520094001848d15ce06542fa8b250032072c0e3828315e2254c24b8af115ca12345198635011a197a141ca5109362b9451986350cbe1d8c31686110caa0afc14142e58c660dfc41c42838fee19c441e8a1b0b9e0a0c174853d08fd02365728763011a150c574408d8ce21f645728621011a2ba42ee863280632b8c4a98af1018215740198ae5006a00c402f8037004e00a40128003091a2b9c0ca85f5164a0adc2fc87d90c62143c28884cd0d5a006433187f70c6a197c3348660811b23ac172847f0bae2ba200cc01b0032003c006808d023e0244091c42702450bd617a8b4105ed18ce13086328cf3120c2e787f30f5220fa33bcae7082617d233acee107723b8a339c84910a620f2338c83b173220e2337c90315f919b679584b51e5919ae15682b10ca119a64388a391079199e13584828ccb15dc2d4466389362bc2119c23308fd19865728a330ec6184431685a70caa0afc16686aa8cbf06dc0f74635926218d20cac19515cd19763b68ae88c9f099c16084828c9721bc4388afc8c8f2514498831a8c7709a42414639850611fa1adc2690b9e120c1ad88388c6f0e1c5a083888c6b24f44a28aed05a20c62319c35b090518c64308b9910bd18963b186148c472b94328883d058a173a2ccc59915d918865788ae50ca6189c23f87f310761ebc3d88aed15de114c16884428c3f1fdc50c461b9556200450c4485896a1212308cae50ec618b4308461988822bc230bc7af10751856498857d0b51184e2ae808c8c232b9427e8a330ca5183e13c827308f9154e24185cf0f9a219a03cc0790aa62bb2306caef07060e2c04f83b50901182e573811b081613822c8c2850b210d5e471835711d118262fe847e8c0f1a7435185928c0b128c2eb86290ba1180625181c30bfa17420fcc1f9167207ca2ffc8eb172e23a22fdc8f5150623922fcca5d0beb063c57345f38e3e1a943c945e98e3a173a2efc863172a219a2e7c87310da120a2e6c499037e05540f745cb9022293442f45c989f621cc41f45c786e21716233843c8b2723cc2c945a386660c642cec2db05ba11f22ccc571117a) (ReplayFast.packedGroup 6 0x2ac43e2409584560252132c35504c9024e1aa809281070d54041404786aa011a085c427021511c62398470821311cc084408188e60202237c4a908dd048625481208613129c18440e9894e03a203fc4a700fd12fe25f856089b712fc64084db0f42324a293c4bf0a4e15ac641467d8cfa1f02492c67d124924864908924935f3b7c77749ad9dba3bba4d4cedf1dd9269e76e8eec934b3af476749a39d7a3b324d0ce8b0ad1267e7358e7c933b39a473e49999cd639ea4cace691cf5260e7238e5a92fb392472c49759c4a38e24b6ce271c7125867138e3a92bf157c70844e99b1213a24aecd8b09d1256e6b08d7492b3357c6ba49579ac235da4aacd351a95002e0058d22929f002c69045619902149a25fc561097e316a2b0cc5718d9135e79a84d68a6f3ccc26b452f9e663ce2267c4cf1a15146e2678d088017133c0058d0c89a3146c67844cf929e14bc2b0853709a2133c65c494f8a3633d249ac51b19e5135e79b84d685d33ca417447c19e321f02492cf170f81220678a88808cfb3be433e49219dee19f23bdcef50ef51f76779877a8ad33a642b445679d2e159a257ce95095e1f7475044af895e3ab2429ce170fc31ea4701455f9baa157a2a8cdd30aa114d66e885348fbf373429947a98ac61f7c3f08dcb0f52376a3f0c7e11bd11f7e3ef8df689d3366c27445299b3214a228fcd970a3d1f8e6c9851c8ac7245c2b187e31b22214c6d047e38fc636ba48bcd7b122b359c485cd510fcb34ec3e1cd290f4f344c29cccff0a63131467545279922136a262c7a1098a14e42988cb1191e149a262c4c519b91e8663f856b98ae31a2261cbef0985148e5f684c289af15ac26b85231e85135e26b8f4a8ad715ac3d085231e811e8626b8f488cfb19f478487c31e0119f633e8f108ef71dec78387c31dfd1dee33e8f0e8ad315a43ee8ea48ad312bc75845678ace1f747514567895e3aba2b2c5650fba3a7a2b2c4af1d55157e2af85650f52378a2b2c7e11be1157e3ef8dfe8aa315442af87a91bc1157e3f08dee8aa31f7c6fe45358a6a15443d48dde8aa31f846f645358fbe37ea299c5330a6a1ea46ee45358fc237aa299c7df1bf113a6274853310a636a2299c7e31b6d14a62b4852910a6369a294c7e31b69147e2b3851f10a6369228fc7e31b6514762b2851d10a6368a28ec7e31b61146e28d855f09a232d429a451b898a338226dc4db0aa214cc2948cb289b7131466f44c38a3e1e8426d851d0986146c3f245e78bce2ba2189c267062511a6234871c81ef128c0a5811701ed1b263e7877a8a83000440387d50f4d14ee24985410a751aee519861e86a31aec1a88ae28d77242c18e436589460d9407e80f68cc72bc422986628bb3128c2ec43b795de0edc35d46c593a2274c36486c4848b00041268363048924264a58953063d1a9e2ba86a6838706dc0e145c7944e290450d45038b8e2bc20e3c35d0746140c0e345098afe1ae428440cd95c6018402880cc8dbf16ac5b585b08dbb07c459681f4888b2ba436f8b6d0db911065788445169e1102223caf1088e2ce422040c7818e009231bc63715dd24062228af0887b10f457848f9888e2bc236dc6db15d11b6636c8ae891c31b7c5744793800e1e4a32dc65b15c90bc61788aec91b700043d344b3896629ca46bc9a315dd235625a8a9e8fe300143f844b1896e12c22b9c4ab0ae522fe45f8aec917722ec57648d38002091245ec8bd15d914ae001852a87070e0c57748d1894603da177c2ef15d90bce1798aec85f30be457642f785ee2bb230ec4ad0c3901be249806e918f1234017419183222b9a138c00504e10e2e1c58aee87030e045774387870e2bba1c2c38515dd0e261c48aee886312cc218418d831a2b9a0bcc17915c905ce0b98ae482eb05d4572417782ee2b922e8c4a30ba108ee003823a918b269457748c1934e2bba32bc65715c919463288ae48cb3196457246538ca62b9245cc9a915dd22de25b8ac48013002456846d78dae2ba2296c99f15dd03160628ae2887f10fc5784521892614ea25dc0090975140e5cd883e8087010c2818ae489a314b42908c950972325c63e8c8118d63154268452198fa1482457c21d03f50a3e736869b1cdd05c60b88ae485130a24147847c91571d742a785ac86730ce4495831a82272b9c08981990329222e571822700a603121b5c36b08f912560048495097503260648ae2910728745ce8a148fcb1f9460045218a4232123e0c7c11e4122063e08f1e89b7136c61647a18f4230ea43fcae90a9a21f6574870f0db521ae7818a511e09216e6b187131ac91466574870d0bba1b7a18acae90e1a1b7c156870484b32bb4577825905a60c5428c48579cda23e47374855800a1202429cd9f044a3672426cd711ac6359459d48499c5221d4715405d80ba2b8a3c8c5cf0f22120a418c49b03f5064e0c98ae6904f0c745a18316904b23d44788afc903722542e2c5c515e12066577825708a60e0a40bc41302720f72408c80509ea20ea314c6290c5e11fa112c22515c51fbe10081f08fdb07040df847c8fd70d3457147e983b607a441c47e7860223e457645258c7a18fc23f44eb95de0d9c1f3838289ab123427544d38fee28ac42144cb95d21b7c5bb86da8993176c36b44c78bee1c3438044bd9132225c23f400b89921f9c25e84cb099e32ec269800b18aa))) (q (q (ReplayFast.packedGroup 6 0xc6453681c30bba2a742f782b10eb2081c1118ad895bf0bd41168559158217743868a9d15931c1410385ef056207e40a68ac895b300b40fc4ad195ca2bb43118a8103862a741118ac78bde1d9c3258843107a1ebc5634acf88d20cbc5738acb95e22b2c10086ad15c52b2e576846906862bc45678acb069a2b8a567c43f0dba11641038a9d0c452b2e18b8859851a0a1c3f64469863a2d1418c4315862a11a421f8859062a21cc2348ae70dba08045218ae490b32bb44de8aef15ce1b74103820115ca13ec51e85e30ca613040f7822115c511a618a8af1037e07042348abd065e254c18c8b450f8621cc5738acb15c62b645678ae510e613ec519883d0ab61f4c3148a1910b22a7c23f85d70b4a194a567ca4d10d12b2e4a98a8f0fb2238a234caed15e20c542344a698d52194232bc6510cae081c26081f8948713ec456446990e62b8c573846915b22b94456ca330b4320f45c6883e8b3f151c290446989f62b9456c8ae2862b11a455e832f12a60c64456859f168a254c57881b714862dbc2ad8ae315861c34573870504422b642f782b1055a2b94519802d03f2081c2d0831494872bc40db8953151e0d5a456c43f15ba156422c89bd150511a65788aed14860d0c1a88319159610f454a8a6915e2290c1a18319159610fc22c843d06a22bb423488ad0b262b9c36e8407040e2b3c5724a6994d215645608ae70e1a1b74382820715a100b6572802d159313045644ac38ab2173c24187cd149a21a22cfc95315be2d144a98af1036e2a3c1ab85590ab62b8c5708ae715b22b9451981b70e1a1c142f78ae71586081c10083150b3e1a02561c2210d5a07e4572802d15852b862e784830f9a29344344adf887e11644de8add1506156256ec43d152a1f644714ad984021ab21abc3570e1e1c0a56bc5cf09061ee42694ad58f7a164c3c88ad38a9a230a568c2ad08892b3e2ee86d695970d0c1a88aed036e2b9c5718221151e29a42ac855b15821c3438285ef05620ab422282070d5a07e4572802d098228cc564c7ed0cae0004563c4f508fd29b65768593117623ac2a687cd0905290e5768acf15da2bc40db8ac715ce2b8c1108acb05ea156c5688af1036e2bb45718acb05ea15642ae8ae7044229dc53d8b6d1592254c4a48951119e0c7453288bf01561edc35681f909062b9418a8a3314da1d9c5214ad18c461c3438285ef055a111410386ad03f22b940168a3315852b3e21f84590c462b9c36e820704022a72521ca4315f90bd6534870317261c3417a4acb95ce2a545b7878d15952b3638785590e052b1e57881b715da0c5c4a98ae715c6088456486230e1a2b2c5b7855b158e1c12565c6230e1a08845768a810386151c563c5ef055a11141038ac6958729b43f68ac3000211fa564c22115e206dc22c8b6d11f22a5453485590ab62b0438683150e0a081c2f78ac78d5a07e45728a3314da2b0c0a6847f158b00043f64ac3946613d431780c114a92b062c984830f9a23b2530c4f9107a29840f48b690b5d2afe2a18520957b0cbc18e4abb8d960b0c45c4ab983de2cac0fa4ab589f620f4558c1ed0ca92a7e27784d4953b2b942ee84450e192a6e51587bd153320ec0ef88428c472bb42cc85930a9a188a54bc59309061edc45f4a8195021662541caef1456258c52f435786ae1c0c386848295031d640e14a7f87d2205a53acaed0f7a29f43674a7389fa28f441d43fd87fa0f72538c93d09fa29be2a7876d0b5129b60a784c1143129a64748a690e0529ae0ff821503f129a6386859294cf2bb424185930a9a22fa532cae304420322531cae3043a031222cca8108b22bb2530c1e903be16aa121c6d704861e0252fcaef136e292252eca5d0826217a52dc1bd03761f0a529c5f70e091c66529800887c70f8c2008afc880f06dc39644018802101c50c417995ca05cc58f81788e2b173c38c871494b313cc26a47c78f5a1f1c46d4a578c56189c23f4a5589ea1352528c13311a1176631385d8949f120c2e787cf10d1292657788b911821ee4522c5e1090528fe460835d0d9528e63c585cf146f178436c4a0b92ca259c23f49f38f62236a135caed0a9a1b6c13588bc93c31c1c5be8702937b114c57849b793aa26ce4eb84828d332b9c34c85f4922f18b45168a2086d70da41b549158496234a485c039026e231a348c69115e1214e08081768fcb06f40dd847c8fc7093c46947e1822e23421bac37506e611f23efc199033a1202396c21b040204d40fd44598e5a116457747c58076054c4634343868624fc57647c385220a4c23e47158c961c542e743118fa6236a185c30b0622270a3e0cec31da5159675b8e930ac91ea67388e808f4f393c73147a19c9e397a2f9ce2d1c8117b67028e188bd7381470f456b8fc61f7a2b1cd691af915866b48d828a7334f46a945339a7a356226fc4df1a5514c66768d06896f12dc680452799da340228ec51310a638ba289c5130fc2386a289c51d0a2614cc2b18dce8a3b1ea470345138a26147448b8d948a27144c48a8d7e8a27144c4858d6a8a27144c3f28d548a27144c3e18d3e8a27137c3d38d2c89bf137c29c8d1689bf12dc2988d02898b124c009856d09bd12de29384c519dd00be007800d091a0154307802e89531d9c00385f2894f1dbc25b893b147e29ec562447394c617b2213ca970bd50d5655a85128457) (ReplayFast.packedGroup 6 0x120a583cedb135e2bcc582cee91dd619d47688ed496071eac46d41a79a1e069c688417f82fe05e256fcae90e1e153425f4add95d21d9c385844489b7115c25844bf95d21b645b986da897312fc25c84da881b103457e4595840216545744ad99a1e1a846884acb9a1e0684688403f95ca12043ef803f02f12ac60f28654948713ec5588a4295932b942ee86a10cb12b1e7628ed4958734e46a04aaf90e6290a540c22103e529b640e86ce94cb1c0c15986fc94a71ebc46d49f7851a0a1c23e49bd842e07ca431c86317262192475c5d708fd22d6100813503e5219e7268e508f67371c02f8dc88767371c3df8dc887630ecc1d8477d91da08fc47144e38e16138a3acc4830f221edc32bcb65108117263868a528b4b1ef426945958bc62b922c6c20115ca081c3be8ae885eb0b0c3c0407580ea2b8a115c7350ec901d611080c4805b00b4115807508d20bd457344e38e222bf2216ce651ced0d0e2ad847e85eb0ccc1978b0515d909661a68ae280eb08ac016807506862b9c199831904f60a0418e89530dba081c1008ae904b2254c0f681d903be1f6442f89ed13fe195212cca4d15ca218c43481d303ae141c12c87d315c627dc110865b03de175c0a482f508fd0d0e0168af10686254c55e8ae30b1a2bb21a1c02d15e208ac21f807515ce1b74103820115d22b9427d8873148628cc576845315de178c32881dd03ae27fc43142f5892611f212cc1d716062b8a11bc221029e07ba115caf106ae08ac42c8317069a2b8a115caf1005a0d0c573802d10e62bc45748075045621cc5788a4315ca2b3c571422b95c608845678ae509f628cc2e4883d085a08dc22d89ff155a2abc11582f503ae219c12c85e30b4a0772217c0591215097e12f88d286af0ccc18c828104f61fb21a1c953157a2b8c2c68aec85eb2b945838656846f1f64434402d805a11a41978ae915962b9a016c02d06660c7418c8953050209ec2ca8ae6805b00b457342238f9a23b41bf8868838719242c988e880f3087432f402d805a1b74103820115d201e44a98abd15da08dc54e4079805a10fc36e8ae908b208041038af1087a2a5456e855900f22ba454e8ac080f32bb42298a82805b2b9c5788075005a06dc5748953062e2af418e84e315c62bb41108acf15ca28cc03c855d16de15642ad8a6480f32b8c5678ae504422bb40db8ae905ea2a54466878d117a188c2a38a9d03861774103842e805b2bc40db8ae900ea088c576832f063200b45788acf15c500b65728a3306ae2dbc2ad8ac315c61c342ee82210e0a17bc158802d03f2081c47087810cb201e422c8629140e0bc43e9834286af2bc40db8ae9151e0d5a326c5cf09061f34434464996de156456043f1865e0c621a1c7b311b50c563dc883e84472bc40db8ae907e2088c1038a9d0b262b0c47583570f9a2a54241878d10fd088e1f88ae514660d0c18c8af1036e2ba41118b6f0ab62b0c571870d0bba08843ac422395ca2bc40db8ae906ae2a5447c878d0446114c57785e30f7a2b7c45a422395e206dc5748357152a1e345728075062a10b45c6822314da167c57181c30bba0884217c5ef05622b621f8caf1159e2b8a1a1caf1036e2ba403a8343065e0fc45788acf15c50fc65728a33062a2dbc2ac855b15822b8c54e870d0bba0884564431595ca06dc5748357152a2a1c546878d0c462a0454e81c30a8e10bc5634075862a0ccc18e831915ce254c5848af1050209ec3f6843f0dba081c1008ae915ca0fc41408af104f61fb421f86dd15d211641008ae512a62c2413f843d152a1c643248b0d145a2bbc22980748c932bc43f6843d152a1f6447143f195da26f45778a2d0bc6077426081ef04422b8a18ac31515d1077632981dd0cb101d636e820115ca28c4513855d15d2081c0c0818715c608840f7814908fa01bc03c80a300ea1b6c319864d0c921c44385805d161620943ba88bd07e214aa586caf10fda2b8c11081ef0982285c5d58a189617289c5188afc96130a0413d8ae70b2b2bc43f6843d0dba081c1008add0aba15642ca8ae9152a2b0454e459595da131423e81490b292c1e5b98654960b1b74103820115ca13ec5198a4303da2b8c581c655044213040f74b019d922bfe76c8ee88b2b07bc1108ae28b1b21cc5218ae7159e2b9218ac58d062a21cc5788ae315ce2b3c57284fb1466165441e4af9869a0c5a57bc7d9149a21a257ac7e709012bce49087dd05d2220429782e50a6d2b465178afc87630ec457d4acf84021ab22c6cad1157a254c5798ae715e22b441978319036e2af44a98acf062a163457882010d5a2b8a2c6cae514662a3c1ab822d15862b8c2ee870d04421c142f782b1005a07e4103858d11c12bce21f8add137a156421f845915052b563e987b112d2236a45ac59315aa23ac45a87cd0db22bae387848295c31c3c2b94adf95de070c2f08ade95a32bb45738ae115ce2bc456882010d5a2b8a568caf1036e2b9c576831515ca129c111895312a20c5c18e8ae3068608845198aeb152a2a1c5b7878d15a12bae17a855d045a15645324ae18dba081c1008a9d046f10fc22c843d152a2bb42c9862306862e341a888bb15ba08dc5604adf856a14b2532ca650f2202ac2ee870d0eb307e438285ef056200b2111cae515e206dc5768a3315c6088456f8ae515da2a545438a8d16de1e345688343171a)) (q (ReplayFast.packedGroup 6 0x30263598c08902b2054409847e98c328cc5964c5f8f7a28ac41d4c5d92a6252c18e4c5b87e60fbc57d4c5983b6120a62bc54f189d314e27c884098a31be44694c4f8f7a29f44614c4d9d0e159a625c973087d31066208aee989301644634c47946613f441d4c4584422b9a621cb2d090531064db85e111ad133657284f1099930fe2ed85d0987b27543e889c6969304fc44887d7169130ee578849b088530e653d88b6986f174c38688e0986b0e141c58103146a194a11fc1b7047d30ce588847e98630db41b7847c97132ba45c486d6985f13b426a4c098a8e3022616c34d06452de6571821d069a0322588c14502621ac45bc4a738f7a29ca012cae301922c440124c2b8aca268a613c13716d50c16182885715d9135e75f8e531cce39dc74384d696272b8c0648b130c65245e4b18a4d122d2f6673984af97b23a0c25744d78ace2f5c76484d717b212bc6138e8298532b8c02d853c96c316b45b085ae97831b0435f847e935f0b1c24143059cda0c1473740db991a322c06d8ae289af2bbc75f8ec51db626bc49082e909ae0b944408bc10fb9309e7398e5d1cc1309650587ad11b52d2639a87b511b51ea67148b491c55148e3d4852298472bec202819f0be9200e40985248d4b200c3524c2180b62b9a600cae7029e300260fc5810afe1a3a60ec63d12e2285260dc92f1251172e3ec85ca88b311645744c198d66156c55f4c1795c608740644515949a145260ac5770a861acc604413d827a050423e4c138b0a167a5c4cb890da930466a6885b1aae35b25decae509fa2ef2580cbd71601303e77487dc981b2ba43b685189817226c44e847e981322742ad8520980f0b5c1258273164921366b9884d1a9a355a532c8c708f91de627884d48e4b24c427e85aa8d173b8477187790d15199e6b187251ac9179653287030cce239a081c1030bca2b925f7c3c50902279c5f74c059cee3ba47438ed90ace300e5eb8ec89803104c2704bff8ebe28ec45b4bfd93221b5a5fdc5810afe11fa5fccaed04aa2c5a5fbc55d11c503fe57480fd01fe2b943ad86d697eb252c4714b1795da0be458b82f296eb2dd45774bf38eba2fc62a785a896eb235c5ba88b897df000c2414bed8fae236a5f5c04d165d2fa6263848297cf157455f4be595ce0644588819282e705cc1214be38ffa27ca5f0ca3314411c764a5871c97bf1ff446d4bdd844a1c125edc9eb0fe12e6e3e888e68ec3089c270462589fa18922f3cae5020605d20b9c75b0ec205ca2b7c50500ce0312081c1030bce2bba119c4970add073e0e7830f04652c1e4248e3095e7210c54c837f09050f7e1ef83fc95c3034c06a8afa934303cc24044cd95ca178c5168652815f2bc422984cc814b02bc05285f48b0713e42c4858315c2120a4afc93912862bf245dcaed0d2622ea435c95f10d62c1a4afcaef10d63b6c4d78bc115e524d64358af28acb2e6c4d045238a462e6c2b244af973612ba273c4e7126915ae1d9856a8a6b0ecc29a45518766154228dc3b312bd144e273851a89a3139c26844cf89ce133a261c4e70766130c289451d8986139c1d9851d1c8112de26184e7096d12e627384c3097125560058954924321ac490467d90d619f2492c86b12491dee435877a8fbb21ac3ee49a58a4626924d1c5231345159e5cd85668ad32e6c746856897b3148c75c4bd78a463aea5eac5750af211fa3dfc943116d017e3df805f15d92f4e5778481076a09541c24bd18292053423e4a2382aa055c23e4729944628a457e47258e521c942414bcf95d21abc5e6c70f09952f2e24189b70f9e2722529c7d514a52e3645d8b8d11792f26205811909c12cbe0c68b2f03292f1e13d828108f92f162ac88e697872bb419782be97831b0c7744bbf95ca13c45dec76d0ca52eee10e81f489bf130c27384df19f92ee64068bb7929624a25dac86b1db62c144d789250fba2ece174888105ca135a5d8c6ff17121bf25d7c7f90a4a28523fcc7f30ff211fa35ac6b515d12eb63fb8a1a973328ac50f494f92a6252c310400b89ce253c5d68cfb0f662e640054bad8a36002a3d9cacb19cd148e75989731d69139e6568523195a32bc3d984e715d11ece0818ae48a472bbc2f38cae8987130c280852287670ecc3d98aec97373a444a28e8e89af3cec26b4b9989a2133a54bca9715d922d611088b4972b050c5c8c40907b9106e20d840b14312e160a78151142d214e0cc88529707014c5714b7f95d214fc43e4b7b865e0c8a19ac37f066a23925bcc47f0d1e17f43024b738156028c1784b71952a23e25b5c039118d2da62eb865296cf2bbc2418a490f720e8c42142f789b2153c17b4b5f96d216aa5aecaed0f7e153c367469396d61a4a5adc37f06b222ea5accb4b16d228da025c0190096231a5a8caef15d2061c0d585e114920b243c04b4d88160f7251bcae90e1a28da5a5cae90e1a17843c04b458fb2273a5a0ca3510792cf63b487710c952cd657284fd146618a401b4b33849e2c92596c83d06b220ea595c50109fa231c0a08ae4964f1dcc3b681f3026a2b92160c6d705821b6a592c25d11a52c8e5158aee96430dfc19a88e6963b00f44634b1b83d2077c2d34125808e0492224c44b08912c6627080970f850c562e7831509051d662e78758961b173c584c4830f72210a32bc657108508fe23384488447238c11188ed047e) (ReplayFast.packedGroup 6 0x2ff42058ae697fb2ff43ec8d250e1e1c343c5886310d22b8c6af82d1152e13e40ea8ae70b66169c5f78bd5094616726afc3d307a231a26acc45305a2354a6aacb1b0b26120c1ac88be97fb2ba453e8bfd1a9d354e1c5838f11f135461e783c907a60f4440b8ae69a9f2a3c4b1871f8fb227322f4c71f0bd2192a024c049118d026e27c809b10c52cde57888f9166e10fa6a4ca9118d9185630a83169a7f2b8c1a683169a7b035c1a680c69a770b042cc4d358ae233fa327c5710c9d34b61a683169a5716fc2d34d299a4a2bae3868aea805f00f401748d181fa2342693c1d510c9349636d844508b2326a691c03d1971348608186d69a3f25bc3f94d1d925e2aa42be8bb69a2f2aa42be875482530e0c09483868a3b2bbc578844b11f204741c544c399f2342c62a84c30be61ea428e4bb39a1a24945d94d158a7215862b0851e9a2701742704061945a2872027c04f00c21a223d4c7a91c2934367918a911e49342e71e8d0b1c7a225471f4d0b95da0b5471f495599f234c44aa484d9aba2132684cae3076a15bc1a3834f0761341e574886d10e6173c2a48d0399fe34062d68b630b61096612c862085eb0b2417a47e98fd207a45ce88408c9f1b4445585a903b6193a09dc13b15cd23ae27888ea99ff1b5c32786da8fc303f43f04cfb95da1edc66a4cf99a4a1ad46934cf795e2114c168843e99eb2bc424b82d1015d33365788ccd0879310e7728e611daa39cc6214cf38666337a678c05d19b520366018ed8900f201c406847e99cb06b40c489b713ce2bbc1f38ce48ad72bbc4ea88b889d72bbc12b84ea8ac7158c2b54cef95de095c229838a99db1e842914b7595de27545ba4ceb8f9e2192672c45304ae0d9c1c54b47843a2ae218fc31f168e0c72671c149029a1672670c34d0635337e1a6831e87e3126c1f84ba591ce2e944724cdd88fe302c46d4cdb8e36218a66cc2df062d0c8649889450641332662a8cc89943350c6ab8ca099af31047104cd595da24f42a7872699a7114c1b380af166e23e25efc89b17bd3346197831c999f1ffc402847e999b2d4c2214ccb8d6e1ae423f4cc998fa12e250eca1d173e286a397c7730e5e07c22e8c63d0ba12e5e4e48b971395331e0a581530b390d161a2832906350cc61938330910b138c08188e090f738d43cd8e291c562214704887b0cce321e28f8d6d1b01310e2578ec491fb21f447e452981fa0e0a036c2f100da0be228fcc870a3d13a664389571aba13a46b8851b1b0a25d429485f9188226547108c2b1c6a269c7228c43126915ae643856a998b321c294495d990e2572661cc8709d1130e64384c28a3b321c28e4cc195de114c1b0838a997f07e45784cbd8d46194204dc6db0dae169c0ea864e8133026c04c81769977086c0f74cb980a6231a65bca950a2932d611b8ae6996711442584cb180b22caa657c4fd15c92c0649e84fd0b5125f67048e230f362584722897d1caa26547328c2b1cee269c6268b01126932b6571805b00e932ae4b58c3e958735c4426885b15852f76574878b0889044608e8111071119ee0f9867b17b932a62e7879109f61682653ca8f0ab631b2652cd0f0d523442651c7cd11e60d6a442ce29110a38aa650cd6f1a6e14e24d7c1dd135e19625d3c9c3174e271264fc3931da132767708ee313d232125b2c65b16ca196264dc3830207040c5744c99831206b454b4c97800a120a59dc593167615642ff4c95813e0e2a649c7730dad2da657688f316d13246319855d0e01155e0a8866a8a77155c29d4c8f8bfa17422dec5bd09f2169a2ddc5b50b761982644cae3069a015446380a70a092a1654287110e01321e6c787731b19133e2678cfd1a0932167708b5b1dc5320e2bc8a589903125c63fc2d107e114b657785e30f7a14b45d386ca98f3275c57689b70a96166263bc1e5090531d612a838091af2bbc46b8b8f118131ce0cf819b15f531c62a2852098df2bf43888a770db531b64718ba111c931ae49187fb063131a64a983169703287c5c08a1498cb127c0a781fa98c71fb461888d0988739547748e651db239dc6268c0297af33a42988ae51a32346c5658cfb0a4d2eee100867b8cf607ca5b5c34d13ee1882545ca8b001123f616084828cdf23f43374b698f7622ea59dc59309061f44476433186622bea4adc2411885255e4ad89571ac635946ad8b3b1a992a766188453088d09062d582410b5128e60db8bba934b2dac572848d118e11fc0218b6893472a74574456594722ba22afc5650abd15a62b4855e8a6b15a44d1451f8a3e14d2289c5131a39133e2678d1e8abf2f5c4d2455197ae3b2a1d9c5510766157c7094c578aa2383a620c5511c19159e74485668ee71dcc5744c3797f607cc1108ae2984f061c6204c258f963092609c145182509ae1358ae896670a1c1678b32979324f462b4b4982de2d22529cc3715d1214e4298ae48fe71fcc529459582962f22103c201040e16543294b5996b22ba2603c36316652c9e3ae8b2686af2ce41ab4ad58ffe2b52203c49b080d1f1614287c485072bc44b1897305062bba262c00d09892c460bd8b1097df014c6134b8d86e6301a5adc3c717dd2cbe5c68aec8d272cbc57345558d6614fc2aa852086ff0d64576837f0d262d6a22ac49d08aa110a56dc6b509821d140f7407b89b22b6c03d407d89b201f2298c4e70a61)))) (q (q (ReplayFast.packedGroup 6 0x329c47383a91abe25442c9843516162f841c1409f87920f3c1e8822f15ca0f54578865d15d2153c6ca86b509fe34940df8ae708262b8c11087d9162210441e9871b15be116462a86d3013e0414083812108de047c6cc859d091a365c029847f0d1e196c3498b030d522baa0e7c2df039e16144de81b514b932a64a8882497c3040c0ee4adf8d6a2bbc574854f0dae040c1c18453086a35dc4de83191a762bdc05b8b1a95631f4465a49fd9c9633b23e5c7cb160527ee3fb8be091d72b9427e8a33006d19162ae8c6c811708bc572808b0eda2ba227fc38b070e1164690408b81162b9a059c9530621022e49e841307920f3c1e983d507a22d342088ae90a9e23ac35a8d1f15e208bc5728a4d15be36546068ae30116104c1e483cf07a60f541e88b4d151e2ba42a788eb0d6a347c387822f15ca30346ca87d91a662bc4526810307060e1c21a83190166284c4fe864519520ccc2d440b39abe27ec6368aeb0dd232d2045cb8908b231541c5808b013e0414083846f1b320b7c168859d156232e43168221197e13fc05985a89b332a3c47c851d08d932d64f389c495bf23ac0db8af091d70f3c69983d1045e2b94574854f1b2a2bbc67b8d9916222b9c2098af1079229343ec8ae311d60b7c11b862d0d5e3034692893d156123ae1e783d115ca2ba42a78d9515de33dc20983d3149a10fc18c8459128a2e242ee88eb0c5a32d2475c9fb0b32224444988eb0e3616a419982370eb21abc56f4ab18fb22a3c5e289fb0b26120c45f88e706ba1ba44e249fb95ca13dc55885b313f607a46934d9988162b9a69fc7bd0e4d2f1647b8bc48d831b0469f4d9789fe32e45714ab195ca13dc55885b29a6734cc5734d959b2a2ba2699c92f079e0f241e983d507a229345a684130fb234ca6caca7d1b1f178c5c44d8d95d211fc57386b10bb6324c3564d8b8afa01e45714d7b96fa35ea53ac1db0b590c9e1a38327063508be53a8aef15e208bc16882df1ac62ba2634c54f099329f4264422f95ce31a41178af114ea0f3c1e483d307aa0f445a68a4d15de2ba42a78d8b12c626f454787d918da2b8c37586ad0ee6347a6c5c9630af215d45478d2b0fb217f46b0871b0b0a08c2634caf114ea2bbc5748c6905a20b7c6b14c6998d22b9a6bbc945125e0c62634ca4d07a20f4c1e483cf14ea2bbc578822f18d2362c6c683d5169a258c5748a7d16b2153c3ec8d4f151e26f44ea85151b1e08943718d769b1f153c5668ae309061ab456787731b1e34026c9c92f0b51364654d8a829b1f07a40ea88609b1b2bc41ea83d100f22b8a6c5c3d3079e0f241e8881715cd31a65788a7515de31a416882df1ac62ba26c4c71b046934fe2ad8c7098d329d45778c69079e0f241e983d507a229345738b4d151e258c68e85150fb20c5c2fe8953194e31b438d855915ee217c0ec87ce98d30f4c1e882b71a3a0c5a5a4c559136d236e2be8d3e845f08bc57341c3911e070a35ec6bd08fd0c464a2892f063508d63da8969062108c63da8310845f08bc53a8aef15d20f4435a8c690d6e15e42c2823112c61adc38d88db17a908be578822f14ea2bbc57482d105be358a117ca7515de2ba453e83c9079e0f4c1ea83d1169a1ad45788a4d087e10f46c4822f1a3a2d2411a4d8987a21ad411b8ae29ac7153c6b1422f8d6a10fc68e822f16930bac18c423585be0f241e783d307aa0f445a68a4d1a3a08d45d083190a9625143de8726845f1f6468e86b5062e0c6421f843d12a6251422c8a95169208bc6364d83927a1ef441d4d7f94561fdc5104d1d911e34726bdc189035a1f3a2b5caef0f7615aa46dc7b50faa236a154c7b50d9d08d64b1823511222a543ec8515139a0aa44db85850e3630ba63cc7d510c92d264b18c79152a1454154871b169211fc617c5070a4a30bc23f47cf936e273434387cf0bee120a6bac5cf19b534ae547851498f31f6454a8c7913991e462d084f90f21112627c8d2a809311842244019803201226b7c1d50b4d35866b0847e97fb15ec27985a894eb24f45788bfd079e0f241e983d51ade06fc574854f1aea0b7c21a82d10b3a29d41c18ae315ce32e40b386ac9aeb35bc35a83cf07920f4c1e88d751af535f6387870d152d35ee3fb8ae90a9e26f45718af715ce1e2c1108d77964e347a6bac3d307a20f3c1e4881715cd35ce53e8b589adf2ff41e88ae3046e2b9a6a5c8c70b3931a611b8ae2937b252c634421583fa08540f9440d83fa26f21fdc3fb081934ce405888f12962a3c494885f10d2238c50481d90c9217dc28a4d0d95e2112c22f88f891031c3c38684e310f2120a375c6eb0dd2270a172c88105c9342e578844b08c2240267cc44b089e2bea62ac45914fa0e0a4becd0b1a1a25f226bcd0d09ad13a66858d0d09d121ae686886a976b34345da44df99f2315426f49359a1a24d22f9cd0b0be5260e68589828bf3342c2fc44b798aa12da25ccc550971015e67c8056801733e40058d331a950ba668682e885cb34341724d6b9a16390a698ccf91a6134be67c8d2e9ad3342c7224d678a4a28826b2c93d0a0216a26b1c93d14e934764058d1c9aa3284c507875497fb2bc45fe83cf07920f4c1e8888f1aa22ba43ae854f0d5e347c3fb878b19b2254c57b4d618d1e17f44e14d1f899634925fecd1f15e20f3c1e483d3149a24f46a887f71a3a2ba43ae854f0d5e) (q (ReplayFast.packedGroup 6 0x33ce330897d850225f2264c4c915d133c62fe8d2a837706ec0de8bc697af2a3c6b08b9d8ab6167a4aaca8f12a92ade0d8885e826f04dc099847c94a709d41998cf3169e33824bec1371a4525563608d6091bf2aa44058a148cc30b742ce8c310e4516ee2ad868e8b6f35b42b045839dc23b8c4f28ee30cc216ec4ef85b68a3f3974730450d8b2626dc6d1848288e70b44286422d95e22b941168ae7159e2b8a224caef14561ef4365422d95e22b941168b4715c5109e229856d166d08b65788a8f15ca2b9c09a8a4d09362ba42a78ae3044207bc59386b5084e08b44b8893d15ca2b9c4b9896315de2ba42a78ae30442126c59384730d5a080c09a81ef0d6a08546bc8cc917ae34bc67484d1099e34c46a38d4d1ab62b0c6c28cc51a6e35046088d810a3e315c7898ec112aa255c66183b3151e3b4442b8a4d1de2254c48d84491cfe07040df849b026a1074614885916d60c6c18b8e4b1cba03e42ce868b1a4625f2224c7d9089227ec28b82c088931fdc52684490aba15642ad80750b9e33c2224c7d904422ba424d8b270a9e2bbc547893d08920884574849b164e153c2c18b1b1a4d160e2c988e68893169c27c85930b0606b464c8cb508a6279c58f442788921564213870d0bee238416187d9138920e64208b9d10711f864db89cc8a2f116458f4473983216a4279868e845b126c5728ae7026a2934574854f15c608840f78b270d6a294c11684490ab2109c38685f711c20b0c5cb4427951e109c3fb846b8b9e2bda224c6b509360884593854f151e131c21387f70fb22bdc3f088ee884f24f41a68c2908922cea116c6b515d22a3c116842708d62a3c37a88de88d7131c574891b045a109c23586b50a9e126c5478dd51bae238436d84cb1b92040c28b8a7b039a11ca46fc8df1385109e4a986b5151e172456684270aba237c03a8cad138601742fe8d74884f2a3c35a85c91baa1c0a116c91b0d6a2ba42a7849b151e0514097822d098e375438188e10db6132c23581030a2e29ec213847388e6220c55b8aac9bab254c6ea84f9173537562a7893d0b4e2e6c0f481d50b7e30a43fb886294a72ba42a78a8f127a30642d484f909e637240bd8a531baa2cea6ebc5fd0d621c026eaca8f09f213cc6e48d610bfa1ac43e888df1b85374e4a58af69ba315dc2bd847e9b9f06e423f4b9b951e2bac2c98b9a9b9b258c57784530ada312a6e5c49b037e21642ce831695ff269c57f4dc9999e0ea423f4771927a28bc3b84dc78b262f226e2c8f7117d1cae13a872a843b08740db8ab88ee31dc461c4b4789362d1a6e1caeb0e0137064b18aee968f06dc5a34da38fa21eec3f84b0f9b462ea2536c82314d905d60bb8b0f02e936fe5eb8d2e9b4728ac31e863f199e368a6ddc3b11b75183606a8aef06c233e43064dbd90b635b26ddccf9163d038664680e119152c7e577838b163e0e126dccae3083a101458a8ae10a7936de2e7886484170fd4227820a866f08840fd420b866e082c2584c6f86de30c44fb890a808301041fb8333178e0a9a4bece0112f90f565778a7d07a9291622c84531a691e5634788828c8709bc23f464195d2153c2e085c303c331bc574417f95ca04d40f0817e884f2b9409a8445020609bc28b8641084e190a2decaeb0b7a138a1e3c96314390f167708ee30cc20f1c1e287948e4704cc3914751948a1d426dac227018936ce57881b7093633325e5c1af031206b45e54db1878a0e2a6d7caa910162ea2287c05d0a1d36b60fe81fa9b5730c467b4c3f8aee15ec6c64b538d6230fa1c0c38716a60e026d4cc310f09369e0d985a89ad723f453aca750b512d6e4f48b5a98b316a462c85ac80af33a45728ae719fa2b2c02b4b07960e35aa6d2ce1d057936864b98da09b471cd46ce4da186c22e645774d9f9b0a331268ccd191a5d2ea650c8ba914290af67188d6a80af149c02b4271857a09c23c8c93d0f21367650d8b87143d366e51589631a4a2e1c50d4cbf8fee32fa30ec5f713ae1784386861c9b33015c6a14d9780ae14e26c8c5f713d21a1a6afc5390ac534ce4db89c89a53360428f4d2592c62e62690c9a718062bfe57f893499db0f141e384808ecb258c3b247918b9e1e42669c4f9107932fe4b18cbf149a2e1c5cc4cbf949a1d9265ac5930c9a120c2e78b930f6e1fc261fc5fd187d1f1602987c4995325bc3f943d18f7a28ac1e84be184321412509ca1315dd2b7e2e985f10ba11f8643985928e4706ec3f045e98e4617a2509ca7d150527ee2fb89e913891e962ee84448dd703f42ce465d94f629dc57e446f8b3a0c5a1eacd9115dd0f462f089aa879f17b42f943a98f5e2fb2117c47f09ea194a0e7c6b10d6611fa090c8f7165d041e57882d119a5027e5748a7d0f49022e045809f045e2b942ba85790d1e18b4526875313f5027e04f840b15cd027e574822f15ca0f440458ae71622153c32e8d9508260f3c1e487d9013e15dc2bd8815111e252c571847f0d1e297457b82371606076435a8d28813f0f441e9808b15e22b9c574822f15ca0f543358b110fb2073c5718237044207cc57483c9079e08bc572854f07a22bc432e8d950d6a349438584ff151e2b9c20987d907a6293404f8a13141a2b7c4e686eb14f6277c4738ca911c5027e57483c9079e08bc572854f01162bc432e8d950d6a349438587110a322a3c3ec809f045a) (ReplayFast.packedGroup 6 0x1fb410081fa97771abc5758444973314cc6de47b58f6a2fb231dc6af15d61b8229bc5e10c750ba617485368ed335ec5e54039982234a2016c02d0ed22a8c553874b00712d6649e84f317e51da63b48ae315ca2b3c5734b0f8a9a15642b94769805a126c5728769161e2b8a5aac3a5073e10f2587c93d16aa1ad40e081bf15d229f41e08bc916b2164c3fb8b0f15352d5655c822115cd2c3e5e3847291e72d5421f4769927a28ac4918aa1154a1da44798ae295ab25cc67b48f395720884573488d84ea30b2422c02f171a1fb23b4c7bd0d6a2ba453e8bc90a9e2d642c984f9108a223458d8769104917ce57486b70eba31a22f6c96904610cde1008135066d159625c852689af3884259ce35175d08d672e87a080731b045748a7d0a9e1d7401c418585a20cac18c417f8b3a171201ccb4b0baa1b6c38d870b046a11fc5f088fd0b261f343dd88c3126e07844408bda805b293401680390fee2ea45cc8b0f15d212ca01cc10d08322b9a016cae509360434526856510ae3bc467484d1099e002c6bc820111e61fbc5dd81f30d6a07040df8d4d15d234dc1128cfd10b6351468289591ab635c46cf83b3005a1064573402d9c2a21243fb8ad512ea36845cc896b1e2606145e38e011882388471a898315ce2b2c45a8d1918f6350425c8c1100ae34a429c8e090ac61cc42f68bb90be626647298e671cee30d473f802d189a16742b4803902fe135a0c2ca4d0fee2e644b58ad5040207cc11287ef037e1ad45738185121616740168c35986e04a2479c13b0fee2ea235fc7ed106117be57586d88acb2934086849b15ca24f42b28ae914fa1d742a78bc90baa23cc3fb8ad5161e2f5435c86bf0d4d1596526893d0f7a28ac5748a7d0a9e2f2447b85ef0fee30d435a8565146e218c42281d30b2530d65718ab904422b9a35fc4f91a0517be20c8ae68bab2ba435b84c88ba325ac35f85d50bde1742617cae91a6e216c6af4c279c021cc25bfca8f0fb22e9a543cdbb15dd25de7338e768f1f218c0e985a08e731e2c3258a77150e2352398c5eb10920af22cfc34715f512ce3fb85470d7229f43de8a2b0ab628dc2cf87390e62132c36b8b7f0e161c443c5897710c632d40e981d7108a12cc3c789510e332a3438c460d819e034c068860c984b2db445f4c198c7a362429246c18aea1b02609c59d104d2c9616d8b248d9b120c2c985728c9f2bb4366864e97c315e40978c2e95bf0a346444013802e004c631495d92e21adc56f416f827e05bc61243b392ba0eca5ebccc30765146e4ae851a8a5f330c28d42e985d214ba4c1cd6913052ee66b48e56975f35a472a45138a2634c2267c4cf1a612d4e6c38cc49667346c6974a9d9aaa2bb24b3cb1f186925566d58af0884f109c57847e9953a2bc2118c891046109662be82588e5f06bc64c472388ce32da355c1ab184d17660978c128b2b0d7c09c83e9169908363b9820c890f0dbc391420b890e082a202c96716a50f066b18aec87031ad439741db83b61fa21b1c3631665098e2ca8ae6845b1afc4b385fd0bb105063ed8262820b040c082402f828200ba086c22d021a15e4116810d0ea608b40868a4d0aea0e021dfc3bf0782163a1c0c68f12aa220a0c1c68f1b91043657487d90fee08b43558ae5021a060c5518aa715ce0e044a98af710e621c45dc8bae8703293411686ab021a060c55484a5080a2bc415c838115e22b9c2038ae487031abc1c04baf8d5e2eba5dcc40715e12ebe547835b167620943bb85c887032a8c5538ca9197e1f643fb8a8f070227c45eb8baf0b9217dc3bb8bb897af25cc0988aef15ca218c0d885a107ee30621c0c7f71b3a34ac2fb83811a5617dc3fb8d9d144a28d454787d9139a2a9c5518af1197e2bdc43189490a0e138c5eb86c90d2a0d143ab810308892f5e5e28482977327144f1864a975f21b4439859309062b342a68777165e29dc3254405949a08b465487d919962f5a1c0c87310da208c40e8a66868b0e0457742b985a233420c1c7f7149a08b460e8cbf19521f643578bd7025e36e45d78a3512e6348a094c92b176d043615c82b7055e08b45788cbf15de32a43ec87f70d562b9452686af17ae12340c18aa9094a0c5c10582dd0b3a30c407e8345025204345734129949a36745738a35083a10140944183845a293465487d90d5e2f5c31f848d05720adc1578af1197e2bbc3fb86ab15ca220c50c897315ce28d420e84050306126c578418384160ce46d18bb90b3a0d1407e812982522f82086c48d15ca2bc4577820b080a107458a897315c60d346ea82dd05b6167409980fd18c62b8c5778183021a141406980d515c236142c74dd595c60d345788aef041611a41948be108962c7c08e88f897c32b8c5708be115f536e62928ccf1431368e571834d0a3a36e26c2ccf9077e2c7a6c0c9e311a935d6168832f08d1255631e863f1b911aae1168a4d12aa15d42bc868f1b9218f43a9888285db1aac06341bd96d606f41688b6b08d20224176806e8f3b169c64c879c92ab29341168ca90fb224f44aa84f317e62ba25cbc93d17e613cc66545f18be22e5c16185d084b7096c4694d2790c62bdc02e895301893066574854f17aa1d743ec8a8f0d5e30644aa8d1f09fe30bc3868aeb15621ba45cd4d2395d2153c5ea875d0fb22a3c3578c1912aa347c27f8525185e1d5457586e31561))) (q (q (ReplayFast.packedGroup 6 0xecc19843bb951e2b342e485cf10c62bdc0d8850712a6120c413831d0f6e24fc4204331909238544ba8c111a6e31f425c88571da21fdc42d8ef11a9a1ddc3bf80570a72158462b8e211c6a260c1dd89531292209c70083311dc23b8c3a189e513be2b446dc43bb8efe1ddc3ec8a8f0d5e31b457b85590dea1b942e789c513c60b0c325875f08890e4644782ca86eb1ddc38243319cfe353469b85390ac2382470e82bd1772266461589a7126a3ba476c8c03189a39dc7338e51157a392a165caf1149a06cc5b7802d15de0d8457486af0eba153c1c984fe84df330c574424589f216aa0d9c1b309362bc20d9cae7048a102c0d9833105961fdc13788931af509be1658ae7048a102c5788f130832353469b8ae5159633a466485311a3235046ab8d7915d2216c26884cf1a8a356c6b88d9f182234a462b8e151c42380443d88491c12387415e8bb9001625641d98961130609bc73f8ef11d82354c6978e4b133e394461588571cee3134601886b1d8a12bc7398e5d1cc10b2e198824503662bc416582df15d20e7c1d3840516aa234c246858485972b945738aef07ee0b2a198c26f1cfe35e4664824506622b9c578802d15de2b941fb82ca86633804573840b15d22bc40168ec110ae216c6a68ce909a2133c69b8d451ab635c46cf8ae5159614c468c8d41182234a462b800b12b20ecc20c8e151c4225846ab887b130621247048e1d057a2ee44cc8c2b15de0d847788393163e114c7258e511cce39dc6268c031e2621ac76284af1ce6397473042cb95d2153c577836107262c7c1a28ae308b2040c1108b27171109be4478ae7048a10645728ae912562bc40168aef06c2252c40581b3026a0e4c54787d915ee2c7c42f81d90f16116422986230bee09bc60a854f165e29b435888f50836060c5528b3d17f909be10087ef0d6a19ea122caf109362b945738af116de09141378ca915c509be5788b6f15ce09bc49e8ae90a9e1fdc5728ae304421ab43b98ab90d6a2a3c3ec82b709e616a42d381b510c6217c1dd878b10e2254446c87030db60b2c53d81e0856f22444498a8f0fb23582137cae5116a2b8a122c88f16dd07465d08cd4839b38d44c141b395ce07342058ef1083238545728acb19d22bc466485311a32353426884cf1a8e356c561800b12ae35e46cf83b30722126c73f8ae91a6e35046ab8c111a52315c7108961048a0adc5778ebf14fa06cc57482b715de29f41c88af1048a0b7c5728ae7039a106424d854f1122224c57182211b1225f46c6882715720dd40e881b912a60cc446941b39c021ef451587f71092382443d8e1d13063c4c15e8bb910ae224c4cc8c2b00ae30bc1e78e531cce39dc6268c0310d63b142578e730f4e392c451883b0366161439a826f08910cc63ed885e856f0e44578824505be35e45728ae7159633a466485311a32353426884cf1a8e356c5618d9f15d234dc6a08c111a52315c00589570766073420c8e151c4225842058ef1093639fc72e88571e26015c6178e0b0f36260c4ca82b71c020f3c3988e53177234bc7308e771ce6313425785690aa221ac1d28ec70d2227f215bcae509360d846868417080604d410a833106320a0413d87ed16a909166bc8ae515ce2b2c6748af1199214c468c8d4d09a2133c6a38d5b1586367c5748d371a8230446948c570016255c1d981cd0832385471089611aae216c2058ef1082e100c1c8849b1cfe04d40168aef1d82215c33a83610a9e2b8c1108c930d5a085412282031c022a1c4248e0910f60d1c70e8983057a2ee44cc8c2b056e0b442198e4b1cba2c7c7898c9f09d10ade42b849b1cfe0c741928e4b1ca2399c73b8c4d180639747308e73095e3b14789886a839b2bc41c88b6f05be126c0e682b7055e0c5a0e6c7f715d22bc45b782df09362b9c572889111262a3c3ec8d61039a06cc0dc885f15c6317445a86ad127e2fc2654c49b044236825b7c08b02190e461c8864389362bc21c8c88f15ce0e446498ae28723022c5728ae715d2043420c8b6f1016252c2a78c1515de2ba4578836107261f6457b8ca9163e217c3c584590372190c36c4245844225f457783f706c22ae459387ed09fe0b6c13d83910489324e1108ada974705e42f38c92897b2e8c6d384bc97e31dcc5f84dab8f7a20ea6d1c5590e0136866b48ab89b13070455c43cf9c2a21241e7488195d229f42a7875d11fa132c43bc8771101361e1a688269b0b0ccc18c4d7b8f7a24f45158a1b107613cc39a4d69869a216466c432986520d1c18e4d2399f6348a6b1c93d09e619c2469c1c1037e1fb45e388d29abf35046084d599afa1b326aac7f70f21354e577836105a2114c348838f871e2c7a698caef06c23562592c28716492dbe5b78af09a5f39747324c2f9a9a30ba5c9c8e91726239a090c75d1a2d026e57481210a9e24f42b8875d058234ec54e809a9a472ba43ae86af11fa21cc04d4a5d80ba297268dc55d004933163f6833698cb0a443f68c648d632ba438686b10ba61b62160c2c115d100ae01580c69987153c3ae8d1e996f116459b4c9988b2354a644cbdb136d31ee3e285a298d321cc43181d3108100b6045802c98c729f4090c54d0241159e7398566986f315c7104b6f811600b2160c54f0eba0b02569c8f715a51c1e5b78706986b152c6e24bdb8a9623dc4614bcb88fe282c2ed86ca9793) (ReplayFast.packedGroup 6 0x27ce57387df090204545f245298a522bba443c24305ea120a35fc6bf15e1186e24e861b0fdf2eac50b44e58fde221c27249eb88fa183c4e4cbd118911ce657381350e7126be6a08d5d1585260e574876d1b1d25fe2a7892f0b5925ee4a5880b0fb2217a030c4c100c125e63fd88010c4124d602f824f164619c2032c065062d08263ee8208922f0cbc61645218d721482478cae3069a32b2474c55d11d1237649e8bda91a71fe411848b590e6314a451cae3011236d20bac17515c922861a7834718e5226623e87c31971225e49e86a68e2f1c5c38a46bd92a6157457180d700490f3e70083ce8a97152c35e4209924a2ecc172820905d117962ae85e48c1b1f544f941a79a1e344457381a70c1922262ae80c489b71f646a443f587ea136a06ecae3076a0ec4026821901ba1412440c28b04b121ee1f68b9481530a2c05446598cb22bba3f7c4e311121392366ca3d1b551afe2338618815302a457846bd927a13f42d341298fea04a22a2c545160114b6354852a8a1313f432a422f928a0c62054c0a915d21aba0c1c585030502a629680a9045e1d8c2be814f0c5a24bc1b38413093229fc1ee8a3507ce200435e42c5992a0e0a117cae300b602a429683670826125c316834d14fe2ba43ad8c2901ae053c1ee8a3507ce24ac4008ab5058a01d42ae85090d7e0b7c16886230b4a2db43d787b7134a1b342ce86d3094608ba35fc52d06ce125c53f841307ba0f9c3168a3512561d6c4008ab515c6035c1a68b7b1256223c35f47b5959217d235fc6230b4a2db43db8d58815314b41b384970c5a29fc35f8497029e2b8c02d83bb19c20d3416d8c29015202ac46384948d7f1d8c27e893d11d62b8c1a686bf05be0b44574854f0f3a30a235fc34d062d125611086be86970d2c23284948d0b1fdc34244e9844a13a23cdc59d054914b65748aef14fa14b23cac5f913291d7e199859d18591ce663981928e63153431d47258eee209237fc9650f691af658084fd0e4a152c01b8655165a31da219c8f508651ac649e8a728d472a3c5e2465994fa14b2162cae90bba196416284448d3f17745dd409f8a9e027a33dc9af118114b65778a3d0a59195e49e84fd0ce1190e0a7849f07b918360d18480886723c42c984fb0865182e32b8a9910222c8435e45bd844e182a2bfc57f1811169631185931849052e0a9814a8ac302740508be489d3180c27044d78d3e2092219c6a30ca9105e37f870117150aee55482ba87770a2c57c433180ba295215dc80b122d0ade53e8bca81e30fb440b40eb81d603c415d42a5869a0c5a0a5c14b08f90a6602d834d10ea0aea11dca2b12c6359a105cd371a822e645744209893a2bc20e5c333178e24220d9cd6d16a50436292879481f728d41fb8dc11b3900b64e68b7d1391001e32187f70116082c51a8a4d03662b9c6ce8007083204344b88585005a082c526808b146a06cc6ce8ae7000e106408689710b0a223c57882df091a2b94571834d062e0a1c662402d84562ba2003ca4d0116082c0d9802d000e2bbc5268a351b3a224c39a8891174210ca04dc299054a0c62003cae504160fdc0168893149a022c51a81b31b3a2ba435781cb005a2934045820b146a06cc6ce897315e20b7c5728ae707ee026c686841715d21abc1fa88931122149450c8aa3154e223c5d080fb056e25ec4bc897f15c62b841948afb18e6001c104821904761ce438985a511421b6215bca4d15ce06cc10580fb005a2bc416f888f15ca0fd4574808b146a026c20b8d9d12e634345718ae106522a1c6398209043208ec3898330839708ac49e875d0a9e072c5ee8b89114a210a04dcae90d5e224c44885251432223c15b8743077500b652681b30416022c51a8d9d15d2135c526808b041628d40d98d9d16de2bc40168ae501362b8c573897307262c7c21a833689af08ac360868e871f310426b409b949a06cc572820b15e200b40458b6f146a36744b98ae90d5e026c526808b041628d40d98d9d16de2bc40168ae515de34745718ae907ea2b9c20b897301f60ca4543819b0412034c10c823b0e260cc204dcd53013611641c788f886631abc54787d9137e0cc438089530aba18c402e863286631abc54789bf1a361c02165c1870bc218ea105c33104160b2c52681b315d217cc448858517aa2d62219c52515d21abc3ae854f14fa1b6c385887f058217cc38d8be11752120c5538aa30f761f3444088690fe225244f581e08837258c3b443318fee082c49e8ae706621064165808b149a06cc574875d0a9e08ac4488893151e16146b0868f183a1f4446e8d9d154e2a8c6eb8a250b790e463a7875314290cc65748af1149a06cc10582cb04560b7c5268ba1056e153c49e8aef149a0d846988c991a4508ae2bc8b58841729340d9808b0596082c3fb8891112614946bd8a4d0366022c165820b06622b9444888930a4a08ac571848d15ce2bc416f8333063209ec6624331912e2264137c5251b5d082e5718ae715e22ba452681b30d5e2bbc16582df15ca0e4410583290662100c20b83611a1a2a1c3068c730412086411d871304dd0cc61c88af105960b7c571808b15ca29340d98ae715d22b2c198834d062e0a341438cc48663224c44882df0fee3c4c6a68ce909a2133c005885b12b21abc76082b718fa04c425c85311a32351c6ad8d710776015c6508d4316a6)) (q (ReplayFast.packedGroup 6 0xf9c20983dc813b028404e8b148cf31f5401486788c4f2b943138a589a370f9c04583dc9a2b13f432949018fbe0926124825a8c0f2a4448044d78c0e135a4ecc4f318bd0e36229881904ae27641c642b3825e04c4403894b10bd0ab615682b282032bbc2298ced1a2218dc08084809a232bbc12a8db0971f2e3c41e42b385661e022dec1e909050a162f18a5682a72b9c0a980530b79051e0a38285163908f6382823d0df91b365488ccc881f13d4366434b843e103c1a54b0f95d6164c58784828a4314943a785471126156c29043a992de0ea265dc8011975343e2ac88f711dd330e54787d91389226601d8898962b2b9c0c98b15032932ee3168aa90fdd32a64b78813143d328631684c119762b9a64cca4d0e36286a1dfc3bf15c131a60db8ae91a6e357a258c205096129ce23f87d319b9000e147800315e91f362c987cd111e29ca60bcacd0b9d2fbe605893496fb01245734b5b9a9a216c68a4987893e2bc416889868f7f2ba426585e914f228ec3df498795e21fb4057474980e2021403743b7876e2df2399ccc50be30a4c5f7459f84fe190a18fc45911f107f657887ed11e5056e00287de80931d24399814315e212640ad821b036e07ec10181fd1b1615e42ba8ae30b3e1fec149827f051617c43e1859d01120c7c02485750af21d3c3a98a0b17b5012657783e906ce01243558a4d199a2a44232846718e62bec3ec8d2710ea10c434783bd13991aae1ff841115f50c7e5718347063e03e460b460d868e0c9418f45f18aea15e457484a306f203dc2438bd502062bbc30687b114160b7c56882430d561b5c2e785890b1621022cfcaf102b615d42bc874f0ea61a3c2cf848717b62bba2cfcaf109322ba42cf88db0be22ecc577459f8af215d4347874f0ea6167c5ed8aee8be30b7c16883c08b3f2bc424c815b036e15e42ba868f15c6050c6c5821b03f607f41018ae90e920fa41b38595149a0f741ff84110b3e167416f82d100a62c74576893d01161fdc02f8c690b4a17c40c1459f862e01242cf47e795d215245e7415b8fce2bc464c81c1037e1f0c578849919321d04547874915d22b342e487d9149a056c4b7897117a9056e2ca8cf10a2a27343018af10e9e1d4c0ad880917a9056e0a1849907d20d9c0df81c1193e293457182211442261c2e78a4d0fb206fc57b886512a626f402e856f0b3a10d4463819516b6056c1c44c9f8512205a64cc5790aea1a3c3a08a8f0e922bc4571822115d22b342e485790aea1f9c64c828b0b9e1fec64f85fd0dfa15745268d26993f1fec23f83a919ea2bb264cc36707d212643478595102e33c438d81830b9e2bb44a78af68fcf15d42bc874f0ea62bbc5058bda8da717f464786d30e090bbe12a87e705dd3256168849715a1324e57785e3145a28fa35fcaf108a60d8435f4c83946a1fbc51083e71b81320628384d498ef02a40788ae498cb293450a4c6384ea172a1d0c3a109c1314e3b98201006d31463018c009893156433788ee986b22243804235895e08d473a45ed901217b2479caf111e6110a617caef06c22df65778481076a2df2150c5010542210252bcae514ae194a612c0a915c930461688916952b2bb42be892f0eba153c54a88aa97c3150c6804a199432210a0bacae5020206640ba404b809611f2598c13916992ab627e87630b6527f62e785de8a270cac4fe44d18a26343c26784d119d2339c5988d1095272bc424e8aac88db2a4c23640458a020112219c43315c9193e369864e96db2db4577475f84ea1d7a2d2c5a515d92e2e1498c6493930d344a987d90c61226600889c88297052c44c4ab5956a2b92165c1af05950f4653e83d0950f04fc5f045d782f6175a402c94b17151c5e097880488f711ec38b45bd8b7a2b9a306c9650c1924d64b28a868497092c49a4129911e04a2604cb391ad103c613b80f081f70fb407d4b9d91262e725fbcc3515d92c966318aec875322441d44013801e004a210ca4d08411446578851108791c1e383870491130894444442f851a10ba1b9c37316491b0644986c086a325141a84af595ea39b25f8c49704fe061200fc023003e069a5eec7df02e92f6e5268d7e952b29d469a478d952a1e325e5c4ad051d2f163b9876303e92eee3e18c8097670d9c53f436b86d629fa046cae5146613f404645d795ca18a451985d6853f0a7c6e74b998d5219524fecae50eb625141978a5909fa2f544fe883c972b0cb41928c729717254c18f4b7d84aa2c7a5bdc8290b9e208c1204b6f80be0bc25b6cced18ea120257ace6f060a2bd25b1c13915c921f643e8ae896b32b9c11087a294b32b942ebc5d71779033624f8b5881832b8c1a6805b0add02f62bc8a5909e6030205dcae7027211f444c805302ca1a2205cc0cf017602f405c80cc96b30a2c6964b3d95da0cbc03982f0965f173c3fb8cd315ad28665b1883e834b066c0d284dc90fb152443e4805900a149464140518326014427047ef8fde2862594c4e9031b2ca40c64b2d92e60d9c5268bac96472a3c2ac8c6c8b43218c0d885a08b5b1d742d585ad09f215244db4081841a02041074b218fda08da580cc5108f92be627186af13c12b4622c8b368dbf1b7c2d885ab09b2251417840cd831617d406684809587127421f4abd952a10f2543c7b117d929ce4a5835a94db2fdc3194a559cea12ba4fec2410b9d) (ReplayFast.packedGroup 6 0xe161c48b3f0709268667782c5134106ce6ab81b291a7234c23f44b989722ccc67e856497ff2bb41e0c7bd14fa07441e04b0d8e1e2c325d7ce37175d2ee671b8bb897b738d45dc4b9d98ae388a4b0cc4112c113462688d468017134400544cf899e35125cdc4cf1a8d14ce267800a89bf137c299453989be14e254ac4df1a8514c6664853089cf332427344b9897214c23d6c7ad08fd166e357859a84772aa411d46d18e1a2e6a327c6d10c9d2a1e24d8dc0814309dc0504a7386be348a177c2ef15d924d654a8ae88bcf201c539409f813e2ba21cac96f1add038e2f38aec8187038c0618395071522660e08dce8cef19dc57343c7949a0f1a3e4c89b0f9120d66348ae28f9b29e45ff4717835e1f32358c96317b509e613c8898826704c454341198266046229dc8930a75110e2ac86b087f3110c578433d867a0fe21d4c7ff0751175e09f8716828b05142eb46ff91221bfa359c6b3173920ce27d8835106616923fec7fd113624d25dbc7f5176d378e01d849b066e331416d835698f718b451987ee97af161c3114b6384fe125c63d428595ca1d6c1424b5f96be35e45b18d4717ae367c69b89ae807700ec0a68ddf850232e26eec4b909cd356e6a6885b1ab52d8e0058d4712ad0d960548b62823304641b24dbb95ca11240468c6109052d965b28ae499c30a2c670485595c60d3442a4d8391ee08e45c94d7f8c962bf452388689adf20245f64d3f83a635ba594cae7044a180c5944c25890e27da536c055018d26ae2c788d092cb0ccc13f831a922729fc61242238d8e088a468c50512a629b226ec22906a61372451c49b1ae92156571805b1145038630188d081b7036c07088550f3d1fce4a2891306391e3e5778453003a344401647158efe0dd22f3ca7d1a7d0c3e6dd8af082e72ba42f3817284632594118830f0fe51b1e6bf885e8d63153438788f70ae517be27c81db0b4d112627e82408593212c47641f190e61e3a0b8c27f0f7a27e45078a1905921dcc5748a7d04fe0f2c1ed89f9141e1284439886d0d62360c2a7875d0a0205c408181f10d6a17ba164c27f0f7a27e45078a191bba377c5748a7d04fe1ef450489f90942378c43986b514fa1ef41eb86c7089226ac67b82c90e29378e36a85e10bb6173c6b1858511b937766ef8ae914fa1b6c6ee878a9bc32a9c55185e89bbf153c5744ddd941e09fc4fc87bd1431376e5738c7302722f9225dc57d03dd10561a9841509751d86573805b08321d826ecc06d00fa0bc26eac05f04bd00f623e803d13d5373e24d81fa9b97258c3b54315947a0c52640c7fb0516173c57b447b8f6211fa1bac47b06ea192a5afc4cf1992139a52ec27f092e0f720c9cae7032a29740c9467780b619da276c4ed1901295e2be8bf28b5f2d7c2d7417795ca05dc51a83e9175904be572813f025e28f427a8a569b931dcc3ad81f49b8b2a442884dc1869a0b441914c0195ce016c6004dbf85be10fa6dec93d18c106360c684e09177164c45d4dbb86e2096a6dcc05f107536d6199827519c12d5e151829d0705032e51587b1019518664a284688887110c5ab8618835304fc09781a88e4b1c1c3bf8724842f085c6d642a180be0a826d8c241136d33763eb8cdc97972f2c57a4bf583620aca244c7d917e90fe6101848907f232ca6d7c32f063125b6578843f12e60d9c632496192c225b43d48e209b5727dc6084d719a6e26ba6aeccf9071131563fb87d90752357234bc6c1030511be1a6846e838b07140e480c48a4f332429342cb8d2e22fa02bccc900ad082e3ae854f14fa0b2a02bcdbf0416015a38acaed14fa1ef42c98cd48d2f017c62a447b90e221bc23d86970e292c36386878b1619304e4be8c1288df27dc217846e9a531fdc3264c6980b60d340624c3b869a372a60dc5cf161b334c5864bab85a21a423b0cae702361d825c7caef0f7227541ec48b5916a21cc27c8b8e96b71ec41ec4b538d8a16b245ccd7918d234a23cdc88f18351a1e6828d18886f2f1c1998318884b31a45a943d991722bba105cae91a6e082c0db8b5a858f10dc1ec842515f90ac657882d11875008e24c879a80431dfc271401d8042008c00e8aef08a630ba10fc2b1058e1a1a109c213043e2bea4e3c317069a2b8a4e2c9c717562712630c4fd18c1256e4008ae51466256a3e4c94b0fa6238a3d6c7c90f5a33726adcd5b1ae1142651985089b4b38544248da4956b2bc40db825a92b724c427e88eb156a256a4f9cb5913e5369e2a785b28743048c08f439f873e0e826d0c9b70059363e526880b1b3908ee400823a9b1709b4443426184c2132a6a4c75d1a9135a61d18a189a2f35a45734d158ec6345a628cd1515c930866108c509aff07644344d178c5a345a3f3c75d0fcd1c262418aeb0ab21c222cdcc150a4a04822cbc59b0b2e1bc26bdc5f713ae258c4e34d6d95ce016c57381191ad310642704d6795ca13f4328425b95e2119c288417f82fe2bc2123c24704b5357e0d086a115c92fbe23f86a517dd0bf673682fd1cdd357654788df8d82358226ec41d097506a629288de834b06946398afb035213725bbc603162923165268a14917322e45bb88c49ab318f420248df949a237a30bc93d0c2d354e02884809a9315246804bbd947a178c5de4d31956a120a65dca33197534be09f868900ba1c5a691c3e7169929662a185a88143))))) (q (q (q (ReplayFast.packedGroup 6 0x134457882d115de114c59b8d5b0016255c67b842507662b8c3bf877711f22a4476087f71de23c4c17b88491cba08943ae805d031a2ca404b83ad138a3b44695809915522a8c4f88e7f0412160c70a89750f06380466b81cd10760b2402e8b291a561f644e28a4d0efe1ddc3fb802115de124c2ad81370ce637a2010c68f0362212c01086951bd2156434e42c983161e8c57a83c5132a30ac57f8c03189a39dc73284b31c9a31546b185a11162229c1644209955239fc69589f1154625bc4b88ed10fb227143fb82d1109239743ae8319030a25141978e01048a16ac4b08e4d0bf2082469589f100ba21445028df903620d0c6f442099c2a335c10440998fb22a440c683ad138a025c5268ae30fee078c3f786bb0c3e04d45ac8099145e040408f80c10ade048c4a9834f08ea2bdc23684b506e920ee0ea81d909f21b1c2ff895319a21b7a3c1ca4d15de1fdc1fb8cef178e279403183751a4d19ce1278aeb15622c7a2c1cae3069a20ec4fb4209896639944cf86730fee156c5f084c7150a160c1fd828f04122bda339c68f03621a144f186728c4f253c25586c7149d08fe1688453047d17fe02f825714310c4e3c1848285ef2b943168ae50eba0bdc5198e2085ef0bdc189808d028a24e2189c2f715da2b9427e822500ba29c46d38ae301ae18cc2ae85d9011a164c519822500ba2b8c06b850512a618cc2ae82f715da0f045778c2515e20d9c49e854f15ca13f43ae86270ff22b9426d85ff111e22546f3831f062524e62bc8aed127a2f542c287af0b490c4e18984be85ef0bdc578484b927221bc41e483b80c60312339c7d9107a20ec42585cf00be15645918e111bfd18ee2a4863a85ef0b446128ae5044a1d7402e87f71c3218b45198aef1c4233d43318a9105ee19cc2bc85750e7e29343478a208ce72b9430884eb0eba078c0a78899037e2c645dd86351b750bde3ae8ae50c5a28cc710861109d602343fb82d109fa15f468e8931157e256c3cb86730b9e1e2c197805f0ab20bdc34d8ba4984b2b94519862d0fee1d0c3f74abf95ca184451984eb167d0ade57787bd056d16b614589128b5708ac34b447b92c628ac5c7875d048a16ac6a48be10b5a06c424183d912ba11ea18dc0650c6a0c5c310831b19b20b6c57680ad157e04dc115867e942f215461249798306161463848fb94561cd450b467f95da153c3ae8183094625742ce879d0a0232e2323c34d0c8e1d7460889790c421b8c12287ef0906289451787d1174a23ec33f4e3591420c72716cd37135d245613d891499830e74660476b9b0a38b20ddc62d0ff606ec3b54e3384ae114c0364e3187720e12717c301090101ee03d83af95da0cfc03983ae816b382405a4e2d845e16a2715caef0d220e646774e29996e2cdc2298d3a9c4f017c70d4b4f949a2d3a712c3a5075a1382711c4a313d538860eb81d30ca9387e40a87ad0905386e44883949c231a6c47246f78dea1bdc47147e18efa1f82617c1d51c2106663f38da081bf075c0e98650809f2bbc2298689009e066461740dd95c60ed406f80dc9c332b942f1861096330f4c58c42638b2a098c3e147bf8eba132c6f087be9c2f2a8c3b84b9d903a367205acb9d0169369e49e8da6983b30745724c51981637c260ec5e318a121765268c1c8dcf07540e98da684133bc44248cbf10ba3b0470a8c2b19ae269c25982088dc716e46a4402195d61b9c371802113b62712122c1d50489384e1b7852897c730545f14e1183a616c2707caed04ae114c17c43af95da095c22982f0874f0e9c1d7818c85ef1d746ff82f708b21b6a706c55d00e9381e4a8894915f1056e0ad81949c0b1dfc3bb865c87172bbc618838a8c3f28d430f4799826204fc3cc4d3386ce0dc46998aee911b0b44195888c980b125c08348d591aa2bf2104ce65180a0822701c46308be2bea3eac7d50d8d37fe17c8b1705e613644a2875d0b5137f6526897a9bf718f450b4be18eba2f8269ccd5b1a7226ba698cae51b7a34c26d3c75d1b4d37e654784e515d61f444e2835d143137de2298b36940b28144f8883c8fcf1f9c5744be388fe302c3eb8be281430d9c0504c8f88fe1494647400994962a240044df5893635ba6f9c05f12cd1f962dc85490b4d08463e18594810f021c012420d829e2d32007c00f0fca03da023c20d008e08426f8c931176d083e577836707d206740804109820a0834084820e9bdf02a42178ae49bdb106468c4deb88b223ca6f4c70316521c026f3c27f1b092ebe1f68a5c8f5315946cb40b589662ebc040c7a91c3901ee13c847c80d701ac05a808100f5379614584130c851a96352861708fd373e24c836707b9370638184e9082d13ae08185e315de114c2754c5195ca28f46284b4f8e362e02599c97306c233c2298c531166633f4293490992a624245a7831a9adf08840f7418d831a2b9a5d1cae507ee2e8a3b5cccd087a2bbc4b9876a994332846e54d479296088a6a2caed04ae114c59e4d439522119c4e6471f949a12946668a9108ce1c7a5ccc4fb1731348e2b181a71b2d3466573805b0442062a664cd190f6612e2600c5631b2e1ecc29c490395ce0884600428595ca28f4142479997aa1d8c3cc48ff8e861d2c37e48d591aa240c47f848298d3149c6cb428589ea0a1243bc87715d5315e44e848898832ba42a78a7d13052cfe27e89311079) (q (ReplayFast.packedGroup 6 0xae430c85a888f7121c5b5889d17ce23c204bc09715e111d64a2832f048a189a235ca8f0b91025e3578097197e386457685ab08d61fdc526896314560b443ec8cbf00160d9c22988f9166e2a442e48acd139a173c4c78bf1143111ae5be801687e3258c515895d13ae2d6c5ea40cd8fee28ac1688027129e306c57b8549019a32fc3ae8c950db61efc6f08008819b2a3c5664017819a258c65f87f7149a0b443ec875d07e20f5c6d789bd004e1b1c23d8647149e152400b43f1997e0b443ae800b0466033451589631c32017423a8ae307e218ec3fb82d1197e116464a878d087e2b3430f846a8c8f06ac2fb8d3287e3088409c82d107e217c41488bc88c771fdc683862715ee0d4425a447588461e3423a40cd85a232fc0668ae28c4f2e3c681854914bd0bde35a8cf6812f025c5788aef15da0b4435b8ccf08a60bda289c4e30e0d025e578875d00162bb42d58aef012e144c3fb805d05a2114c1b38b3719ea198c5488acd0b92173c57b861f829e26f40e081e71631144e4408d5115e20abe145888104960b246ba8635048a36ea04bcaef0b562bb4005875d00ba144c3fb8af105a20abc57780970fee293457685ab0a261d7408985790d1e0e42157ca8f159a17242e781fb15ee0abc4b789710d1e14945ea81b10eaa0dd41a88a04855f2a3c2e48acd0b9e1fdc57b8953149a36745128a2f1c1a381a0fdcaed15de114c16885b303f6216462541fb95da16cc157805d1a56180c0c6822115c5044e577845305a21fdc52687d900ba06dc09a821b080e1b3462581fb1386108c6ce89cd0c0628d45bd819502262bdc0ce815912a615bc5b645b385a234b4571409795e22bb42d5851305a2025a289c00b0eba2b940a2808d146618b46678e2115e20b442898af108a60b44572862d14662cb459b4513951e2b3424185b3149a3264694896f12a6144c18e45b3999e0b44164861918c116ae357800b09a315f45548263024206e462844b583b2334a23ac1870356297a06cc0d900490c46188857917aa2b8c61984a3069a304c57243118a9e1d7423a82dd05b60c440d885011c4611fa188cae304ea294c1a683110b5111d66c38ae288e31fdc36344238fb229344e682b50a290f163fd8d76872f10bc330431395d60c4a1bac2c9149a0b44195875d0fb2317411984730fee09ec14086c715ee1fb41ba8aef12c61da46a78da11b3a26144c0863a86eb2a3c3ec8a4d08a6312c0168d2b056a0e8c2418b230ab23844707430d8e8a1d2c50a42f78d6a1d143a5896c859309d424d8472855b0cac13a8a8715c509961568243090507ee10d81fa84c71adc31e812084970a2c24b8bb280171cdc005420f895a38ba0bec85508f9002e0058af081e713fc31b81228017126c00540ef81e62c7a005c73d15e20bdc0058aed07822bbc07783e90a9e08943ae805d06ce05f42058263031a0b740e08ccd087e0e5c107417d80162bb4526817c841f13fc0e8c459024505f662a857902f9048e576893d00be07445ae40ef80162bb41e08aef041e2bc41b0824b05be002c5268ae315da1b0449e854f044a01743ec83a902462a3c35180ef0dce2a5c4ae84c7030616ac2ae81b104ca18ca150c5871a75099606b8da68497002c10782f7149a2bb449e854f044a1d7402e83a901de1b9c0a088f908b234ec47e8ba119f505061d683a50319048e11282f700ba083c08d818d149a002c57683c115de121c49e854f0eba0ea41c980ef0dce048c16e82db05be167409b8d3b091a050422c830d163e017c2d2895d12f21574445420f80162bb452683a901de05f2104c83717e505f652687d9044a01745478c5515c606c41158da701ae141431989530c89050602e890b1aca32e4571412395e2293457683c115de24f42a78cb71c522e844498cd519f633fc2d981b1105e1a3c5d640ef8af215d439f810c802f099c265400b80161d0c358400b85ee002c09c8af105a2089402e8aef19ea0d9c1f4866315c6005c20582630d123434231818d00c62e541cb80c50c6e22840ac83f4802f0bdc005801702fa2bc45778cf500ba2bbc1b38a4d07d203bc168845316e204e4112875d024625c44b78bd503c622640df87ed16322eec2468b2b0c6a296434741238fb21fdc1128515005a180c59485f70d260f4c313820e81df0a2c40b401795e20b44577866307d2114c1b381070272005400b8291049e1f8c64f83dd163e147407781410822048a0bec00b05ee08945778107182a24c42be8af106ce29343ec82d108a62dc433183e919ea04e455481e3176e37945c5889b07ba3584208848d0362261c12587e3163e14740778141024711b41328476801732fc005409995e20b44288843f08be11445ca8e3480171d040058973149a1d0c441409795c6285c152400b8e86002a010c24f163d002e5788aef08a60b4447c800b02560e945268b370efe1ddc5488cf70fee0bdc112805d03c61fbc35d861f026a06fc0e08a25145e008430186f50bee06540cf809715c60d344fb86471851025e210842308e211b425a864b012e2bf2010caf115de114c16888f9074a29343ec8a91166e1fdc4e28d1101322bbc429812b152205f408f8179024611d423684b50a3a0dd40104099832a1f7c25580c10ade254c57b86c7149e278c1ba409792922bda010c95f0541002e52687d919fa31f46ee8d051992) (ReplayFast.packedGroup 6 0x44c57286af0af215d43478ae30afa1d744be83f70d2e128c4ae8d590b3a38ac06680850fb229340048361151e1abc2bc85750d1e2b8c027854f00161d7402e80c706c22a3c0e2895318da1bb437d86db088a273c22c81031c61031e2358acd018e0b7c21a812112fa0fdc2ce84a30a52389c5ea41218d1e2b943168b1118661c6c70d87cb00be120c0eb81d302423882063c085151e002c3578acd08d61f64526800906c215e42ba868f15c615f4027854f104e254c1a684711676164c24185850c7a2c4436985fd15ca273c1fb835d074638ac06341218cb628d464d40cd8fb22934547854f104e10f44798953069a116426d84710db61ba432488c911fa273c1ae83a3018f1c9c1e28af6810b0214357409b95ca339c56c87a8810b013c005805d127a1b9c042804f127a1b9c2a780090eba119c0db80cd07822bbc1b0809a810b11ac5478acd0906031c027893d0dce120c0048a1306c2164c042854f03762a5c67d889508b2271c42c8dbe818f29343fb8cb513b6031a04dc81b0541021668e804f809e15d42bc857d032e002c3578a8f159a11ac57682d100121a3c3fb81bd009e2bb416887f70afa065c00586af151e2b3423580090eba0d8422986910732026c3ec8a4d0b9e0864526857d15c600241b082d10d220e6404d83a508c6114c21f8d0d0fee15e42ba868f0d5e002c02e888104b235d42348619197e36741558325065a021451a8c73071210c407e81211c0508664348953129225441a88cd1010a08645158c1a84332c7c02f85ff108228d45128a2f0b1222141c441bd95de3564515847f171e1ec424183d903b226d450c82331b35048610c858281370b4404d8233197e33ba027c19700161abc5478acd08d62bb4168875d009e1abc00584d0809f013c6ba861903760914577848312c606f2027c1210eba1abc0058a8f159a11ac168800900ba1fdc2e78af715c6254c1a882210a0a15bc6688245010a2b5c09a804e837b28ac5c741bb88a60024168836303fa0a342d941218d5e002c5478acd08d60b44004805d037a1abc1318121182a166c0dc880312de1f5c66e82ad149a252c3ea81bb10d106f6239882705921fec13d828112a61fb457b8a4d03b2120c1d18359037a0d8467b41bd95de258c6f58b4516ea180c572813516aa13841108ae283770d64241419795da1abc066c2d10012119c0cb869115de15f400583f10fee29346cd837117e222041878a5b0199065e004846705a21d740db8283032e086c004811b0016017468a8ae516aa06320cbc13715de37ac0de821b08ce0b442398233104e29340dd8ae5026a0cf40cb41bd9c3228ac2038b5108ea11a431d419782360b4402e88f316aa11340cb88a115c504de1b0823e802f15d42bc8aef14560ea415b40098012005c2bc8a4d18a9044e2ba8579075230ca083c661199903de5718227069a14142be885515c60d342ba8579127a060c2518145037a11bc4fb88db19b20b6c09b867e8013002424d8af0801300243578017127a1b9c005805d08d62a3c2c98acd09061edc3e880f7002e002c00486af08d624f43738a8f159a120c3db86c10eba385c1d488f10a42166c2ae875513c21bf455384e50bfa060c0d88af1062220e207bc5cf0fe2276c063c6af08d62a3c56685cf0fee385c57b89531c1a381a004c113093e2bc4004801700ba06dc089872d15c634743ec8e17127a153c3ae8ae50c22196427e8a330c5a2ab408183670caa035c07b82cd018e18e45b189530aba31b42fd8a890d09002600b8113127a1b9c005805d14e22b9418d875d07522e5c5388ae5029e1f640db87f70a9e2b8c0ad8009094618f44b8895d0be616743aa859315de1b341b380af0e3e145465b8cfb1b1500261d48b970456060c004853b020e284a089caf1093606dc23d872d057e005c3ae800b197e24f4373805d02261d743ec893d17e622ac70b87f7149a00244b8895d10ba36742c98aa7144a2dec417886919aa254c53b82ec80131d741d48b97127a22ac1158e170a9e16144bc8d350aba29dc531866d12a6170c2e08d7f154e002223dc2bf002e29343fb875d1c2e24f42a7805d15ca29c427e8a330c5a2ab435d8655154e0b343ec8ae301ae031c31c89530aba2bdc2fd864a857f06dc23d872d057d11ee00b8a7115ca0c6e005801700ba0ea45cb822b15e22b8c4788855069a157429e89790946098c4fb831a857f005c49e854f15ca29c4556805d057d0dd669e8ae2857f2b8c1a680d70a790abe02e8603032107ee2aa847e812f130409c8c1c810f24c430c40858eba2b940468a3309fa318425a8aeb090627842a482390b4d01c655187cc802f2bc424d801680cf2b8c576808500e2021c15f401795e2025c033801715d9056e14985f11972140431a85a8802f15d42a186b900161d742688a4d1a9e005c4c589910dad019e57882af151e002c04b855b1762180c35c846b159a173c60a8aed05a215d42a1875d00ba1fdc1ba8067012e3054576875d0aea0dd43fb82d10a8607ec6ba8619185e36ea033caf712a60d4457182b900ea14f469f82211b76019c241813502b50abe57780970aea2bb43ae82af02263014576411395de114c1688113149a1fdc0db8ae5189628cc6ce42af95c61ae40058af105a21d742ba8543069a1fdc15785750d72124c23d42af95ca34541578cbb09fa))) (q (q (ReplayFast.packedGroup 6 0xa5c7898ae31a8206cc19b838f1c1239946d28e771ca231347308c031ce612bc762886b1de217c41488cc4857303bc2528b1103a90a5e52687f7032e1abc0778ae514662c443a187530ac21acc2d0818283ab005c2eb8696832f08f45538aa3170e129457180ef018e0ccc52987f7149a1f6411889531292038c4b2831d052e225435182b90fb229343fb8a8f15de0fdc60980fd06de12cc1a28435023229444fd86030b9e2ac44e288630906277c4f281d503ae065c57e42b995ca1d6c51982ed1066286c15c86550e8626c420f841484631f643fb8a8f154e2a8c35782308573173c65a8e2110c50a161f487c3166108f65538aa3094a1abc077832f05a235d415c8c6b12a62a3c3ec823195ee31b45918de10ac221bc43885cf0dea1c943bb8e051b0235fa0e5c25506b103be0e588a315d901de0778bf880d32b8c57680cf00ee00940348bc283972bb424d82d1065e05c400b85cb063101063fb8aef15da114c16883f71a8a095c25981cb008221d457b422d896e300210fcabb16cd031e0638cbe837b2514199840e82e3254c4a582b8825f38041d2412995da0b441d7843681c7252c48440c795e2038c20380c681c72b943ad862d1839031e063849715e1031e5718171018e02a457284e506ca104c1458af1069a016c54781bd01c60ce43fb83d481c737bc63b83790ebd031e5788ae302e21f643fb80c711ee153410f8b2501c622541a88b22818f05c400b812f045a031c3de8129047a28ac5268b7f03e217dc188421f8fb20cbc1688805164504a653e888f12562b4c547857f025214a42c0861d1416087a116c7d912c603343fb8a2b149a217c4e481f110ca252c15c822d164a23dc2a6889506a2038a116c9b707a2173a097c7d902e229f406386af15ca1d6c2f1822d046228f4253812f08fe16142ad85470dc21c443688ca709f625444a48cbc82e32bb40b88ae305163044578417195da0cbc57882d1002e1f644028a4d0c61031e5718a8f155212842898af1018e0a2c2098db5069a016c1dd83651bde02a419c81bd05ba2b941b58a0f07a9031e25086af0a262bc400b8a8f155208f43de823102e20a142898af10942005c063873b0eee1cfc20286b314022a8c6a78cdb13a60df2142c46b159a158428687f70d5e15843ec85df10ca254c4a88949148e0ce4142417182e2144a142c843108210ac2778af9082a156c304423d8fb22bc400b833304fe1f142d189090946329c526871b10bd031e554851309421abc57880170fb208f4250833304fe379c48480c6847b1ef4269823115e2258c3ec84a1002e1cec39f84050d661fe44698285153e28ac5268865154605c42ca823c89a7158426986af151e2b3423585610a1a1ef43fd855510c625444a48a471382105451d893b1531134e2b589530672134a2b5cca70bbe18c43fc8a0308091586547846b182d144e2898af08aab2a3c2358acd1901144e55484a115da0cbc67082d118fe005c40285ca818f2fc406682df018e27e45768ae51422282453e8ca30eb6178c0ee87310109105635785128453118c1148414866f015c19b452992961fd44fe4191832217d430182251761148657284fb14d1068e34d8ba4822b04540d18be483db07b432844e584962bc226ec7d9149a2a3c69584230f1e00b430185cf09562b343ef8101044a13460268194896b00246fe44b39c262bba258c1bf023106ce6a6885b0365123e3ae85d70016048223dc5750bb10a36143828d02f9041e0838af088eb24bc52b4471891e11be23284dc861f00242eb868e85433b045778f1315e2394c7338e77189a300c1878ec5095e0a84739445795e20b446fb42c989f20b2221ec5611aa5051e029814686830f9422b8341096110962be862d12b50fc63158778878b0f9c2cf43c197aa2ab2007c379001d0e3e7008e1510920e3a1d2ce091b4908f657787bd0d5e258c1bd83d9137226ec4e9871504790df63bf864a80e3257c038864a86f72bbc53e856b136e1d421b1ca911999069e56c8ca5034d0d661be837b17b902065ed808117710c6e3168a3115461fba188c5cf19d6120a187cbb5093a21aa176c75b030e06bc34f42cd809a1a22156ce15186e0ab215ac865139a270c15a8b7a826f126c09b42c98b7e16ba025c9f700950afe7058e1d160d0ab642484b2834f325c0d342ab90b635346cc8d570b6e34dc6cb42459b2e0912150ce5d1cc10a0e2358889098d06d65fd81b484c72e6c6b88424848b158c1e7423f989a08ce7898d2084332a9c54541fb908e213c5d441d38b3a23ca0e4cd5f0c3903362058371019907165268d4e837b1abc2ac870f1b8106ee547855b18ad06d660581fa832f1d5c3bb870b0f2504860dc81b50ea903de145891681e7235c51f8886819b04e45d740c786c2331c20583e714b902165778ae50c5a28b42f18c930cf5013e4478dc6802f02140278017010a15e42ba868f009e031c6ac88d2818f1fdc52680c700120d8435780850af215d4347804f0a9e002c3ae805d0d2e2a3c1d487d90c7a25742fe8c8f139e040c1dc80cd01e615e434b895d0fb21fdc5268ae3044e07240e280f71a4e254c08940f3959a1b4c3c88a3501e503363fb83610a9e33dc0668acd0da61e440918a3509fd044e59185ce819b24f42a784671036161c3118b5d03b213e45a084fe818f00241b0804f010a) (ReplayFast.packedGroup 6 0x3892054c361149a202c2298ae31b9633bc51a8c8307de0fcc50e8aa1154a2b0c57089bf10ee1ad4648404d8fb2252c5718a8f06b623440268d47019e028c25682ef090101de05b80b116de1e5a033c9a7080d0106576801715c62b3c57282211146126c168832f063a31fc3fb895300822bbc2f18a2d0fb229342e58af71a4a258c36387650c5e13042ab8adb0a1e2a042b083550ee6117455980f314f22a4a020c01715c62b3c5728a3315da126c02084570aae2cb2020caed065e0b4400b8ae309360c744a988a30fb21fdc52686c700822bdc436866718fe172c72e8e4d18fa2b3c67384b916be35e46ee8b9b1a6e26bc6cf83a50bf20e3c1b58ae5146638042298d411cfe3bc41108039151e1e2c7048da51ca239841ba8c4d0abe019c4b98361165a108c2608adb149e0a3c540855917b21dcc472826100d1019e72684b9002e2d7c6bc8ddd173626bc6cf83a50bf20e3c1b58e011a8200e47048da51ca239841ba8c4d0abe1e2c6a6805d149a1f647788aed044233dc47c86b519fa159403380690eca258c2608a811c4a16344c5802c80d33b0420740679c9a2bb45ec8a551cda39bc18287a10602348c1e7404195da126c168812906ae05246fa403f8efe1c6200bc0171a3a02a200bc0c715de005c17680a915e2031c577804115ca005c01f8361096a2b8c02d8aed065e0b44637834d00cd00fe00b80c715de02a4578836115da114c4b9804115ca0b4401f8069167a30c42178801151e2aa46e987d910ba363c21181a90b9e20745ef81b480d3072c572403f808204d4572401795e2031c577804115ca005c12580a900822b9457680c715de005c4008aa915e2114c57186af069a0b440348077091e305409a868f007e2aa45778175146a293450f403f840200fa03bcaed15de095403b4017815237f4578849b002d01ee0068aed0ada01ea17bc149001a2bb45c6856d075e2f42167cae3000a1f444d542c78aba32b200dcac9059d000e00d8002850f37cc41f42318f661a1a10ccec115de39841ba8c4d06f2203476289ad17b20d6473782e9120a0b9464e8c0e81ef0d641e240ed85ca0ba205cc57d18a101065718aed15e20b4419780c715de114c3ad80a90c5a2aa402080a915da2bc416880c715de32ec118849708161abc33180f710020eb46fe8dd300ba1584112814f09c10106215823106ce33d424b82f701ee28cc4008a8f162237f46e987d9149a201402e887110e621b42b08a21043208943bb896f183e053c0f181bf050e07045c58323069e02e45198aed09d60104416865281730b1c487889d181620444d28bf500be2c044b38b17083e03b41df83ff01710b1e52689290e3a088c37b82c70bba221c4e2442b997602a220fcb1705e2136428c869b174a15742ac863300ba154a207cec506f108fe4ca842d185608fa203c3591dd20f161e282e887e32b9421985dd09ae2d921eaca4d04450f4660782e4878b1f741724113822621a21bccec115de0de458287dd05ca0ba433e83c1935a0df433a8ed087773b141bc43a59c2a21244ba42cf859e120a1cbc7c11dcd0e162a88eda86fb300c4d4437998063b6a1bace671cf10dae732899c86cb14cc4ac435f8a66255a1accf1312410d06789892485cb3c4c172433998462b9a19bccdd08fd0cce3478c8e83231a640c843318d7211ea08ac11515cd0c465d58af0861f38cc57642198efe0862176c36715e10b3e5cc8ae4852f37b4573406b814601aa143c48b06810a0e2bc83f084f30bb4574423d859e2452118cc0515e107861c28aee832f065c26f41d583121c5a006c00d04f104ce4078132832f14c454a40a981522bc20adc50915c903be1af840b0789038e5268bac815b28cc521404d95c6034402688d081532b8c07780c715de02a411383a901c60d3402d850506ea153c49e80ad02b6285c1cb8cde82b72b940a283c081c702a420387d9149a1fdc07783a915ca126c0a2854f127a005c5ea8aad0bae217c35e8ccb12f102a624d80a915c6031c071815b15c6031c577859505221cca0adcaf115de092c3fb84970d5e0d9c1f481390eba002425a8a4d1392175c62a886315da0b4467a84dd061e15d40f183170a86056c148849481c71fdc077819710ba0752054c0ef01c6065c57281e101521fdc63d41e195ca03bc2538a4d0fee2c44519875b0d5e0bb40f885850b42158443788710b9e1ddc3bf854d03c1038e57180e31bc62b92071cae314a61fdc19981970d5e03bc2538c7b151e126c3ec827f1bce038c44a8af711c623b42b0878b10e21bd4392419795c612940cb823115ca10bc11e82db198908f6118819715ca10bc571834d094a0c5c1438cc4846312940778b1103a906ce5478282832f34dc0638ec11cfe0a5c72e80ef10ae08f47258e151092353463e8ddd0a66216c4ac81971c022b8c44a823119d212e45cd8d5b0a3625d42fc899518562b9416d8f13094a35040d98337071e38247328da51cee39446268e61180639cc2578ec510d61ccc77842318462254c3fb83a9151e2e1c35781f108d6131c39f855b11120cc461941f18fee293451981f10fb21a8c1d48a8f0b9e164c47385a10573156c61942979a6e1294077823112a60c5c0638ec11cfe08f47258e151092353463e8ddd0a66216c4ac81971c020ae467484b91736356c28d89750bf2215c72e89951856)) (q (ReplayFast.packedGroup 6 0x254c66c4043951e1f645b1888f149a202c6a3403b8fb2010442b8e5d18fa005c5718acf19ce12e45af8d791bba2e6c1108d37135e367c1d28d411c2a2b947788a4d0076010400b8ae3159e2b9432c814d02921674035403b83f2197c0f7877300721ad45478b11186e010c3fb899500de033c73f803b025e044c0f88093009a254c44a85851cc225dc18e856717b206f42b4806880df1c343d2403b837e0d5c01d859c80d7005c0a6814902a22934778804110ae397463e8ae3159e339c25c8b5f1af237745cd82211a6e26bc6cf83a51a82385457287f71b963b04035801715c62b3c5728151149a1fdc6e58ec11de21f6402088571cba31f467384b916be35e46ee8b9b1a6e26bc6cf83a51c2a1ad445c81b7186e010c4ca8a8f00de2a3c35a8ae5149a1fdc3ec83571bfa374c0ea888f03b2351c57585dd0eda1112037c12f0d7601342168535012639842b3806917b239fc48f8dd315422a9435180730e3a21bc4388767016101ae0fa8dc9199a1b3410281ff01a2005c571822103ea33345678041016e005c571822103ea07fc3668acf0fee052452687d90082114c225806b1bfa374c4478d4700ba122425688d10aba163c06a80a3014e02ac03a825310ea01bc0968bd118b609ec15340b78d9a1fdc0a68149149a1f64479843f189630c421180cf016d0346700884914661aec66b81cd143626546e68e4b071e10b429a80d1111e2a8455283f10e3903467608e7f065231340348bd91cc23944097803908ce1194768868b0465033e4478d46816f1f64413806b12a61914262406b840a1f644138d8512a6172c5e38c6d00ba1574037806b0d0502c647a8afc8127216c6a68a4d0fb2005c5718d3700822b3c63e8d791ca2394c72583cf02e2158c089809b19f901ce57280ad13461d64560893f18b901364248bda808721240e640418082005c5718aed0442173424c823703822eec0a781f90ee62b3c572804d0826016c547807315de114c5198b11008606040c486771a32006c3178c0b065e02c2021c0170082053c57182210932197c57685cd03f208dc0e0804d151e0a2402d8c2117761ad4021889f05ae29940538b1311a215743e88dc28087005c026809315c62b3c5728041029e088424c865f082608dc0e085cd05122bb40fc807315de2c44519836707be02842298a8f00b630845dd86b5040a1dcc53586631c06010c1b38a8f09321f6c3e887d70fc62bac5908701091a0ae2021c9c5016e1ed40678aed008613d45328c0b049e2dcc46840cf838e2bac063cda3090502de5068a031385024e571834901aa30a2039c041002e12640a7804d15c62b3c5728a2d046e070411085cd00b62bb45dd86b503f2197c5478ae50bc62b8c610877300e622742ad87010126148433b409392c62a3c5718aeb059e30f414b40738ffa18a4049404d80e62bbc3ec8041002e2b8c57682210b9a126411b81c11776252c0a78a8f0376202c22981f9159e2b945888a4d1466013436382d51136302c314848d17ea314c3f6864d049e15640d18b168153077c0f6407380822b8c0398aec812728f4103840509ea2fba039c0170442173424c823703822eec0a781bb03f22b3c5728b11145a29343ec87fd17de18a45fa82068083005c04981b715c637d40398aef15c6005c567804102a22b9451683c68127126c00b8ae3044202a40498aed03de06fc0e08daa8153126c00b8ae3159e0104039815115da052404980b715de2b9451685e30ee6081c0ee80a8816f1b740e08daa81532a3c5778963145a178c28587fd09ea2bac61981cf0996156c29f8be8812701cc5778963002e2b8c5678ae5145a01041108a4d078e018431781f90ee629344058ae51622258c51685e3151e37f43ec894b1816017406f82230fc20724344407b80ee09c2039caed05a201ca03bc2fb05fe2bea026ca8f1bfa1f64526805d009901ce00b8ae3044201cc0fc8acf15ca01ec5198aed08a601dc020404d809a02ac468407395da0cbc03d801715c62b3c0208ae5146620040a8861b1622024c3f78aed029a05242b68073038236aa04ac8ed174a254c16340739466200457684531586312c618849300e60bc402f833712222042049c01715c62b3c0208ae5146620040a887ef0fb22934547891f1a8e1db4475407b8126005c03d849b0cd5024e00b8ae3044201ec0fc80930152003402d8aed05a22bb412b833f08a62b8c70783af061e1fa45b981270a0a18cc1a980950c2502c657187d90e3a234405182ef0b1d0256236809508f101ee571809315da0cfc0a4807b04e62a1a054caed04420bdc5c6807b1ad9024e57682d1015201046fe805d15da095c19f8453002e2b8c5678ae50442383c1d7830f016e252c526880b0fb21b1c6fe805d08a605440a68dcb0fd230c4058812d012606dc56186ba816f07e45b986330aba1dcc020894b149a202c3ec86c71bfa01745768257067e114c00b8ae3159e2b941108b11151e013462b8ba50f92302c34d8629091a2fd46bd89fb1862259a058ca9115c6088429e80c501a21574472820f0d35024e093825708a62b8c23684770126184c03a868301ea03440698c5b134102a6020894b149a202c3ec86c71ba637f402e8aed067e114c00b8ae3159e2b9411080a9113e0b5c16c8bd103f20132054c36108a6111c548846708c60e6422f80a90982) (ReplayFast.packedGroup 6 0xd9c1458cf5196e048c16a426184560ea44498a4d0219068e05b8ae9004608ac3ae8aef0f7a29f449e854f14560ea42f7896307b20adc4498c88804702dc57482e715ca2b8c24d81bd00f213f43b6893d0a9e051451982610046068c5fe86a484c30b9c5728ae3093606f403c84c114661fdc3f7421f927a2bbc53e87bd14562a6c13088dd043d0b9e0de8b4715c5075624d8ae303aa0b662608df485ab050c1f4808b1b9d0b3e32e88bc84172b940a284fd14661a920dec1bd15de02dc1058367092e0a2c167891315cd082e24d820a859f125c571823715cd082e05b8ae904161acc3b8893d15ce0b3c3ae822b0d5e22ac571834d075204345208a4b0c8230a2167cae914e22b9457381351ade2b8a0eac34d04420754614420b841602dc3608ae904560256573874111e2157404a420b95ce02dc1058ae715720884571420b95c60d346fa8221185213040ea4095951e02540c141bd841602dc49e8ae90a9e200454d81bd111e2ffc60a81db0f36313c16884530936164c46688cb11e635ea0dec57d0aee2b8c13081bd15cd076e3de8a7d127a153c51581db04c21b2c55d85db0b26333c4618c5f09e61612166c28b092e2ffc310834d15c5082e573820b15d202dc24d8bff05a211a4175843f12e60ea416381bd15c50b1e6ac8bd484172ba457380b714e22b9449e87bd03b60b1c3de8a7d127a153c115820b0b26230c2f98584858f04d46fa8ae283b713e40ed85ae857f2b94314895a857b113423083f88427084c6d68afa816f2b8c57380b715da33d45778a2b05160b4424b8ae9046e0d344408321057a200453082bf06421abc3ae8deb0fce2d2c2e78b08857f00244b18d590bae2f8a15ec0b705162bb416884971a59032e57284fd0eda307406586288573150c33240f998c21e7a05bc49b01f20ae457380b702a237d457142b995da2bbc67b8973149a220a0dec49b044237d455c81bd15c904ee5de8ae481f31fdc5268d24816f2b9c15c8aed05a232fc5778453057a02dc571822708e2016c1a68cbf15de121c1468aed05a204ec24d8c291b66085c543846101f10af652688830936312a15ccae5146618b43fb87ee816f2bb465f8aef08a60b4415c8ae300b60d345478aed05a22ba409d849b0e7a23c4079874f0442021c153855d000a02dc5d842b98936312c3fb88c4854f1abc28281b30dc60b2424142358f4e08d2139c51f06e909c672e836a807710b42b3803a84c324f44b4896b08fe333c4ec403b8a6a00ea0f8c3e503e1008e145802284a70b6c16e8bd11be9092e23f871b0f9508fe51980e28467254c1a6822284632bdc3638788843309341b48d1a80cb2b8c478834d00c903d61e782a08137339c633809b01e9083e16882e70631055e1a38156819f397409780cf1cfe247c6a34207833a1342102c4fd115907a647880f30c250756572893d0fee2f140ea81e8840320045198b3e83ff2b943b1842483eb04d413a80591639033e760836b18563b4472880ce83e30cb465941ed8ffe185a0f4cae5146623ac69841d9800e17d20eac5b90a95072e0af8cb8837b28cc0de40f9865a03e419c41c99cda39bc17e8af50606062c20e8338838f35bc6718d2c837b1fdc5c241b5899e0d7a0c2c28b02e1033e730818512ee033a0b8c34d0c41055e192832282ab3b44760808106d608fc615818481630d3431040419da23b042f580b11da23b045778c670bd60af47288e6117b23b1476a8b0500823b941cb8ee30a4627a44f381710f4102c615e8ee10161008e0aa81570045068e2bb8544830b3b44736830510ae219c10c41758fa623ba0b8c79f098503de762838501ee0d6417486c307a100ee768803a82b72da4241412d857e3942094ca330cad044e24d8184821f07a42d840f78d860df207ac79f0a7100360068af081e72b8c11080c081db067411082cc81af0654270810f08410356572876d02b5034e1108d6c81a3223c02140cf989a20344cc8bd918563b144d68ed51dd603da05bc7df16ed005e5508016815b02b42b14043951e010a058cee91ca2310c02040ad896e365a055c2310a61029e77887dc8147202c63240958bfa2ec2049c14f02a21fba020c77b008101ce1448a7e80cf1fdc5574041868203b201dc80d0d86019a006c49b0019005e496876f1871003600b803b15c6088404a8ae3002e024c51c8017029a2b8c5678ae50082003432c80930dba070461887ed0d6a2a3c5888a33029e00ec039880102a21fbc0a4892b0752223c02d8221069a20d448c859d0b0636ac0d9855d0c163754636409583f2028c0f74093951e005c01d807315c62b3c572800d1466053c40081510fde2a9455080410752223c3b980ad07e2025404987d101ae2c3c4d18c5309ea073a006c01700762b8c11080a70076003457181490ebd029e0fc80a303dd024e571822118522c4c4a988e880e72b8c110807303f2024c0f740a3837e2b8c02d8221069a2b7c2ce8583185202ac616409395c62b7c61d4073829a0524571822118760d342ce81f5063a02ac614406b88a615b4479403b893600ea026c3ff0c85010e3ec894b1a1d00ee00b8ae3044201045678ae50fb200ec0a7823703f21ad43b9806f151e010c447894b10020f52021c041002e2b8c567803b046e08842e6814f03822b940fc87730d6a01bc02187c3149a1f643fb81f10226)))) (q (q (q (ReplayFast.packedGroup 6 0x264011802915ce019c5718ae9005612745778bff05a2140c004857d01620f5c01540b1862e28044e4409995a22cdc288845108ca31cc04c8aef15c61d1c3ae87fb0162250c3f9858b06a2272426585df08b617a2058c7fb15de22d4541875d0a92090c26585e30d1a14041e5817281330c5c52689c8810f2b8c0148aef15d22ffc1688023093a00ac14588db00ce0af43ae8ae7012e089c23780870cee28ac1a68321054a30b44918b95195e065a043caef145628245c7406795de00ac014802315d22a8c5538a0f1402019c015802300522aa457482cd15dd019e058808705a22ba40148aef1c32008c0158a011412283c4fc8b8715521abc24e83711bd614443f380671522118c57185cf0266218c50c8ae700ba1ec409c840b01320abc0c88cab068502c60588a0f13f21abc39f82c70f62158450c40b1838a1f6457386c5001235246db408795de2ffc574402b95d200a4011849d170e021c08682d1043e33dc35f8973005604340148023010e087c24e8cf706de2aa457180b1051a2b9a015c7f701c629345738ae30fb21d74004822710ca18c44e488291046173c4a787e5005603240448954843f00a465f8aee821b00a40118ae90eba1274576854f127a08ac1d48ccb021a25c4347897317aa14ec53a8092821b043404380290046087c5748b870eba0ad4014875300450ad615a8ae715c62bb42a7875d1aca05fc554849d090e0a3415842b58fee038c52687d916f621940048ae68563016c09a8d4b1a59043604380290046127410f8aed127a2ba42a7875d021a074c0c08d3f16361fdc6aa89ed10c5087e5748bff15dd021e0148023170e2ba424e808715ca38645198aef02fe2bb45968cf682ff2b9427e875d127a08ac353817e842729342b087d910c907565768825059d021e0148ae90d5e008c3ae849d0e861d4c0ea808712e633dc576854f127a22ac53a8093159a2af430382df1489021e01481d500461d4c5748b870eba12741098cf708a60b441b082b115222b9c004821f010e1abc3a18ae7159a1d4c3f582b5026a001457188f101e608842ae87df16ee23fa15ac483059230a2109c1d5004600a43a9874315d21abc3ae849d15da153c49e88ab14ea084c22c82b505be35f454b855913c10ad60148ae90456008c24e843f16661a5a049caed0b2624f42a78a970906024c6df421f86c21fdc5968a4d0fb20ad2109caed127a153c357821315d6120c1348239117a1c0c16f836284272bb449e854f0ae22e8467d41d595de258c014802315de28ac5c380e2832f090407aca610905033e2a485590b4e09a45c9406795de292424187b91ad100a657380290046127411b8ae2806f152436c4029843e2b8c01b8ae715d224c457284fd0eda0ae40658aef03462bb4011849d0442084c014857b09761a3c0a8823e806f2b9c07a87d9149a2ba410f8ae3056e2bbc6bc8e0118ce139c673853117360d7c2978ae5146613f43b687f71de2008c24e8df504a634dc0a886cd135e00dc5968d9f19ee25845768e4b1b7a019c0ea85f918fa1e7c333838f032e321c06740f595ce2ba43fb821f15ca2b8c15b8aef004612741b08cf715da36f4033866718fa215c72e8e4b1d8239fc6bc8e0118ce139c673853117360d7c2978a3309fa1db44248ef103aa37d41298e151a6e054471685c512ea350401b8d9f1a9a00e42fc879f071e14e409789950ac630ac07a42b78276098616c8ae6843f2b8c011849d15720884573421388a60b44479402992622b943b684fd05722e7c6308c471466256c2248a61057e281c014418f951e1ee461e818f0bfa2f8a105c88f043d074e576836108ce206c5eb402993fe0b4c014848283330cb410183f48047126c01140ed92d637ea049c45919f5008e5748093004603b408c8198835f257434b411999ea2bb41158a4d18a9008e011809301da06645738ae919ea2bb411581190fee2b9c0f6411999ea2bb42a7875d0d5e1b040bf81af030e165408c88fd052611640e941ed99ea2bb43608ae90d5e08ac49e854f17fe0d9c3ae817f07d2165408c82930b3a10fc22c812310fa13fc2e78791077227bc65a8d3f10c500ee75f803b15dd06665738ae915de03b404980230fee38643ec8a4d0d62258c31f863d017206645738aef17fe0b441b8840b11e61444226845108c60eb4571860d1bb50666004886310e60662076c0ed00461fdc57480930eba2b9c3ec8a4d10ba07b400485d710c618c4105875d0a9e24f40c18585112e0cc440f8829119e367456a88be84172bb42298cf705a225b44b986cd143e1d3c15a41ed86c233dc576822b0d2d06f657384e719fa02ac69b8d4081db024c65f8aee812703b45728ae714661fdc24d8ae3012635ba0d1cae50eda13f449882b90a9e2ff410540ed89362b8c55c822115cd039609a80ec816f088455c4023816e2ba4011822b0eba24f40728ae509fa1a9c0bfcae509fa051451981ed08fd043623383610622161c115875d127a153c40d86cf0f5e332c36d82c10dae34ec32784f917aa1e7457184a3069a29b40bf40e58346008c05b8ae904561d740de893d0a9e126c1d48261021a0fa41b3814305160d2c67a83fd1a160b54397805f15c617bc53388af12ba080c5ea8183042622ac19880e50aba2de2086c22b021a0cc42ae88f115cd04361d48a4d0219098624d82df04c2) (ReplayFast.packedGroup 6 0xc2a7857d0c4a11d46b28cb1005203cc0bc859d1862240201acae9000621640df875d0a9e35941588ae2803300145748aef17fe2bc4001800f10b2096436081da800b003c00281b715e10016573800f15e206fc59c8ae90006153c49e86b510b20064571800504420d3402d8c09056206cc59385010f3a14f200cc00f15e22b9c59c8ae90006153c49e8019182a2b8c1108b2717fa060c3478cf08053216465887ec80332bc400c8801001e2164573813500062ba435a841906c200d45718221069a016c07286ad018200a434483b501d605640b08386806b153c49e8a7d146e2a6c027402995ce106409a8ae301e627ca00cc00f15d22bc45778b3900322ffc0028ae280332ba40018801182a082a001c003001e2ce4578400590b205c2001caed15e2000c00781c1037e01cc5714003800601145748ae715da07fc578800f026a20042be893103c6079c0db8859182a001460a8801155228ac07680b9027e019a002caef15c603cc02d834d003200241538cbb0bae00143e8868f0fbe00ac0bc83a306ba1404420401b95de0d8422981bf03821fb42b687e9049e016200ccaef06c2114c0e080990fda04f402a801916562bbc1db83b5146a36e458f400395d2003c57881b715da06fc0e08ae300e624c4573805b04421ad41a68b27006a2bb45718af1001e2164543832d05a2055c1a68ae9036e06fc0e08073182a2b9c02d8221026a1ab4206800308a62a3c01480c100ea157401d845315ce08a400d403b80760db4127824703d22c7c3ef8091013a0e8458a403595ca13f4519820118521f9454780350b9d00ee2298ae70d5a04d442c8a87065a016c11081b7037e070435a87ed009612340498cb90d1e059c0af8191162a293420e86030672272c38083c302021c4c1a2843905c61212014caf115da0b4400781b70006114c5478ae7026a2b8c20686ad15d20884593885902ae0d340df81c100e62004498805b0d6a28ac0148c29018201d42ae8963098e063c0f4808f00fe03a4184807d007600441b6824f0fd2091c179825f024e0c1c0158905131e2bca01dc00f10b2016c0df81c115d21fb40258b2b01ce20f43f285bc80072b9c09a8ae3081a2bc43568aed001e2164543832d15d20d340df81c100e6200402d81b70d6a2bbc51580750aba00a454784c7008a2bb40078af1037e07045718073036e2ba463e8ae7159604d4400893100b608847268d791c02139c69b81b50a5e133c6ad8d9f12c217e467e80ab117202d41388e0910b6353477880471b2e158c6138e511cba398401d8003039100a6573813510b2016c11080290d12072c3f6408981ee01a2039c9f702e101661cc8b1e806b00c401a8c350d01011e6338527096e03e4674404580e6003c57881c116722bb45748ae3030a305405880011446003c0e081bf1672061457481b7182a02c4000847d01120a2402c8ae515d21db40078b39030a10945778367037e0704144840917220f9404c847d00aa2b9c110800f16722c84463801903f20114052804681632ba40a28ae50eda374415f409985ae301a044cae9001e2ce4044818515c5016657380590826240c68c88c70032047c0928044811324c460a80ca80e72bc400781bf03822ce4044836700e62b9a044caf1001e2ce40df81c105120224576817115c5024e463816b0d590226574800f15e230545778143037e07041448ae701121be424680590ffa11fc2028ae30442231c33b815f0d5a280c11d408995da2bc40078ae915ce2ce40df81c10512050c5778413145624c44058c9f15c634645ac822100b619dc0d0816502c2231c2b6847d048e1204255861d0112258c5c780f4811315f43564087959631a2033c525100228ac554893104de02f447d402988320dcc12e805f005100ae526802c80530a6450c402597a21d82011c54f1b25006e5738c2915c6016c110813508321a2406e89f302b2058463a400f95e2006c0078ae90052008c012849d19ee2bb411581ae804b006c007897306c217dc695401b95de2ba45ff82d1001e008c24e802515de2ba45ff82d1001e1784011897300360dc44eb88d708aa2a4421140258356061c21f84591505006e5778cbf0051003e012802915d2003c0158cf515da24f42a780230eba12740338023093a00a4015800f19ea2bb4012893d15d21d743a3874d15c6006c08c406794ea074c08c401b95ce33d4576836708ce140c0e9881b0236054c20581070b0e331c135818917ca2b94519801a804b00a4574800f005633d4576822b127a153c01183670eba127457385ad004a00a43a98022804b2fcc53a8d010126099c11c87f7004a00ac0078367004612740148cf515da16b43fb81ec804b002454787d9149a375c4328585103e2fda007cae900461274014802b00ce2bbc5ff82d10a06021c04c8ae30fb22b9c00480b10a22038c57480290eba0264043802b00ce008c24e8aef17fe0b442818ae7001202c46e28ad115c61f6414880c90a923524371826704d208e436a88e50206254c00787c301120092071ca4d0c6227244a88321154628245a98d4281931fec2e78a4d10c502c65778ae917fe008c24e80290056019c1688503010e02c457380090fb2253c500863081630f5c015409995de2ba45ff802b05a200a42be8ae30c1a008c3a6813b010e019c24e8503057a1d7457380970012)) (q (ReplayFast.packedGroup 6 0x386435a81e7038206fc013403180120714109886513a2274c3bb877f00e100a62ca829315e2003c14887ec804f1d740338ae7012e1fdc515837105a21f0c106802707d62cbc5868b4b0ba2132c22c854311f2117c2318ae30176055c0008c731a5e11fa010ca7d0581006e574800f15e206dc014870d0d6a006c57284fd0eda28cc60685dd11d600c42a18d6715ce1304314870700b2357c00082250d122e0c3f6401b9c02000c70a8d7915d2003c57881b709ce34dc2678d5b1b3e335c5738cfd015622e40978e09010204d4014870d037e070459c86b5007200ec77887d90bee2a3c526846b098e0894571855b042a1ab45938033004206dc2fb8a8f00663b041018187149a1ad4571846b044a2b9c09a88491c2a38042738d37036a14bc4ba84cf1ab6367c66b81cd10b635341b080e5179626640208ae7026a1ad4037816315da1a24029801a808333a40258563079e394c4bb8535054239fc4bd805d0d1206cc684819f02c205641a783471ab900864fd8515138a25cc34782c305ea123422284590fda0084576403b8e1a0d9c3e18211149a1f642fb8a8f08d6131c6bd89fb0a2a2714112855b13ea1a3c16184f30c6a2c9c338878100be145a01cc02915de00d62fb8a8f0067275c5268963168900a6001800f15e22ce43fb803515ca13f45198039001e1ad4574803515ca1db443e8a330fee13f44258029127a110c0948a7b14ee19a42da88a515fa2a340674029801e2bc435a8ae90a9200d4572876d036e1c3c47081031c02000c70a8d7909ce34dc2678d5b1b3e335c6738531117204bc7048081109206d42978975039a21f422c8559035a01d4760802910b635340df81c116722bb47268e51151e2b343808ae719fa00cc73f87d9149a00ec16887f706ce1f0c0a789bd10be017427483c90706017c31a8c4680773bc403983cf0ac631f404d40398b9e355441e8aed128a0b4462e8af6806700d45748c150162226c2ac8181006a2b945198ae90eda13f4498894b182a02c40198174806b00e442b8e01000638546bc8ae9001e2bc40db84e71a6e133c6ad8d9f19ae010c2e7803500ae04bc70480810076392c72889770082000c02185cf0fee374a020ce7f189a01d442481b50a5e25d40e689991d8214d4674802910b635340df81c116722b9c67e804b1596158c1e787a717b201a47628ef1070a08441e08e5d18fa010201dc03910ae000c4248e151af23804273800f15e234dc0da852f12ea2ba40db84cf1ab6367c66b81cd0086173c01a8057025e382404089991aaa28bc51280751d821fdc42d8d4d037e070459c82d1008a3bc401d85cf0fee374a01dce7f18562bdc4a88ae318fa00ec2b183cf054100e600188491c2a35e470084e7001e2bc469b81b50a5e25d457481b7099e356c6cf8cd7039a2bb4726838f04e201d476080551cfe30ac59c81c1037e010c16880451de2173c3fb885b1a9a2b9c67e81bd159600e40978e5115ee09cc62e8c4d18fa25140348047048a08d202ac0030086173c3fb8dd2808b173c3fb87c3137a2bda021c00f15d22bc40db802900fa31f40d6879f03020a3c03a8ec10006212470a8d791c02319c2738d37036a14bc4ba84cf1ab6367c66b81cd10b635340df81c116720154704812f01022664021893d0ab206041b383e902861f0c1ee808b00be01144a7820f151e070a022c1230b4a0b7c18f89bd09b5010e7788043001e2bc45748ae308861ad40228a8f0ee621fc4548d828087392c72889770a6a01fc447804280ff39fc626806917b21e9c5738cfd079e2b2c056407d805201d40d6879f00fa3bc40018d7915d2003c57881b718ce139c69b84cf1ab6367c726838f1d82212470a8e01036a14bc4ba8cd7039a216c6a68b3915ce33f40de8039025e3944571807f001e1ad457881b715d21c3c2ac8a8f0e021524022877311c209b44988c1517fa1f2423f407f9cfe01cc1e78c7d045901f60078af115d206dc3fb81bf03822ce435a807782860fa41b38aed08a6156438784ab05a206643e18a8f0cc626f41ee8acd0e0204ac1128ae70c060ffc3ec819303361f7c03b825505f214745ca407580ea000c0078af115d22ffc51587f7167201f40078ae915e21ad40338773008a2b8a03ec5cf165e25141688c5d15ed01d60148af115d22ffc2298a2b0fee003c35a8ae509fa1db42f180671ace0b442e78b2f062a07942ff8a190dbe266c2c5898280e709cc62682710a6a08d4044402995de28ac00187f715d2003c35a8073001e2bc45748aef0d6a2b8c01480670ee61ab457340298006003c5788ae915de2ffc1688b39005101ce57284fd0eda178c0338d670b9e0c540eb8a4d10c5019e2a48bcc80b306ac0c38ae509fa28cc59a8a4d12de19e202ac00f15e206dc6bc8ae9007206f2027c3e902861f0c0cc81571b9e1034355404b95ce33f404340458d5a2b9a01dcd3719d22ba400786b518ce2b9c29c8221191a322c5938640806b1fdc102402994561fdc2e78b2f06a22bda00cca4d0fee173c693400595ce06745f54003801e000c59c8af080072b8c1a68ae90006153c00786b515e200145728c0d037e0704571876d09fa24f40d1807318121e746148ae6800b2bc40078b39000a000c0078af1036e1b04574822b012a003c0028af100322b9c01a8005001e2bc442c81bf038207ac0f18ae90eba) (ReplayFast.packedGroup 6 0x258c760801915e2000c24d854f036e094c4138db3196e254c26d86ed0de612fa00ccd4d1a72367c03b87951856006435a88b900de34dc156842d003d00665768e4b15ce33f442b804b0eda1f6403c8ce710b62bc424d8ae30006021404382210a9e094c4138ccd1896254c26d845917122c8c2ae85dd0031021e5788ae31cba31f46338527093639fc273808d17360d7c6bc80951a9a34e46cf80770f2a021c35a88b900de027c69b82ad1d8210b4615801e810f2bc45718df502a208fa00fcc4d010e2f6473080930ac614e400f8d96812b2bc4001849b036e094c4138db312a6136c37d8722810b3104577407995e2126c3ec8a4d00961db45738aed0a9e000c09a8ae312fa10343568df51b2a05a40b686b5037e1fb45478aef18261674126801106da254c1a3834f068a347c1c18c6d07361ba467c83bd1985015e526809480972b9c0018ae500962bc424d8ae3008b09d409a8df5037e0112025cd7919fa33a4293808d09ce2e6c5738ae5159602146cf813515da215c73f835f0a9e392c0018077149a1f64578885b151e126c571822100f237d44be8b271cba353435a81bf00ae1fb469b87950096304c15680010ac6254c2168093194e31b462685691cc22f64043896314fa36345a584cb101e1b943748af70d8e2d141d1870881332c444978dd1006230ca04bcaed0b32164c165409592a608cc653871a81273854096408795de3b04043408b800624bc49f849b0e5502265768aef14fa258c241837b0f761ca44838726810f0eec1e0808705d20b94044808b0cea3b44563405994f2016200ac76d0bc6324c1894011802200546d4408f95ce0524069408d89ce02ac573408b9dd6029a044cee9014d021e7788358810b36644264063900e018a040c68f049501ae0358af080ff2f0419940599542016200ec499003900860108ae880cf019c574407d9ae62ba203dc49b111901be0378ae8802f28c400b407787660e9203acaef005e0fdc259847c80e7039457340718e6a2b942f1876d145a000c573822108322f444f585f509c2140430186510c0a1aa43508e1e80db23cc6f58453010901a60df81c1178e044a031c7ad08fe120c2ac87c880372e3400d4059926628a445b40558af61de2029caed14fa0aa200ec37100390146576859314fa2da42cb8b0e808f24bc574854f171225fc53a8536803f007c06d402795da1b04574875d0d5e153c2ea80210bda29f45e78b6918322f5438d802708fd01065728221026a20c4101821706c20fdc258804118263434479834f068e228422c8cf907622e8c2018431052a0a6c18c4045805e1674696404395de0fdc1b0897d00821fb447c80c30f0901064be84b10b3900165538004807f1d74576854f0db61b5c49a822f0c9d00f6001893d041100ee1038ae680731c6c141403384a201ea007cae50eda003a012c02515cd00c62788a6e804f13b4241401d84ee21ea00dcae7026a034c01e400f8c5e1332002c951007d000e001800f036e2bc2001c7f715d2000c5ff8aef00362bb4360822b15e2003c35a801d151e293434b83a90d1e315459985fd066636745a28103146a001200ecae90036000c576817f17fe2bbc360822b15e2003c35a836707d22a3c526869707521a3c62a85fd06662d14081800587720e1c0e8838880072bc40078b39000600143fb8ef100362bc41688ae910b6139c6a683650eba003c35a8e0115ce33f40558b9b1a72098c28d8961003a2b946738e1903fe05fc046862d1466149c5778e7f165a114c5b88027159a1d0c3f7402795de114c59688f909fa21247008e1519ae07342e782870bfe20f44a2806d034e32141558e5d1c1204bc1cc8154803b2ba4573800f15e2000c00287f700361ad400e80310016175c01387d9151e2934263895d0071009e00d800515d22b9c007800315e23bc463384e710b633f405582631c0235341b28b9b1a72146c4b0801d004e00c400585d718fa3b0456588491c2a335c0e687f7006639fc5478a4d10c621cc436878b0b9e0a3c3cf8559096e375c15586971c1204bc72680811ca209c41398c2b189a01a45ec8e5d1cc100e643186310ab6236423f868f173a0e52019c0031bf900c657387f705a21ad4109805d00121a440f38140805315f4554859b113637c2013c005197e006a00ec01b000a32fc577400595e2125c3fb800515ca13f45738027003a00a400d8ae900122bc41b38453151e000c3ec82d1001e1ad45268611011a084c43186310206173c1128ae30f16254c25585490ab2105c301803107a60f2c31b838304aa0f6c21e403195d2006c3ae8614800b2b9c013801d0052006c574800915e2000c0078a4d0fee218c57186b50ac208943c58ae70fee29340048a8f0bae315401883e906ce2a3c3ec86b50956156420b8603000a0404015868f092606fc03b40318b9e108c2dd84c68053006c57480090006006c52687f716fe218c2fb87e70b9d00763fb800f15d2006c578802705a20d9c6868663075a118c1cc8029003a114c35a8ae509fa2b9c205875d0c2202343168a33020603541438ae30c6e15842e783cd044a12ac08a805117a50076573840b06ce0fa409c801d0c6e03f4571828517ca018c3ef815903e2376c45080d88053006c0138ae715d200a470c402780062ba40078af100362bbc3ec8ae70d6a1fdc526803115de))) (q (q (ReplayFast.packedGroup 6 0x1fc619847f0ba62b942518233182500562bc85750d1e0e42008c54f0eba000c4558bf3148a00542808010802b2a442338d830846120a008c1b71b66110416e82db18622f446ef4007949a2b8c0088af1151e005c001801b000e226c4b788130fae270c2fb807b151e351a003caf1002e000c571807b00222bc400b801515de114c60a800715ca18a43b68c3309e2000c12b802f12e6259c58888151ba2026400d8a8f0fb227ec3ec8aef08a6000c12b82d106560bc426c8d47121e16a2017c011182a001c5728b11102a30cc6e8862909e213543b6801b15e2005c57180031702171c03d802e806707040f7402f954a2a845478dd312961f642118507139a0e8c2418549048216c448685b51891001e578801700062b8c03d801700060054577825700222bc4229802f12e62c7c1fb84b3182a1a3c246856d088e047440c810312e220545738135067a006c5718221151e37f46e987d90a0e01740dc89fb006e2aac5508aa513e22b0c6c4842710ee1ad40198603032a0574573800309c206540958007034a035c19d84290106376201bc00310561fba019cab1018d00be00b8003002a2bbc12b801115e2114c1fb801b15c6305403d8ae7026a2bbc1108a8f1bfa202c4a587d9084634ac6e986c71ac200ac301829f091a0e8c01d8a1509062aac2558d8919da0e2a00dc01515de2b8c573822100222bc460a8a8f002e006c5728b11102a00cc000889b12de1f5c5f68b81155600dc02d808f11a200bc0a687ed00d500de00188211ba500ce0088c15002e2b8c578801500362b9458888150eda2bbc1b084530006095c57382210c5230cc24684f100aa259c02e8399073a0e4c27081490ada111a017c08f15ce106402d8aef06c2114c00182570442062c68b868903e633041ce80bf07e604240f0401b95de0d84229800304ae2b9c110813507ee006c58f8cc11bfa0e4c6894015949a004460a802f15ca2c4440a800f181630cc0b7896317da1f5c3b680590bc628b45718ae704422a3c00b8ca91b9601845558aa5002a2b9460a800f186600043b68ae704422bc4019805b011e38941cf851115b607040338070806730545728b11102a003c6058c330fae2a3c4a58035044500566bd89cd174e27444c786c51312180c01b8b150066120c57580150a9215643778573095219ba01bcae5182a003c61987d7151e2c4460588151af6351a019cae50152037c27b852c805f2b8c5788017000601ec01b401b95ce016c001802f026a0cf41108845011e006c14b8073074e345c34480b70ada1d24240839d0336067c2488032806f2b9c09a896300222bc460a8a8f1bfa2934405894b0fb2374c363804b149a004440587d912961b1c01a8963182a2a3c01b817b027e018a01bcae7026a00446fe805d15c60884712839f149a202c3ec894b0d8e374c4b18c15151e005c01b8aab15422a942888ab510ee1ad4032829f168a2d24380406580222bc400b8ae315ce088409a8dfd00ba0e7c71280371556144400183a7182a101423f848d047a1fb2025c1c519e2106c3e78aeb0a9201940dc83371312263424d804a80cb28740fd898513022aac0254037949a004440587d912961b1c6fe896315e23054547801717520b440dc829f088e11fc0e78b4508b2176c4ea89b715d600da025cb8907021b62011caef0bc628b4526876d130623042a48543136e18a405480df18f100465788ae3151e005c001832b00d20b4424d811300f6006418e87fb12a62bdc52687d90d8e004424d8ab904422b9a008cae500962bbc2298c4b0022273421183a309061564011404b84c2372a008c45309360b44001831103fa0eac008404795de28ac4b189311002000c6e98821105a21cc6d883d8808b0e7c12d402398da23944828e0e803f108c3be8ac080330a0418c40178032005c2bd85770d1e007c526880b124e2e0200bc01915da223c5738ae30442007c00b876d125e153c0188b6114ea2c445478c150d1e026440a87cb0fae1a8c24185f70046016c46885c10b86011455281d5148227744e74045911e24bc4a58928804720544478dfd1ba6293438e8b4f168a017446888f5154a17041fd401f95e2126c5788ae715ca2bb4001801f12c62bbc011804515c608846c4804b036e06fc3f6860f15ce016c1108ae5026a1674079804680972b9457381351ade2b8a022c003005e2b8a011caed0032007c4b789711ba22b9c0dd8dfd15c61a3c11081b1164e008a00fcaf115ce2b9409a8aed003224bc2a78003008a09d40fa8ae30442016c10e8d6f1b12030459386b5037e1fb42ce8001008e2bbc53e8067003e132c264807d187e247448f87110e1612f453a808914962852023cae515ce30c4124824d0fbe0762022caf115ce2b9409a801915da153c0018a4d10162b8c110897d1ade362459387ed0d6a00040228a7d0992007c61f84bd123e028a022c2db125e153c0018aef07ee30c412680111a3e13fc3ed839b005a279c57586c7123629d200fcaed125e153c53e86f10ae230fc023401995ce2bb42a7800300961db400c8af1093609d457180650e5634b402281c7003e0b6c21d8435037e07a44f58d9501220a8c5ab829d02160b14082401f836e094a00cc04b0eda2bb442b8e7f18ce139c67e808d17360d7c5738e4b1af22bc424d807919ce149c5718c7d1cba216c042808712e6) (ReplayFast.packedGroup 6 0x5e0028ae915ce2bb46208aef00062c44000814f093209fc00b83671a362b8c3ec8a8f0442153c6fa80330b9a1ad43f6814b181a123414e858500ae1c82002cae715c62ba4572800515da03444a5888f0002000c0a387d90442053c24c880b149a347436382371b12173400d87ed0b22005c577400595ce000424c8ae915c60884593800304fe0c9c5728a4d019a051c1f68a8f029e2bb42a7802106ce005c6e780050fda10444188237042e080c0248cf90d5600646df8441003e009c375811080432ba45ff8aee80331f6453a80b3006d005e00082190005002e57486c91b22002a00acae915de178c3b68a2d12c6004c405802303b9004e577896315d2178c4c18c93118215244d9401180020ddc24c8003028e2c82005caeb0906001e2a488e0800b000c000827f07c20132000cae90006001c0028af10d5e3054573800116223454571800b1bfa01ec008400195e20004001801300f62b8a000cae50026001c00286af15ce00544058c15151e15f43ae8aed0a9e24bc4478a75002e18fc29280010d1e1f5c581873d0bca23c200bc007000a202c554857d007a1fba009c007000a2b9c6fe800b00510046003862d000a2aa440a87ef144e0c6c2be875d15da153c497888f12fe1e6c4a9894d128e075457385c1185100065778ae7002e18fc5788011199600040098ae28023000c5778ae7002e09d431e863f18162bc42be8ae30026126c008401795e237f468e8009026e2bb200ac01715c60054578807b0005005e5738963000e0014554875d1bfa2934405894b0fb2363c0d4800b10ba1b1c60586af0b3600d42a087c71326265c1894015800e001468e8aec800b0014578401185b60db400840138006121c4be817c802332dc01f4005800e1d74001849b15ce004419582d108e6006423488270ff609ec3f68953149a1f64363885f15ee0174004800b0d5e2a3c0028ae304420d3c1a38013149a2b9c24d813715de328457281350089004e2358acd0eea120c19a83a310f2156c0098121154623cc5aa8415089a114430189bf0e7201b2009ca8f05a2126c3ae868f139e180c5aa818d00d90046573849b000e1d740018aed0a9e1abc0088ae3002609d41a6808b00b634b466c81b305ba0b6c00a85790f322fcc53a8ae500a2164c2cc88bf08b2017c03a401595da022c00386c10a9e1a3c0298015149a001c3ae8a750e9e1d4c441401595da022c2a780030b26166445f845900be01d45728c330fae1eac01240138006001c576801115c62a3c357854f15ce126c3ae8a4d0fb2001400a8895104e254c6368b230aba004c2468579101e04cc01d8af710be09ec02e8009001604840d881fd0d0611ac55185b108b2170c24188770b820e8c43c88d480271f64001849b112a209c4a98b23149a1b0454785850d1e004c4ae85fd0462273a00ac7d9149a2b9c0038aed00222b8c1108a8f0d5e126c351801502621234407813300362bbc00b82dd05b616745e88c310fda00bc018895300ae008442f403195da250449b80070c7e00143ec8a4d151e1abc018870d098e06cc235855d00ba1ddc3a18d2710be10041f188cf1c0a3602018caed0fb21a8c099801b15de00145268a8f0d5e120c2c98b930aba0314693805d10ee0dfc43c82831c0a2b940708704805f2bbc2bc8a8f0d5e2bb42a7849b0eba000c3cc88ab15ca010452280fb01fa07844fd8096802f15e409887d9149a2a3c357854f0eba000c413803b12a6015c0108c62802b29340038aed15c6153c573875d0026005400b8c2f005e218a00bc00715ce2bb457180130fb21a8c52686c1002e17dc2fe80810905009635184828043002c235401b95da29f401a815a80271b043478a4d0936000c030871b037e07ac0f18b111ab218f43008cf115ca2bbc0818c13008605dc227844b114100465268003000e2bb457181b7151e1abc2a78ae709361d7400888951742209c4a9834d0fb223943768013101e01542658aee8027000c24d87d911221b0454786af0a9e01642c240118006001c5768ae30a9e2b9c24d875d002209d41a6808b1a5a0b7416d8025002615e4407804a8027001c573800905b60b745e8821b15da1b04547854f0eba000c347805315de006c5728c330fae1a8c0098a8f15da2b9c170830b117e180c2fb8b15153a164c35484f70a5616fc614401397da1eac4e180150bee3162008c00715da2b8c357854f15ce000c0028011091a18fc2bc880f02660084577805505ba0b6c2ce8cf317a2045c0098ae5020603fc0188bbf15ba29dc0324011800e00140018aed15c606dc36086af0a9e2b9c24d875d0d1e018400a801115da1f643518a8f15ce254c11986c70bee005a008c82700c62bbc6798ae50c5a2c44619831b0f0e02045f68011126e22cc27186da8023153c3ae8a750021014e6ac805308fd019649b8b0a80ab15e424d875d00aa00ea031cd590dfe11fa030c7d90d822a3c357854f0936000c404871b00b3237c6198d5900822bba02ac0031686126c62e8db318c6119c004404b94ea1e640108ae500362bba01dc7d900061dac4de8ab680432bb42a780070eba258c53e8d9d061a1b5c01089971175007e3ec89bd1896007a01bcc2f10c200be0ef810e803707d433040178fb2001c3608a8f0d5e153c24d875d00061a3c6ce8515168a28d44db8aef06c20ee427f805f1c36)) (q (ReplayFast.packedGroup 4 0x416880ae802300040028bf10005003e0028003001e01ec571400f802e006c0028ae900060004275800f00020dc44b98ae9182a2bbc5168a4d162200440e28019002a26242f3400f8002003c0a78ae6801f2bbc00b8ae900361db40008b1115c628b44a587d91016293436380130576258c60a800f15de005c00d8ae3145a252c3ec880b149a1b1c0098dfd00ba00d45478223113e0c7c6228e24801f07146958da115ce2624301806704420cdc0c986b503ee058c007401b95d2005c572801b002300041b88ae71bfa00240088ae28037005c4a5800115ca050c0018a4d0fb22b8c573880b10be01740a3822115de001400d827d07a61fb40c685110c0638945bf401b95de258c0008ae300062b9457381470442050c1f68017169a33c400d8dd1158a12ea00dc01715d2011c5718ae715d2088459340198fb20acc0dc8bbe802f00140008bf1000500165788ae315d22bb42a7800100061264573814f04422a3c00280a1011630845778a7d18822b94078801d12c6004461e875d00921abc6b5400595c62b9c000849915d22bb42a787d9000a1db45268017125e223c4a580d1101621a454e827900de1ad411b401780022b9c0a7849900062bb40028c4115de0d9c52687d9151e2ba413f80ef1a362c4402f8e1b002e0024360803911bd) (ReplayFast.packedGroup 3 0x2ba4000800d15cd0006000849f15e20014001800700f62b8a003c011000600040078ae7029e202c0028a8f0016000c000827f0022252c0018001001e2b9c0a78a4d0fb2202c42f86c715d200145478a730012004c35a81c1037e2b8c0a3856d000e00041b3800304ae0f9c4b1851d009d001e0038ae715d22b8c1108b26800f1f64000836700060f9c574802b084633941c68aeb0906040c003400b84fe2ba4001800115ca13ac3b6894b0fb229343638c1514e6004c35a800b13ea0064347400b8fb200041b3800307ce00b428a800b19ca09944c58cee8027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408800080a000008040006000000000000000084000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408800080a000008040006000000000000000084000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408800080a000008040006000000000000000084000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 86, 91, 157, 158, 174, 183, 205, 207, 215, 231, 235, 242] 0x408800080a000008040006000000000000000084000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

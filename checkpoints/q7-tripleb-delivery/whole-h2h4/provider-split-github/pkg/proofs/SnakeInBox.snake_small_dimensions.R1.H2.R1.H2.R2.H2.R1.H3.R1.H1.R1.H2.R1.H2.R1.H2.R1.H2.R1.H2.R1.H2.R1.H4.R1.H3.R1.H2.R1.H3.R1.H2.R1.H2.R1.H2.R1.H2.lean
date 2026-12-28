import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc21742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c437831) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3646a855)) (.fork (leaf 0xee19c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda19416825)) (.fork (leaf 0x16629451883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd159b244)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619431843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x6704e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x20220430841) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11e88c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b44682d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e638c698b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xc217c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb956b236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd8daa248)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e899) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13623c45883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x120890)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe45c1380)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ba1742d81d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb5563234)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea35462895)) (.fork (leaf 0x398370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd55a3246)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1d432863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11f88e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee35c5b897)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12789e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842c851) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x11d80a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdc5b1360)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c48821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcd593242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1b235c6a8d3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x110197) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe75c7250)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c658c7)) (.fork (leaf 0xfa1742d84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762744d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb355f2bc)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0xee19c23827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x123816)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c66851)) (.fork (leaf 0xda19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac71863)) (.fork (leaf 0x14624c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be33c4f88f)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe05b9370)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1be17c2d81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xbc5712e0)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4778ed)) (.fork (leaf 0x16224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdb5af24a)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcb58f240)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1a233c668cb)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe65c5250)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1742a81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11b806)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0ec1a833)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11218f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124818)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e234466851)) (.fork (leaf 0xea1b434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc758730c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2ec568ab)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf24e)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x4e01c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc05792f0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b435863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd219c32863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16625449883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcf597242)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22644a889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x129822)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1742d855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235462855)) (.fork (leaf 0xce18c23827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1941a825)) (.fork (leaf 0x1662ac51883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd259d338)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x6b056)) (.fork (leaf 0x1be2844f81f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdfdb836e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 9 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6384f)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba56d236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1d22a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x114a27)) (.fork (leaf 0x1a224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd9dac248)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ca1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f89d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668c5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1288a0)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be3446784f)) (.fork (leaf 0xba1542681d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b627c4d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ea1d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb6565234)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141852))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd5da4346)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca19431845) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11620c05803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec4f89b)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021f43d86d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a432849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4688b1)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744c821) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xce595242)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe7dc8250)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ba1742d84d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1762744d88b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb4561234)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd45a1246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234467851)) (.fork (leaf 0xea19431845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea39462865)) (.fork (leaf 0x18628c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc4d82302)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac3282d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2dc4f897)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe0dba372)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbd5732e4)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba16c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb035e)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x121812)) (leaf 0x37c3f8600bf1742d85703e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac678cb)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc6250)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xc217c2d84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb8569236)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1722d41c835)) (.fork (leaf 0x1131a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11518f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd7da8248)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1a432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12222408809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15623445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc8589310)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x1da1b43284d) (leaf 0x115623444))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2644b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe3dc037e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce19431823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x5702e)) (.fork (leaf 0x17e2844f897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x2022043c841) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16625c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c23827) (leaf 0x131832))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1422741081d)) (.fork (leaf 0x340380600a113826048020) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x122894)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc758e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe95cb252)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xba16c2a84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c436851) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb1d5c2b6)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee19c31827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x15a29416825)) (.fork (leaf 0x1c629451883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c244)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x6a054)) (.fork (leaf 0x17e2844f81f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba15426845)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd95ab248)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae35469893)) (.fork (leaf 0xd219422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15623c45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10a16d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba354668c5)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x128820)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1742a84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17627c4d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1942a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea35462855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd5da4246)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xca18c22825) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be27c4781f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc658523e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x14227c4e89b)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842c821) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11d88a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb224a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844e899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcdd94242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe75c738c)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be344678cb)) (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a804)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2444788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426849) (leaf 0x123896)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x610a212422843084)) (.fork (leaf 0x13e25c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da39471865)) (.fork (leaf 0x18624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc4581300)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ba3544e895)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe0dba24c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe17c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2844e81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbcd722e2)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdbdb024a)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1b432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844f899) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c6586b)) (.fork (leaf 0x13a2444688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcbd9031e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5388)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb7d68236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1111a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233448851)) (.fork (leaf 0xda1a432845) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc7d8830e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac568ab)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe35bf37c)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xce19431843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc0d7a2f2)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b43582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x13625c49883) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12689c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e636c69893)) (.fork (leaf 0xee1a433847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x112a23)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1bc33847) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd2d9e33a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c66891)) (.fork (leaf 0xea1b432863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x79072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23646b899)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe05b924c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2844e88d) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbbd702de)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x1722c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1161ef)) (.fork (leaf 0x14224446889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12581a)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1b432825) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15626c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be35c678c7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1458da))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe5dc4250)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3446788f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb6d66234)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x720dc1a833)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x11018f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd65a5348)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233464851)) (.fork (leaf 0x1ca19431825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc758723e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da394568a5)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe2dbe37a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x87)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43685d) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbfd782ee)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d21a432829) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1d62b45588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b324a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e635c69853)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1541a815)) (.fork (leaf 0x14227448821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xced96242)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb4d62234)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd4da2246)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234467891)) (.fork (leaf 0xea19431825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea39452865)) (.fork (leaf 0x13224444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11f80e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a25449815) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12781e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x116a2b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbdd742e6)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdc5b124a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4c821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19a2444688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x121892)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6d8cb)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xc217c2d81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e42c839) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb8d6a236)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1a432825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1322240c809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x120810)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe45c124e)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1c619c32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x6604c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718a3)) (.fork (leaf 0x20220438841) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45688d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16626c49883) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1bc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x10e1a1) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744680d) (leaf 0x140850))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd0d9a244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x79651d865903ca083633180b8841710941f942098c6e28e2103ca770401081611781230405074e0e9808083ef1f643ef80b480b7016c51e41f5887611c40f8c49b093a02da0f6ca4106d20db453680b1147507a642b885b0171079651d8659011219520f1c89b1485011610f8225008a078611880b683bf172c31841d18db61b5c52941979d0a3a1c0cb89e31485073646988cd0171071e28983b2838b22c452241bf8f9a1ff20c4c3671481009e6368c82804b32dc11a8cb88047008c0138025031106ee4518a428107020c04880b4811f28e4045808f0c5d06de73880c91ce5062651e813d054a06220d9c0b90f1e228a076c3f3156a0fba052c0a501da28ea0d8cda31b6d069670780c71c21068e74881a281c328ec15680e08197032c74d41a381963a620cec19d148502c64968a44815b02b405887fa834309bc54c826a833f1d1c35a80af8d8e0254362408b811602bc05c41838c021702057c183015e1fea0cec3b7154e0ee20c1c08b0305066e4bc8afc8333390c24f8e44832f3a1428a8e86832b1ff457487fa81973a540658e96831721d40c541918df61be405a40ab815628e20c6ca390e8e1814318418b90e602d20c4c1b11479061e421884514a502ae3188ad30c5d023e0478163017202ac3fd418593d627bc5294183815602e20c0ca45116a2bdc457417f948220d4574883282a30544521417d948205f4554836682fb0dac520417b855a09d20bcc7470d6a05d20bbc7890ff905d62be89910d8905b6189830d016505a651e813d09e203d20b3c1ab1479058e42388410171057e31a8a3882bb22f40ae415182a2227c0aec8c10171056e31c8a3882af2a74389415384522a2c11241519486226c055889e829f0e741cd80b2829b0dc41bb80b682973adc76340f781ee345a0a4c0f71a29051e07b8d12828b03dc688414381ee343a068c0d1186105060688c2e827f0344616413781a230aa097c0d11851038e0718c22825b038c610412581c6307a08ec0e31839046e0718c1a81d303a4602411781d2300a08ac0e91801044e0748bfe822303a45fe410d80162fd2075c0eb1745042e0758ba0820f03ac5cf410581d62e7203cc079170503960728b72820703945b840e781ce2d9206bc0e716c5034e5aa80d301ae2d1a080c0d3168503f620183f081f7038451d40f79a16000468640f5834e28f2078c6cb15861b22077cb7b16fa026e2ec809b148503b62f68a4481d32fe40608bfa81c7305c60c813f1479037e6038a83181103666198c3501ab05cc51e40d1984a031461340cf97ca2f8c5dc8a7d1775002e5d3800b01b603ac5ef80cf17262e8c5d9800b01d601e45ef80cf17c22f1c5e48bb917762ebc5d080ed1721033e5e88bcf171229ec5c5400b81de03c40758ba501b62e5c0748b8701ca2de407180d101aa036406f80cf00163b147618b088017002c58b40cf819e2c9206fc0df165d036606c8b3c81ab03545a640d181a22d72071c0e316d503c65d38bb681df03ac06d807917962f345dc8bbb174e2ecc5d18b9501db2e0c5bd8a7516f9034e0698b31017a2cca069c0d3166903ae5cc80c31735036e03c80e9170901e607580ed01b6035c0698b5716b22d445a28b4716822cd403c8b3281db039c5b340eb81ca2dd2074c0e901ce038c5b440e981ca2dda073cb5f00062d82072cb6d017e2dba071c0d101b62d6a068c0d501a22d2a06ac0d901aa2cea06cc0df01b22cb206fc0df01c63b0c7608b0681c7002c58a40df819e2c8a06dc0d101ae2d22068c0d501a22ce206ac0d901aa2caa06cc0d901b63b0475f8b0481b7002c58940d9819e2c8206bc0d101a62cda068c0d501a22ca206ac0d501ae3afc75e8b0281af002c58840d5819e2c7a069c0d1164e034c06a8ebb1d722bfa06ac00b1619034e0678b1a81a303440698ebd1d762c02069c00b161d034658e80cf946a2c62005ca31161500260048ac1001503360048abf0015032e0048abd001503260048abb0015031e0048ab70015001e0048aa1001500160028a63000d03160028a61000d030e0028a5f000d000e0028a5d000d00060008a5b000503060008a59000502fe0008a57000502f60008a55000502e651b8a33149d02de51a8a31149902d65198a37149502ce5188a35149102c63dd8006815f1ee400340ad8f6e001a055c7b5000d02a63d98006814f1aa400340998d4e001a04ac6a3000d02463408002811f17ec003408b8bf2001a044c5f3000d020e2dc800280ff16c4003407d8b5a001a03dc5a9000d01e62ac800280ef001c2ab800480eb001c2aa800480e7001c2a9800480e3001c2a8800480df001c2a7800480db000c2a6800080d7000c2a5800080d3000c2a4800080cf000c2a3800080cb000c2a1800080c7147c004406185fe001202fc2f90009014e17b8004809b0b2c000404782960012022c1450009010e0a18004808302e4002403f816a001201ec0b3000900ee0578004807302b400240378156001201ac0a9000900ce0538004806301fc000402f80fa0002015c07b000100a60378004804f01a40024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x4be09681d3190904b608d812f18dd046e06c811b18b5036608880d9188d02fe43a85c9017e1bcc2f3818281a7034c09640ef81a62f5407781b717d50446069811102962f5a085c19702150be671f8e4e85ef390472642eb9c7e3932174ce251c690b8e7128e3285c337cc0a342dd9b9a379216ccdcf1bc50b566e68de285a7368c6dc42d19af63642167cd7d1b210b366be8d92859704fc6b240f799b603da164ccdd01ed0b1e65a8cc6858b32d466442c39916327a005c00b18f505060058c78825b2f5408840d3825a034c5d6412d97522f02066ce9d0199045e74e8ea281cb0394631410181ca3182005c0e500163192073c101189103961618117028204b407380e518250b0e0808c4c84d3040462540cd9d420332065ce930195042e740810a846f39f413441979cb2065a0a4ce550291051e7008146828b37fc0a241a59bfa069411b8e08834b069470a42539ada08f611a8d56827f349c09f41379a4a04da092cd23024908e668f811c846b001c11c823d1a3a08d4696423d847a34ea11cc2391a9103de67680f6822733ac089410599d204120a1cce50205001e11f8143000e338c1298cf2800f001c680423f999a08ae65d821b994a086664882079902074e635812f98ae046e06c8c4282232fa407740d9836e0364097811b18162f9c08840d981b230da0dbcbd302972ea45de40d79682035a075cb3f01ad03360a580eb019a3ab2075c0eb1d69052e0a581b7019a3aaa0dbc0eb1d65065e0db8e6f032e39920dbc1b71cf105260a48e6d032e398a0a4c1b71ced051e0a382371c19051e0d28e18828b051411b8e0a828b069470b413f827e051411a8d34828b08f46a1413f8472354209bc137027e08d4699413f847a350209bc2391a9d04960928137046a34c209bc23d1a7d049611c8d4c823b047409282351a5d049611e8d3c823b08e46a540f781ee04741298cfa823b001c68441138292044c1298cf88227001c6834105828e04141298cf6820b001c6824103828a040c1298cf48207001c6814101820204fc0738c0f0249040606c8c3a81df03bc09b811d02263032077c0d91871035e082822b01de040c06b8101047d02c60588a3b085a29044948a44823f03a40fb80b50b1e086a08cc0bf0146074a060c0c1087a047c08c4205817e0862091c22f0246081c10242c1817a086a15fc00105ba10ec16a4139818205ac09c811883bf28e430481de857b02fc0c142bb947218cc565815a857309b454882708177030c05d42b78766290a15ac0010f090ace3188a38855f18bc51c42ab8c6628e2154c0c30bfd0a8e45a8a44854322bc522429f916e291214ec89d14850a6e00082d4818f031c49c4299876a290a14bc3bb14850a4e1dc8a42810302fc040402d817a00b20d6c1ad14790a46002830a82ab03140aa40c9819214120d4c1a914790a3e0608686851b0d94520428b86da2902144c36314810a1e4598a44850b22b45224283938e291a06ec0dd147509ee05f85c084e7197c51d41158cba28ea083c65914750026004853a81cf04540838bed17de2f945f180cf04e6041c5f680cf17c62f945f7866917a22f545df8ba701cd09ce51c80f3179e2f545df8ba701cd041e083827304f6041c5d380e717822ea4082822b01de040c06b823f02022cfc5348b4084f7041c5dd8bbf174e039a139cbb9177e2e9c073426f9ba207346e941c18dba0572098ca3d026207040d4423f847e2d4a085c10b1d1509a60858e88820f041c5ed40ef81de2dfa115c22b1719099e0eb81a684c307fc542820284bf1e54451425d9afe0de46c041a7817e0e740d3425b996e1c8c65c42559ba2230c6e9425399e20aac677424f9986331465b8cb919562a7c651424d9afe21246c04249844e087c249803703e1016e02d8591147508960b18225017106be0d78a3c848b0fd455683ee809f29041878425009d090e173851308dd090645f88bb14a504363e985750ff903a635886b70169038e1e388c31485037e1b48a4081b71ae435d80b481a302f42b440799afe0e246c0400b81be090406880e301ca3054074800b174e01e45d7810d019e2f0a005c10d019e036c5e38bdd00162fda120c0d9187d037e6288c4f0482037c620424181ca30440968141022f036461e40e5822e09040838bdd01ca036c5e4424197e6041c5ec8bcf17a22fc45f28a7f17c5041e0728bc5174e039e0698baa81cb034c03c8bb081a7041c120824301ca039c11f80d2848703bc5c0424184562e3a11fc241047e28ec5a7859116a109065208a3d16a201745a7423f969e016c5a8400799fa001c67f423d9a6e001469c42399a8a08e46a283231a8d08e652087c91a8d08de11b8a3b1c0610a470242379c0602c470241979cba264c72f410b832e291a066cea7019a3aa2075ceaf00123ac206dc079176a03ac11580db172501e6085823701de01e211bc22b172103be5bd80ef1472025c5be4235948a08d469582f51a5108d65208d290f4634aa115cb89014a2e2a0d5cbe317ca19dc33a80b8834f02340404043947a069c02181aa844b1e3c4024223920223ec529421d933e26144bc421b8c0615c42b4421990d6172c2e042178c02180c05a42158f8a26244bc42139c861294722421180fe02e2042c0bf042202140404211806600dc0fe404f9482053405b804f02f9083e49e893f0169)) (q (ReplayFast.packedGroup 6 0xf2e28981fa8793319c36e8c6885eb12bc17a40799afe360403c835a853f0d3414f415182a2290a1e1c57101690bf600280b885eb12b417a415185fa0542174ca43117a0ba2022c0a1008908ce119822d14a10a2e520828b14da037a1e0c6f10de602d21decd7f03d236021ddca4109f60164144429b99c2083c66f40e581ca315462e40bb85de0a6a01fc6130c2e02d201dca4100b210941444037816e0784049803b007e00dc05d43ab884a0d140764277839e09da1d1c4391ca106d60da8a44865f21dc52242e98f2606ea149c06705250b1e1d1806a858b049c23642c19472174c33082088403080453b8202852703a4160414794860a4c53b829682730b1c1628cb7197232bc54f8ca28243048409c4125828e0ba2082c105024904060808c7481cb039463b42e987560ba209fc3ab1c6104de09b832f027e359a1d3c1371ac50a5609b8d60841f0a543ad8a3880d701ac10742df863a0e6c16f434993e614741d343358f9a0d2217dc87305f5084e7218e4504260cd21dcc1d901aa1ce41354141828231a20dbc143036d0ede4c880a8876b15e440141459bde05121d9c16f005b015c01643b1850209e45284307860e291a1d7c991075b15f43fe430790c22784374836a85c7291443089f3050d043e0878a4684d31e5418341ff84d20b8a084c109148a0954521405b80b628f201bc033006e07fa0d2cddb01c30eb46f581a4808328ec02c80e0807f00f402081fe807700ec01f81fe808b007c00b82a7008907066338c6906ae0702084cdd1079a374a07cc01f003a2f945f1810901f228e41c98a3a841f083c3c682b487232904126437f9afe2acc6c0416587520d8a0b0c16102ca02ca191c32314821f221b3c57d0eb61b12117c57d072103ce51c8bbb01e5078611781e086bb0b6c186835c866b12ac528431f875638ba17ec5d30171026e0528284812f025c04d42f586fe0b8600180b681f70ac407a403581f600d406e42cb94823624126420d8cc20832083ca3b020e2b3408a404783f6011c0ff405d8d26262c362405b80ba016c52041b58f460bd452040f3819e04440798bce835b28f409981b503590a7652189e106cd06ee52181bb053909a617e82e0834b0bf40d24143863e09a206bc32f0285001e18f832f01ae001c6ba4125865e049209bc32f026d0b0e19782ca82030c7c08040e7863e039a06cc0d7063e0362072c31f01c9040e18f832f01ae040a11ac0d7063e0cbc11a412f863e035c097411d81ae0c7c197811d1b35065e06b831f032d052e06b831f0296333a08dc31f01ae046a088c31f01ae0442067c31f01ae033a085c00b058503ae075810a829303ac0a442e9866a0ba2171c33505c5051617e8144828f0bf46fa8146875b0cd471043ab866a388a176c79705da290a1d4c16b02de02ca1d3c13d044d0e960128cc2874721a443580b487431b3456b86c6873314cc50b82b886330c5418c80b2872f178c0e243959486101c0ce439397ca19a45f143918ea61b12096c0d7063e3154096437386e60dd4528434d869a29121c7ca3d054a06be09e81ae871b09746b9838b9aa635720a0c6d918cd012e6c48d8b04ba354c115400b863e05041c58c53070e012c005438b8202002a1c3c35518810cd670d83011c390c7e603812b181103ae18f8a3c81af035c2c180ea865f0cbc19a8a4285fb37e46fb82fd0707243451c404b81ce0392011c04b004600b21bfc95b12b202e2079cbe501e62f8a1b6c0b501d21a2c03d436b948e27cc08743698cca199c529436794861e5c2eb81e283772b2c0dd40498046012401642bd8bca0af21b2c17106c70ab40d043618afa264407480ae85bf0b7c1ae40a98ffe02a43fe435f947a015c51e84fb027a05bc07a435d85e60a6a193c163064e02e21adc37f016d0ca6152832886b329144f985eb050903be0cc8e4881a7319c0e58c68819f034c06780ee86af319c36a8c6886ab319c0de8c6886a7031c52943518a3a043a1a7c68f0daa1b2a1a6c8c10bc20a1a1a5cc8f192d0c4e4238312851f03a41474349928a1e2415a434789fa28f21a2c321063a02ca0edc1db03ba02ca1a0c1d503ae02ca19fcda71b5d0cd668c82ed1a350cce16f80b285fb37dc17e8df8865f34643cb8d1a865b1e544a8428f8d120a3a087cafd050504265f28be30212043c05b41c9865a28ea064c1c9019108561078214865b0ab406e432b9b92377a194c17104d50c9e3c8880080f71b1403d86ca864b038c05b431f9cce13f4734431b87ea2abc1f843138af60c464c8830b8ffe2b8c400429f948a057405c879f053d0c262bd87ff00fe1b1a0d9ca4302a205742ea81b2860f15f44cd87fc860b179c13d42b39472240c2be8a390bae1d4c1594277854a09da068c57501a10c0e21e843b01650c064a48a468137026c51c42438252136c1738243157211b217fc2db05350bf620d890514850bee4a082538f420ad211fcdab1b8d08f66d58dc0847336146cd4235800e35ba115cd591add086e6ac8d748287050c11c4219997a333a103cc93194d074e6498cac825b04b464140d981b2317a0dbcc4518bd065e06c8c588307311462c411d8206094c6c34103800e08f46b840078306040c08e80071a41060e11a8d5a8207060c081823f19cd060e0a5822b19a1052e097821b197d04be0978219195104be09782071929) (q (ReplayFast.packedGroup 6 0xa1e289828682030f34552844481cf040463380e501ce310454a8c6880ff1b5c03f44219486240c210405580aa28ea147c069051d10ce0368432887f02c421f42db85b6374200dc01b002e034a225c021003a034a220c31d0642076c18e834502c2030213dc5c304f50ade15b8a42833f031413740db841e1d1c1384055884a0152068c9910afa067a01fc0db016a0f5401f80d0886703a44c88432864b1b7436341f9846207e216dcdd302120c9208aca3b041a02e42f08114856f0b6c15b42ab947202d41ea82170ae602a410682aa80bb1d4c02e44338d1608ba1bdca3b084a016401a428f8d2a0a3a143c09303f907e604981f8839711f423841b98372072a0f6ca8d0351056e15d815b0556025c1c182b6838b0a1c0f681c485af23244688a5281770b5c05d42b1856211020b6c37b046500b6059816d075200b21a5cc97074a32c41a54033806600e414c41c3838628f21f7c3230f9e03b202aca3b0166015401a4135816e078409a402f805e0fba0e4ca3b084a07220f4c90303d10ed642383b481af328c06b44159476028c20a41df9472240c0ef44299aa610a2208ca390ba60aba13dc5df04f50e0e208838281a7319c6348a3d01a610ca0e5c1cb0d8d11260ed83d0888f005c00c801b009d01ae1ea806b01690d6e1ad82f105190abe51c89030afa0aba222c127093a11c2221c57d0d8d0d6e1c4835a80bf062402f828888830d24522443f836a209414442278a32089a1b8c2f106e20dba1c0c1e1070208ca21ec357079202e20f6c1b503d906ce4f081b2826722fc0994269920609a21cbca390c0a1d1c0578396886f0bc405b439794721d1c1cb40cd815e03320cac9030afa065221ac1710a5e1312219c1c3016d04ce45d815d0af604ca0a6c0b7029a01441b743a1870e102a03ec577057601f41d0413383a21b1a030c1c3026606a2029c05300c2037a063c05300c20a3203fc6db03a201f403f8241018d0bd614a82f4886328e42bc8663055510be6c682d284b70f7c12d82c6885b0ab41dc442b8f2a201a214ca411ad2093411c41558f8a0552210c42102a1109e5208d6b04ba103213bc14f04ed10863c781ba8837090420bc28715ce071214bc2a5052d0fde1d38d7687e3105c1de41e98ba6230445240cd83d21fea065c0cb0199078e2e581e287d72b9c1854253927a094a1e7c0cf03050bd66bb82c99b1a0fb211ecdbb047909de20183f084370f7c10d422b9aa608aa111c7a104ed031e11180c68457086c20483f7049a35ac11542c7991e04bc01283de83ab390c17a8e44826f004c00683ce80cf019c03682c6824310f40ea812081ef03dc09b42c385920b0a08bc0f70585032e065811685a70fac16943f587d636d21f6c3eb1b65040608083f481cb03941fa43e398e60fb21e9c41b148d0cd61f18a3884a7217c12942938a660f4a032c065052501ae033806a82bf057c51c42df88760b7a13bc8690669069e0d383aa8233023408c414b82b209da06bc14b01ad069e05181a6883f36ec6e242a990062bac3fd429784fa0a5a112c5e10551079651d820d044a0792013c02703a5082e187820a88370f0414143f79b160fda07fcbe501fe2f8a20cca47142d105e06280788433086406b426d82c209b220ac2b101b9104e09f8e3a8433101410c440f8b1a041a1bfc2a5041e09d2165c3f706fe0b2a206cd730811044e66b8112881731c41f644099b120fda0aac90302a9088654b8220880f009c64c4405804e081a025c04b07ed100600281aa82ab058c0aa43fb84ba354a11cc22b0471028605080b687f30a9c13543e38aee198c15d40bd816a02f408f439f8afa2644057429f948a249c14f4397841a0aea185ca4511820e5a15ec41f07fe0fca14dc90d11de0fca129c78d04a5012e6b58a411abe35cc02542738b960af2127c2e902a1091e65b824719710896567827282ab0c2c2bc82248187030c05c4135826a055211ac235047108de6d88dc4834708dc0d1412d87c62e9c0964239849e08e2003c3e3174e0a6c00342d3849e0b4a0d8c24f036103665d380d8846b2e9c1f18234825f2e9c1f1812e832f2e9c0cb414b974e0f8c0a540cf974e033a013c3e3004d042e1f1810a80170f8c0058c8b1941032e1cf80ca83470e7c0d143f7849e367a1fac3e319110fb61f18c8687d7093c6d0411d884a0fba081c3e3049e2e9c081823907ca04721f4c12907950f966b4837f1ad50e7e746851d1d1d093e6ca824f1b2a29144328d96849f290c1cf8d96849732c4127415f82be2b140ad42478496091c05b43e398fa076463f43a5994632bc1d243e188ee2a14239426183c20982101c31f1c75048e091820287bf086406b420383c202dc0498202847714bc1944229996e08ec65c411b974e28ec5e78393023504460f0822881e72e9c08880f287b70a546bb43d58f9a1f4c05a41118222033c1c98bd0820b04146608cd2852f073c13a403d856e00f414b413b9486175c1ea40c182760302082c29b0209035e14d80d682270a6c08942c985360b2207bc29b01ed040e14d8102846b0a6c11a411d853604721ecc513025211b455c846e87ab290c4f081e287a723841f84369940e28441b443d1854a09aa13bc27d04ed0a0e52389e110c20a0a0e4ca3b00b207221e7c12904fa0d0404681fa879b049c24e84748697330c127825b0695) (ReplayFast.packedGroup 6 0xcb451c42438a26090a04fc0d307e2027a1c5c42f05a609741c5440582c610aa17bcde704ee080c6d282f6846f049411b819e87cb1d4412043cd82c60f3405c43c582ba1082143c19106d5032e7148a451b76095416a832b1b8a07fc0a281a5019508c61188286832b1e544cd8194877f26440ca41038726040a0cfc1a50826066407540ff81fe109c0cf40799ad2290403c41ab8356081a0afc66102bd071e521839d038d0ed609c8da7070e080c6d7832b0812101c0cf43a59bce080a1c3cdbb0272371416e820281cf039c1d2438394760ab41bd41a39c6e38a40cc81a28013108c2968008835b0fdc0d6427f883214cc152827e869f1d4c221409b948a27cc416882906b2026a142ca4513e60a1218fc413024a03aa015ca4114760eec01540d981b203ca189c40507060a5a17cc7c506250bde1e7832a835b10bc1264149877e0f14528413f89f606b2077c34f05ed03661c3844e819f033c1c380d881d70be40a440cb9c5604fc18f80ef01d6032a1d0c13d03510df66b48a4105a2093217bc32501710bae3d08358840707fc0a281a385d6080c0a4c0eb1c92032e0658149034504fe09f82f6863f0c7c71e42dd9b96378209ccdc905b9002e005813881d739ec07541a39cf6068a182c0cf06090dc61da8a3c81eb03d451e411986fa0462199c37114790bee18782fa84e7003c13942ff87360bfa096c1b702590c7620a83ce836f03cc0db4081948600f40408332862b10e4137c4f1044107466e88dd304de23440e840d981b2102a037c06f08110b3e13786d1059d065e6a981968063028c0188152850b17a414242fd863a0c8401542218996088217acd53148235a412682f4832f3574206416980b605a2043c14318ba0e840cb8315010d0b5e1ab83c905f90b3616683e505ad109e5f2867717c50f3e6b48a4107ee0f3a024c345009100466af8d73002108d66d282c880f3093411a40718042007c03c406f80de01c41de407780ea01dc1de4407802e006403c43cf859209321d0c3a101e50bf617e80d2813b31041ab83ce8087010c04e43f591ea0b6a18ac1b7070e101a043ccab07e900ae04380b2802b28ec212802b0689004e00a8013063209da06ec8ff10861ffa015c02b01b90a8e04482a28367290c43081b285ff0c5417f42cf859e09ba20ac3f706b910061ab81aa87db35741c64305880e0c140db42cf8da60b3a07ac13d09f603d21c6c29507d904463e081108433328c012821886bb0b241c6835c87eb009408243ad991e009a1cac011045506ce0d98a42870703e406941ed83da10020cec19d072a0e0c1d68a3887232914493835886e313ec02142fb89f60164212837082231e2c17d40a18142044203cc07907210b4e21783e505a50f3e1e7840487db0b241ae83e587ca35ca146c0df155e0a320f1ca4310d6078a04fc09f04710f8e4cd82248777290400a8013068a0eea079c0f307c631540c1426b855a09aa07ac0f514790c962bd8324874f0d7c0594027804e00940824043947a016415680428703060c620827d02f60cb651d8bcf0726065a14bc405070e081a0f0c159052d05b64cd832c823304641c281e0823305b41c0410b83a60e92067c0cf07c631541e740fd8216046207bc00b03a604e41d280f681b303f406c435d9b1e0fb216bcd8f07e90b4e6c782d2859b36341fa42cb874e0b3214ac3a71af10a3e14a82cc81cf039c64e40e581ca326a0e9c0e51939002e072800a825b04b40e94207825a081a0dbc12d193103ce07981b6828703cc0a140cf819e06da060c161018109ce00a835c838b0c5c0e2407d80fa28e212dc01d05ad01b6036828e83bb21ac139412f80d210ca08cc139023103de08980f68233114407b40658fbe019207ec0cf028501962c78064813f04bc04f40d7873a0462043ca3b084a021a04ec09d016d027e12d80d6810f28ec02c84148103021c04f839d03ba0202004c51b0011004621382cb08110036008800d029e03f207dca3d00b213ec07d409b81360722139c6fb04e5116e51e82ad0341071e521808d038d11660e68a448183076c06080b288af262c07841ed92060eda07ac1ed01e90fee6b58a41059a0b441fd829486fb0df40b6445582b20d8a0bdc15902f5114e29783648777290421283ba88a30d2c08941bf93121e2c0df426d84fa09b2226c3a907a10b6e1c1831a85af005c00f8036833f067c16d42cf85ae3742166c2cd059e0f946bb418381e6060a1dac13d089903ee51e813d01f502b61da88470af202b2227cc5d081509fe0e7827f04e10ede2be83b688872644221440d948235a4126840c81870f2406143bb94820bcc1dd444d947a13ec07a433f84aa0cfa1aec14f06b90f0e1e180ae8423174c10842d785ae374a0c6c57d03190f2e09583ca888b27ac0874177920605da117c99b0d2608ba200c30901710c1607c83570802034a124c875060908962be86c4842319844608224813304f41244095812a026438940ad95ca1ffa053c0a70ff602b4108443594720acc3a985d715a60aba061c3570186034a20bc6b501aa0f4451e41f783ee25e218bc417148908f6137800305b50276043809d0101088618b8434843f088410f40e181c208f46ee43eb948a178c46089f310c20fac17142538fb2094a215c9030afa266c21543cd8f1e201a0d7ca3d09e206ba024c0490165)))) (q (q (ReplayFast.packedGroup 6 0xa5c00683df1b4a012c12380ca80830b7c00680b2807f28ec00a82551482001412e8d6b1772050c64780e5188203cc50b8ccb01fa0b441a5811314720e4c5e7818d07ee10bc6dd82d5025a06647148247065638dc01040399482001412e8d6b1772050c64780e5188203cc50b8ccb01fa0b441a58113147228f400a8255006a28ec1c98bcf031a0fdc217812d142a14cc18781991c5200e421c8e5101da36ec6d282d5048e0cac71b8020807329040028a150a660c3c01c8a3d148213ec00282211ca204842998a15048a09746b58bb90286323c0728c4101e6285c66580fd05a20d2c0898a39002a095401a8a3b07262f3c0c683f7085e04b40cc8e2900ae053c6dd8da505aa091c1958e37004100e60be83f3066d00d65208a150a660c3c02c8425041605f419b402b84f20b22002ca47000a2912014c57d0621001651e8029000a056401c81e0800b28f452080291472001402884fb005605cc0b88a911ca200fc4c8857d0e8e06e41d0402b947a29040028051054a0dc2014c005147a28ec0908a4100a21094020802905fa05f2002ca47148a28f401a8159132228e42be8173002a240c015804302f609641328397012e00141304043947a00ac01a815902e239445488173007f35ac6a98bb90286323c0728c4101e60d2c665811307b6030416183fb148228e450a8de7002a095464b857d120638a42998a11140e36ec01f8ca3004a073c655810501b635741c5839f015635cc16a85d303fe0ef420482cd065605140d1403f947a290451c801509f600fc0e780da807f17ac4f98a3903ba21842be8991006e240c1b0801f015604cc19187d30ba607141438891019900ae51e803502de04840154035806a285a01cca390c0a09f4094801510c2240c51e8a4109f615f44c887470d6a05ec01b81df08620e3c04b81cf054a03d40de83e903f6016c3678517007e1a241e24035947a14cc15281a08047125c26980c8802b28f452084fb002a014401183770066290c1738403038e0ea4090804880672904179830d01bd008e5238023147a005451c8a4314820b7c27d8121006605841328259075205e404683ca806715f43a389910d6a06e402885130092075c09b808d02f204ac0fd825102cd008e51e8a41132228e42be8a43002a008c50a812105be0144001851309f614cc019817302c205bc54883a9029e0d0406d808d04ce0fd418d83990156089405781b9014a0ff4095808b03fa00d41f780b1084606040da828d07120e1415483b100c60a6201ac9910afa290402884fb075e1ffc1768389051a06a424281ca806714cc51e82a50341008e00a8a3d0242290402884fb14761094020802905fa062200aca47142e290c00a82e71482144c51e84fb02420c3c16f8403038e00b41d480b300ae00cc01e8023067900ce51e8a4314820b7c090801505ce100c0e380b300ae00b4187851309f607c45208343067a11b406f8127086d008e0c483dd054a0682010c533142a0e9200ac0331486144c51c8015004204a413e81f88043264435a8042802b290c5208033147a005427d8021054a052c0048527004500860f881211472181428980d102f215f44c887470d6a04ac36382a5004202dc00282e5041a056c1af814e804300840e181348067291c51e81e1147a290451c8a43006a048416f8533006605bc15281a08067264452180930a26053c059834104ce02141cc8033007204ac176819d12de0d9a021c1cf003900d651e8a43006a290416f81210a2604dc05983450766015c0b084fb031e0f64029813f016d00d65228a3d0a66369c00a8035147228546f380431ca236ec6b58d5317720e4c5e78ccb031a35746b98143191e0394067834b02260c74060811707f606c41ed81991c5238dc0374043947a14bc0b882a5034100d65238a3d1482290c0908a150a66035c1d54015948600541738a3d148228ec02c851302420ab417d83bb061e100c212817d038e01540168339009d005600a8a47142d005651e8a4114760164521851309f628e41568201077610941bd8035002a095c13183a9011a011c05b82e500be0f5c0e34015947228f45218201006a28ec0908a41055a0dec212805909f601841eb83e7068a00540e380c700850186520842500b213ec02f8333016d00d60908a3b14821094156805909f60dcc1d5826d06c60fbc00a839d02e60b6c4c8857d01b61ffc3638061006908065238a14806b290401a835b016d030e061821883db39441d184f5044106366478c41025a0094082417b831a28e2037c35d00de0ed204fcd531ad629046e88dd302120f1c469809e82ef10241ca807100ee030c16340378f9a05da00fca39120615f405585cb0ba603a40a4401d803e007400b8513046200dc0958366829326441cf81ec824709f40bd4055948601541cd803c823314cc1b1404f888e07c4162804e81830394005402384fa04a40e7851305be058409b825b04021104060822d0232008c09181f105e20b94236829109aa05220b0c51305be04dc0b040ff81fe0caa1f8c403038d0a661768097112a0a621b9c42501d90d76166833f8272080c1c3833f06550c8620e83f285930a041b9424785920d740388407048e0412136c51301da04dc16f8321068209b2081cbb9147228ec5e78102808b0a9c0e7801d003e011454580a0819736bc065432d9772) (ReplayFast.packedGroup 6 0x51402d831e80ff14cc51e8a3900fe0f42045c3bd047a10246d7832b010b37140a28125033d020e3e2898906ae0f241934033806628ea03fc17302b208ba03bc0771471017e4c88a390ea60c2402f40778ba2057a02fca390afa1d4c1db805e80e310a402d406f9486240c0d94063825e02f2030c6050651017e05c85d10155016e11f80e080af107c16e40559b7604e2029ca3d0752116a028c3651479013e02d81e48093019452289271276266c2be81bf01521ffc05681911036203c08a839100da062a020ca4304d21e5448189dd03c60f5201fc003148d00f65dc8bcf065a0a5a01ac0251946323c5dc8a39179e046c103821b0041009e44580aa8043323c204839500e201dc061401f804e28ea009ca430a66046450a816f02d6004c00280b280370b7c1d34015948a249c43982ea800b290c17383f0800728f40018a1703c1000e002801f002a28f40018a45142e26445038a11147201943e283010afa14cc49384390876006c48188610446008410e803d054a073c06d8361015605d422185d30106058c1e6880700fe2244222401b942e14cc52182e70806071c1d482a50341000e5228a3d0a66001451c801f002a264457e8a07142201943e28a170afa249c137801b12062184111802112f208741a38035027a0a940e7803d016a00fc569827101b60d9c1b08443082202441e6800300fe274c1a8403f947a14cc0028a39003e005400d822300ca15f44818a1715fa1f141378021043a00f405a8a11140e00d40e782a5027a26444bc834710c2249c160803f1472240c5038a110afa274c1b482bb04121d44443818706a500fe00183510122036c0ba40038446240c4c887c50afa087c04c848b014a000c0da83cd03020f941b0403d90c2281c5088a390c02172c2f38205015626ec3a8841a806b088c430899100ca27cc2f581dd03220c5c05a824100da1d44099402194721ac406a80e9042e172c2f38205015607641bf401b98822ee40028a3d002a28e400f8a170a6628541378c550306394409081991bce050c64780e501e60d2c665811301fa0e4c7148a431b4e144c17384030202071c18c801b179e36ec0c682cb036238dc0108ca3004a0a9414b83df1abe0a541ae840d04e60e9a010ca43080601942998021036a0bfc1d482a5034100862f589f3124e2bf41c882a1065e26fc0c58147007a01b407182e10399007e50b8a3d03c228f46658bd1000a00545dc8143191e039462080f3069603f4089801f18aa060c00e82cb004100be6478ca3004a00d2010ca3b08a61f1471b802b068e29146dd82550042035c6d281b105aa28ec2298533142a04640b78dbb1c6e39440cc8e29005e0c3c1e7832b007d00862998453142a048408c816f1b7639440cc8e29063202cc00d8da503620b54010402f947604846dd81991c520bdc013c1c9084a00ba010c2f700b2109410582f3066e0dba00fca3b147a00540908a4305ce100c0e38319003500765dc8026803714cc50a811902de09da00aca47142e006c00a80050a6628f400f81cf0571006e5228a3d03c2007462a8e51147a005400d8da71772050c64780c11aa6332c08b80e514720e4c5e780cf0696044c14781b1031a0fb450a8de7140e28446ae8c410a6606647148e37070e36bc11582c718d20f2416782d9004236ec195401d947a14cc0b882a50341006e6d38a430a662ee40a18c8f0182354c6658117147a04840028a3901ca114c22a8363188205bc3e28a150afa2644079814f0056315464b834b0072060c08982f5051e06c42998363148605bc00d80d70605006e229853308aa26441b180d51c6e1f142be8121148605bc0a78a15005600e41a38de71ca2369c66581991c520e1c6d78197075a319c00d844b0326035c0e7801d016607c405b82ef092100565238015142d009e0c680f9191e2ee462080f3192e009c020807505ad011e11982270761005652380151489010e6208bb9147202740d5403f9ca238dc0104015947a078451d803f000a005451e82ad0a66264451c87c500520be42be88611206068406a819b039e203440880db029202bc04782a3082101066478bb9188203cc64b8a39031a1004013403f947a114c51d403586260f7a00aca470a66291401a8a3d147611544c880050f8a0d8c06a819b148604840b7814f1ca238dc6d38ccb1b7628545dc8143191e03046a9811701ca3104079834b02260a3c0d88a390afa06640028e291bce00e417a801480730b6c40c87fe806b28f42298a3a803f1f1451c820f04fa007c3c483be8067198c207402b932204640b9819a802b04e45e88a3b177228e419f8197040603fc0c64005948e28f4002827d02b2073c1528a1704e90016522801504aa00145208a3d061e2ee40a18c8f01ca3104079834b04ba06646b58e29147214cc50a8a171bce332c07e811305a200d451d8bcf072606341fb842f1b760b54015843b0872394471b8203039e1134195800d046900ae5208005147a00e421180b104ba35ac5dc8143191e039462080f3142e332c07e82d10696044c51c8015006a28ec1c98bcf031a0fdc217812d023628546f3853310c20c3c27d8199044239440158a3d148213ec00282211ca2048401a8a150a660c3c02b803f00823692015c03314820cec19883e1093200ac0e78398806700cc14681b506b2328c01281cf089a)) (q (ReplayFast.packedGroup 6 0xeb418e82d903da36ec1958145024a067c6e28daf00960f54215806b058e0de40da828b179d007e51d801f023a10942298059085a05940268289013607da010ca45148e014443089dd13e6043c37d86f907aa28e45228051148e27744f98861021e1be437d853300c2009c029802d131628f427d81d900160c3c0108425055a10b4091803b0536036c0da833500ce0f0c1274021948a014412a80271b4a0c1c6478bb9028603946658a3d18aa036407e834b022628e452389dd13e6218408786f90df614cc0308053005a0fec0d8800b061e13ec6dd82d503da35ac1c982e9192e379c71b8bcf065a013c010843d063a0cac0a28125033e37146d7804b007a0b1a034cc8f147a2ee40a18c5501b2325c5e7832d0041014e51e84fb03b2002c1878a391476007c08e8425055a0bec216812300a60a6c1c1804d01b6053403e80c5049d00b612980bc804f28f4523805113ba29144f98861021e07640058061061e14cc1b98a3b0bd614cc005830f06e628ec16f812107320034076820f005a02c42c182e31102009a027ca3b00e601d41858211069a10fc38a804e80c3291c50a40518036002a023c0691479006e51e8a43000a048451e82a5003501060678a3c807b07846204039948235a40d6400b839e002a01bc19900bd00d654d835f03b500ae5dc8a3914762f3c1c982068053315451e8a3914760e4c01e4021875a0d540c6400b948e002c50b401d8502011a005c00b148e2852005c00b0a5e0ca451e400b8a662914005801d004a332c6478bb900c231040798c97194632ac082814301ca0d2c0898d531aba0a540608117051e0b4c51c803f004206545218da707da01545238a3d054a15f44cd87c501ba31547288de71c6e36ec01480390056105c06d81971342281c221839f1b5e074402b8084805300946478bb901e6325c6518cab020a050c072834b0226357414a80c1022e0a3c16983ed00aa00fc51c8a3b072600d46d780571b8a0514092819f1ba2374c08480e311a6034c0ea8103005100862998a3d1472291c005803f00c2291401b8a41004200e61fc816b034d0086005801d004a332c6478bb900c231040798c97194632ac082814301ca0d2c0898d531aba0a540608117051e0b4c51c8a47007e291401b8d6b1ae6046c01082cd00aa28ec1c98bcf040e290427d82a5001238dc6dd8e511bce266c2be83d1082e0ae406d816f02d60e7c13c828106ce053c346831b07ea0ff40df82ab0156084c2e585c31b4e022a014c05b005100de49d899b0afa290c020890310c227743ca81e90d1a1ac40b680a701e1007601b801d0a5e014200ec533006e291c005806100de28f471b803f0f8a00ac4d08bb9147231541c082ad0afa266c06e8e511996354c0a18c8f0182045c0728c4101e60d2c089828f032a369c0d88a43148a04446f38c9704d6036c0b7816b01aa0f8c0a7839f140e110c346803903a20bd402a8dbb06560514092819f1b8a36bc0cb801d075a2f44041811f042e21d437d827a80df28f401b83bb001628e401f8a4500de290406b8069875203ea024ca4313ba097a01bc0370a5e0ca451e4037801601846658a3918822ee408d8bcf003a050c64780e501e60d2c0898d531aba0a540608117051e0b4c51d8a45007e394401b8da707da01a40058a39007e291452380770a660122034c1971b5e31542998e37147200fc02b80551bce051409280371b4e0e4c5dc8dbb1b8a067c6e88dd30212038c46980d303aa0b1c0388028809328ec03281110322249c3e28049147a28ec03280690d6201fc10a832f0135012610b80b50316012412482850c4a20ac083407f947601943e2899b0afa01a43588039042901de6dd800b00c2332c51c8c411772046c5e7801d147629146f38c551c6e354c6ae8d6b1ae62ee40a18c8f01ca03cc1a58113052a030408b828f05a628e401f806f006e369c1f680551ca20e4c0bb8daf00ae37140a28125033200a403b81a4806f266c2be8a47120621844ee8795006e04341434077813e016a037ca471486010443089dd0df20daa030c1e11479017e0a281250053104c07585328017002c5238a148017002c5238afc801714cc5228ccb1aa62ee40a18a3d18aa03640e9800b022e01fc7148de7148e28e4503805f148235a412687c505a201bc62087530afa26440c180dd005231545dc806f132228e43a9812f1996354c0a18a3d01b2074c005811700be29041268d6905a21f141528a4500fe38a46f38a47017e249c032843500c6062c6d3808d00021e8415a81b101ce1e1c08982f500aa07fc0308ca3086a290c51c8393147a2ee462a8ccb010e2f3c06b816480c3065c6d78057028a068c7288171035e01840b4807702fe259c077402994762f441fc823b060a05cc728824b073e0d3c4bc8a110226074471b83db033210bc0148da705ea01541018dbb065500a64c88a390ea61f1452385d705f20abc014815502ba0224408880d030101be0f08a3c80bf28e40478a45148e017c51e84fb027a26443a982a5147607241fc8059014605cc0b581a9073e0c941d5806e80bf28e40978a3d148e02fc21a83d514860b7c02f8a3d054a0d7c224405f886a290c51c875302e60e7c02f408f83c228f2046ca39148e02fc00a806280bf28e40b9816f02d6017c0a783f481170ef40458409045236bc1ef80570472) (q (ReplayFast.packedGroup 5 0x1652389dd0ea61a4c2eb803c800328f4005800d147229145238007148200145218a3b0486000c05f81cf0a6611340008062801b28f46d38ccb1772050c5e78a3914760e4c020800d01ee001c085811306fa06c46518a43001629145238a41080628546f38065004a073c4938d690a6638dc15281e11882046c0db8cab020a0f3c02a81990242001428982e7062a113418c8e510002003c1cd82bf08760adc05d8081028e06d40698015012e262c05f87530d26277c1e0836d03d603a422b8153012a029422c8180802b323c01780111b5e015c02f805b18aa01e2006ca43001628e45228a47000e29042018a3b00ca2bf40e789270a6617ac51e8121000a0b9c2268319002a0e6c15f82930322051c0da8033072206040c5806d08b100265228a39000e290451d8a4713ba21840328253050d001e0058a47000e28541878003003e14cc5228a39039e00344308019054e082c08e837300122434138829d03de079c0f98031084a0c3c51e804709f60bec179801703e9006651d800d148e001c0018434802f00640a6400d8036002a004c0170089001e5238533142a002c003800d003e0022006c30f07fe0c82003ca45148e008c43082551996007c5dc8143179e28e451d83930082042c08980f7003a180c50a8de71946002c12e85331c6e28f462a800d1b4a008462083151ca236ec0138c8f00d2009401582cb07be06c46af82d5071a0cac01b81a51b8a36bc2048006804f262c43089dd05d2175c3a98693039e105c02e86cb00f6188409d81510f1a0f0404a402183c228f2006c30f08060034149839b0041008e00e800b148e285418785331486100c00682930736008651e8035089900760058a47142a0c3c00f853300420af4004c2a7001628f427d82fb00b204f400481cf04e200741ba813100460282010ca45148e008443082551996007c5dc8143179e28e451d83930082042c08980f7142a379c651800b04ba14cc71b8a3d18aa00b462080271b4a0c546dd8e510566323c0c6802500520b2c1ef81b11abe0b541c6832b028a04940cf8dc51b5e1024003c00712060704024403d87a60f040ab8348804f28f40058a47142a0c3c299800d004d00ee3e28404805b078451e402785be073c22640218036002a00fca45148e014400f83070005007e51e84fb148e01444ee8a4513e6218408786fb0df22bf40058061061e14cc4c5801f00a229141838a4713ba27cc430810f03b228f40308a3900420e6413e8c41177231541c080271b4a332c0a18c8f01ca03641a5811301fa325c27d86fb0df2002c1878de704aa14cc71b8393005a180c10b8d6b07f61e340d881bb0382) (ReplayFast.packedGroup 4 0x827f147900065238a17148a38dc523800b1772050c6658533000e29046b480010006323c01f8a3d01ca00147288a07142a04646f3845502d605bc6dd8c4101e603f41a58c9702260df40048255001a00040038003147a0ab45238533147229145208455007e00244ee8861039e036c129898b023205cc1f582870ae202bc01d400d99460094655810500720b540068da5079e0cac0a28125033e37146d7801118aa00941ef8a3910c227741748ca318822ee40c1804304322f446338c6902820f241ab86df049e0a7c47e8184801b09dc06b8318801328f452380010026002a002c4531479000e0008533147a0ab400283b9000628e43a9870702e900165238533147a2bf40008a45001200141414009948e002c51e80130001001615681cf04e2079c1584003947a056408c8001947600045238005000610d2002ca3d148e28546f38007148200045228253147628e40328afd19962ee40a18bcf0726010400480f70216044c1be8ca304aa00940e78d690a6638dc00582a5062a07847288c41023606dc655810500720fdc0028c8f052e0f7c6af8011059a36ec1958145001e328c4ee886118aa0032007c2d9046d003651c8a3b07262f3c5208bb900f20d5c3ca81e90075)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000840000020000000600000000000000400a00840000008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000840000020000000600000000000000400a00840000008a0000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000840000020000000600000000000000400a00840000008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 86, 91, 101, 103, 114, 173, 174, 205, 230, 235, 251] 0x8000840000020000000600000000000000400a00840000008a0000004000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

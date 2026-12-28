import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a23346584d)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcd593242)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ba354668c5)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe7dc838e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xda1ac32863)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdbdb035e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11d80a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf75e725a)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3746d85b)) (.fork (leaf 0x18624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb5563234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12b826)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1942a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be35c4f897)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12781e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4780f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11f88e)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda19431845) (leaf 0x12f8ae)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd159b244)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f87d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12a824)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235462855)) (.fork (leaf 0xf21d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2b44e88d)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdedb624c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11e88c)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x6604c)) (.fork (leaf 0x14e29451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef25c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437851) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd85a9248)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x11e23445883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb956b236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12c8a8)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1de39c578a7)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744d895) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x128820)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x120890)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15222414809)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1005f93f0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcf597242)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1b235c6a8d3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe9dcc252)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c440871)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdcdb2362)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc05792f0)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf95eb25a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f63746d85b)) (.fork (leaf 0x19224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11b806)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf15db256)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17e2ec4f89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf24e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc758730c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x107169) (leaf 0xff5f725e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235464859)) (.fork (leaf 0x20220438861) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb355f2bc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17e2844f897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeddd4254)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc32835) (leaf 0x13583a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17a2d44e895)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15e2444788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc3d802fe)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2102202402803004)) (.fork (leaf 0x16629c51883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfc5f13e0)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xee1d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b45588d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12581a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f636c6985b)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0xde14427847) (leaf 0xbc5712e0)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844f89d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf55e3258)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5388)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x12e25449883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcb58f240)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd260)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3446688d)) (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a62cc49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xce595242)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f42e83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10113f) (leaf 0xde1ac33863)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdc5b1360)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbf57723a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf85e925a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x13224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb6565234)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d9256)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc39837) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14227c4e89b)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe24e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc6d8623e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfedf625e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x620bc1682b)) (.fork (leaf 0x1622a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd1d9c336)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043f861) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xecdd2254)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d439835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3345688d)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdfdb824c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc357f23c)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf025c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c436851) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd95ab248)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x15623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba56d236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf45e1258)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622bc568ab)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe5dc4250)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x116a2b)) (.fork (leaf 0x1a22c448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0xca58d240)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1161a5) (leaf 0x151872))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1308b0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0d416825)) (.fork (leaf 0x15229c52889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x122894)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x138840))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c728e3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeadce252)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f44087d)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdd5b3364)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12e8ac)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469853)) (.fork (leaf 0x108a0f) (leaf 0x133836))) (.fork (.fork (leaf 0x10813d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb8569236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf25dd256)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1da394568a5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc8589310)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xffdf825e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 18 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x123896)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a859)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb4561234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1be2844f88f) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee5d53a8)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3545a895)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe0dba24c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc4d82302)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2402803004003004)) (.fork (leaf 0x1c62ac51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfcdf23e2)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc31833) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdb5af24a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f636c6589b)) (.fork (leaf 0x1962ac45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023f460881)) (.fork (leaf 0x1822844f899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12d82a)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe75c738c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x121812)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3346588d)) (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da394718c5)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcdd94242)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x102a03) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da394668c5)) (leaf 0x1de2fc578ab))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x129822)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xea1cc32863)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdc5b124a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d88a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf7de825a)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x18628c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb5d64234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b8a6)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe25bd24e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12223c46889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc658523e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfe5f525e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1da1b42682d) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd1d9c244)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043f879) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12a8a4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba3344e88d)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdf5b736c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc2d7e23c)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x6704e)) (.fork (leaf 0x15629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfb5ef3dc)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437831) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd8daa248)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f636c698cb)) (.fork (leaf 0x13623445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf3de0258)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744d895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x19222424809)) (.fork (leaf 0x1131a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x130830)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x122814)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xea5cd252)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e440879)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b324a)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5702e)) (.fork (leaf 0x1822844e891) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12e82c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10213d) (leaf 0x1722d41c835)) (.fork (leaf 0x1762b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1be36c6985b)) (.fork (leaf 0x15226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x10615d) (leaf 0xf1ddc256)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c63857)) (.fork (leaf 0xee1cc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc7d8830e)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xff5f73ec)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3582f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722c454889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x123816)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xee5d5254)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba3544e895)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4581300)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfcdf225c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1151d3)) (.fork (leaf 0xea1cc31833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b45582d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x12589a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbcd722e2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023f470881)) (.fork (leaf 0x14227c4e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf5de4258)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43b859) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1722dc5a8b3)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744a81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16625449883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcbd9031e)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd3f8)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 40 1 4 (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xced96242)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c6b8c7)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe95cb252)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10613f) (leaf 0xee1cc33863)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdcdb224a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb6d66234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf0dda256)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17a2ec4e89b)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x114a27)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc758723e)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xfedf63ea)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x10616d) (leaf 0x107607262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722a452889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd259d338)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f841) (leaf 0x11f637270))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4b88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xed5d3254)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1cc32855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2bc4f88f)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdfdb836e)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc357f2fc)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfbdf03de)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b4558a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd9dac248)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f636c6989b)) (.fork (leaf 0x19623445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbbd702de)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf4de2258)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae34c63897)) (.fork (leaf 0x106a0b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2ec568ab)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744a88d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe65c5250)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xcad8e240)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1171a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x101dfc260)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xda19416825)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd0d9a244)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeb5cf252)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc4087f)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12681c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x5d03a)) (.fork (leaf 0x14227448821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfadee25c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10b13d) (leaf 0x20230440841)) (.fork (leaf 0x1762b45582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd7da8248)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1922a444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8d6a236)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12c828)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3646b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x120810)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b452825) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xffdf83ee)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb4d62234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1141fb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d42a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2dc4f897)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1181ed)) (.fork (leaf 0x17627c4d893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe0dba372)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e23c4580f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11f80e)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62cc51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12f82e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe618c29833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x20238440861)) (.fork (leaf 0x15a2ac5288d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f636c6585b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844f899) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12d8aa)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x14685c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce39471863)) (.fork (leaf 0x16625c49883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x102dfe3fa)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28ac37f44818fae24f448842ff905220ac18742f586020bfc186428193aa216c140885e85e70bd4179830c88ff0b34169831688fb38bc71f43cd879a329a23dc3cd194911e61e68ca288ef0f34650446d879a327a1b8c3711775115e1b88bb8889b0dc45db444b86e22ed2224c37117650e161c28bac888b0e145d54443870a2ea2220c385174d10de1c28ba487530ea45c7443587522e32219c3a9171510c61d48b88885f0ea45c3442d80162dfa215c3d1166910861e88b32883b0f44598441787a22cba20ac3c116250f1e1e38b02881f0f1c58043cb87962bd21eac3cb15e50eae57283d507562b5a201c3d515a50ff64e185f087f70e441bf43f985f60c321fbc9cb08520fce2fe869a87e3274c20f828505810fb62e085c313c50fa63ea893d12250f9e028804f0b4a1e944e543e58faa24f43fd43df8652144c418850687b332e465d8287850e274a1e6cc9b000232721e2c13513950f0e0378066877f2c2c586807d8a3a01f44ea40858a6602144e643a997060cc45c2438597422e8c067c6091396033c30589cc86eb2e445088b9286e32ebc19f8bb082a32dcc5b88a0b169d002e0058b6116dd002e1ec815107a22cdc1e78b29079a2c641e38b09070a0dd41d483bf07860dc40058e3d1c762a62005c00b154d0dc61b88ab487870f0c55f43bf877e2b321d4c3a915b90dd61ba8aec870b0f1457d415187a20f3c1e083c707962d2c5a68b3b166a2c945938b1d162a2c0c57a83df07560e1456a8ad715a22b140a88ac287bf2b942cf8ae087b30f441e783c116ba2d7c5a783d7168e2cd45938b131616280458643d7969e2ce45048b3a87ab0f54560832115850f561c28ac487a32cac19c8b2c879f0f041e68b1687830f3c1e883c107560e145738ae915c22b5456b8ad1158a053c56143d187962bda1e7c3c716090f361e683cb078a2be21e6c3c7160d0f2e577800315e10f1e57e832915fd0f161ba83c115d50dd61d4837515b50ea61df83a915950efe1e183bf15790f0e1e183c51c7638e454b43c580162a921e1c37115650f061ba83ab15b10dd61d4837515910ea61df83a915750efe1df83c11c7238dc54a43c180162a8a1dfc37115610eae1ba8385158d0dd61d4837515710ea61d483ab1c6e38d454943ab80162a821d4c371155d0e161ba8ab7070a0ea47198e31151d0ea60058a9c870b0dc4555437586ea0e1471a8e3315210e160058a9e86eb2ab41b8c9c51551002e4e08a9a80130024527800a86df0024526800a86930024525800a868b0024524800a8683002451f800a800f0024517800a800b00144f98006867f00144f88006867300144f78006800700144f68006800300044f58002866300044f48002865300044f38002864300044f28002863f271c4e189de862f27144e089dc861f270c4e389da861b27044e289d88607002c4df800885e3002c4de800885db002c4dd800885cf002c4dc80088597002c4db8008855b26c400542ab935a002a154c9a900150a964d3800a8543268c005429f9342002a14ec99100150a664b7800a852b25b4005429392d2002a148c8f900150a3e47b800a851b1fe4003428b8fee001a144c7f5000d0a0e3f9800685031fc4003427f8fde001a13ec7ed000d09e63f5800684ef1fa400342758fce001a139c7c3000509c63e0800284df1ef4001426d8f76000a132c7b70005098e3d9800a84bf1ec4005425d8f5e002a12dc61f000d096630e800684af186c00342558c32001a129c617000d094630a8006849f184c003424d8c22001a125c60f000d09263068006848f177c00142458bba000a121c5d5000509062e98002845f151c003422d8a8a001a115c543000d08a62a08006842b14fc00341fd8a7a001a0fdc53b000d07e629c800683e714dc00341e18a6a001a0efc50500050776281800283b7140400141d989fe000a0e1c4fd000506f627d8002837313e400141b789ea001a0d3c4f3000d067e2788006833313bc003419789da001a0c2c4eb000d05fe274800682eb139c003416d89ca001a0acc4e3000d055e25d800282ab12e40014153896a000a0a8c4b30005053e2588002829b001c25780048297001c25680048267001c2558004825f001c2548004825b001c25380048257001c25280048247000c2518000822b000c25080008227000c24f8000821f000c24e80008217000c24d8000820b123400440ed89160022072c47f0011038e23e800881c311ec00440df8866002206ec4310011036e1e1800881b30f0400440d7877e002206ac2930009034e148800481a30a3c00240c9851a0012063c28b000902f614480048177096400040b984aa0002058c253001102ae1288008814b093c0044093849a0022048c24b0011023e06f8004811b0374002408b81b60012044c0d90009021e06b800480e70354002406581260012031c09100090186047800480bf0234002405d8116001202dc08900090166043800480af0194000405580c60002022c061000100d602f800480670174002402f80b60012015c059000900a602b8004804f0154002402580560002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ae643089d48d4f21744ea46a190be275234cc81313a11a5640889d0864b0c944ea4327864e2752195c32b13a9188619f86208d270ca403342af855e2742016c321005904ee09d89ca852f001414b4137826e272a2f0c3310bc1071e0e389cc839307244e641cb8396273215bc2b713a10ad615a89d085630ac44e8469190122742344c80b13a11a161b789aa8d07203c4e842c98592274a33fc2c113a5002600489b48cf71dbc4e74679840a273a103c207139d19de19485068ceb1dc44e7466d8ed6273a334c767139d123e004848e8867255c22e890e879710cc1e58b7b16e216ec5b943cb96c20f2a2a1cd5d0a86357a333c9cf0ed229e43b646658efa146c2c640cd939603fc06683c48cc72fcc3538bf48cc3002424743f393961a7c1f9424b9396121412586a3063d18a63148ae287970f2c5b446198c32381a32fc6191c090efe1df8b0e8b9f173c58f465b93aa1f64470885a8caf1a544e54655901a27421cfc9d507320e7c4e887d910c5194668582d51a19193e621872f188919366ae888f1abd192e62187351889192626988108c8b1ad40b3831f000a0c5a321cc81047631fa320cc5118a6310c6228c37145a30ba31cc89513c518de38c89cc8c5f0df4503838685670acc4e845958f3a1d9a2b8c5670ecd10a621489d2897f274415b89f7056504f609e89ca886b222c44389e2885b0e2c1d783868843131c405423b8f46273c11d87a9139910564e782170a6508064e78217040206260c5818906190ee61dc83d78a6216921e8c9cb0c0e160a1e7c0f50a65014602889d2878303142c243a9818a088408c438593a206140d3880886db0db444789d486eb1384162c2c513a50dc619084be86af20c4417830e86a70d5c1a989e085c7342c1718d0c80170dd421a8371070a0f1c5cf83a90842105400583c1079e0f445bf8b8107ae10b459d8b730ae22c32216cb13164e10b459d8b730b2a2c72216cb3516462ccc5a48b5916c22daa20ac415168610b40a88b54884310b40a8842116b22db40058b80886b03ec5e4437597ba2f6c21a8375179910d61e38b9b088a115c20ec0fb178d0f1e21a841d07962db41e3842116b510765be83cb16c22da21e5c3c716ae2d541eb83ab167d0f1e1d5841516890eae20e862f0c6e0f1c1e58629075518de1df8b108c5f173c590462993a618a457084e115bd18a64e58ae100a62b7a311cc8d000e323a30fccc7000a332230ecd89077a362a30dc61b1bb225646eb461b93a2375c2098dd88c33380c22e8e008c2f387c1b78e208857389c0048e28884310545a4842b0b9e0f3c59244158842185c1df84148c2f173c59140fb977a03ec5df4615939a181c3cc872083e3310c0f88c448b9f2c6c0428b1c8b932dc45b985cf0b920c7a309c9d10ffe235c262880a8c2317f434c460f8a2a1bfa29fc39b072214fc2c6454d8a9a130c25f41c5819e021438a81c48c1b244c54289148c1721644ea460982d22782125c9cb0b06092c34b4089939a02242fcc081062d0fe66ae8d5f09fe22744ea42f785ee0fe20e6c1cd1399111e22389d68be3159c2f7c79d0b4903261a380c9069903de07b862f139d177e4e7876b133626644f145dd93960924128869488bb11744eb45db8b52170c2ecc5b5063d101e1ff840713c1175e50181b08bab03ac0608141023d174e0e880c1036505be0b78066812f025c04d830c8ba30f741ed830c8b9b100420489e08b97274c1de82c88b8f206c412831e8b8b275442f8a8510c1170e2d481f30b49170623f82b08b7f216c4ea4089838a072404485bd83a60c5a2cfc5cb0b9a278a2cec93f127624e449e831f0b8a171c4f145999b7e25046e045979132227c18f458784c60a444f14585835a27f40d845838d26272a2bcc5110b1104d64e589d309da109c25b82c1026a031c04383168aeb1b3436585738ffa0c3a2a5ce0908ea382a2a3c7370e62278a2a2c7810ed1150e4498891063d118623083228a83284c09d453f8a2e2752161c2c313a514f65fc8c0e8a77310c0eb8c448a73273c31287708a6f218c4ea4535837a090c18745338402273a28fc5e50bc1147652083f487ef109c1fb450583c207f42d545039bd60d146f64501944e0802254c9cf046e12a227fcd5d06b6357a27ecdbf1b82251c4a4831e89f70c7c3e9886289f30ba422344f7870228e41be44f59a5e3512279cd9306823652275ce0d09d513c617c837c89df1c8c4e644ed93a6109c16144b5896a385a275c4b51c2913a649d893913c50ef61de89d289cb13942d544e78f02153c2c544e594ae16b2271c5730af216aa26fc54b0a0d13562f4831e899b116c25ec171088d12ee36285e08973116c22344b1931612c225bc9cb084e04e225ace110692384a259c67b0cf212ba258c6070e3112be2d28a650b4d12b63ce854f0b4912ae3c0854f0b1112a64e7818303fd04fe09f89ca894f1a4c53a8694894b1624532858689471e0424e42038406273a245c48b13a907fe0ff89ce89431e743b5449f93a60b1c51a82c2858f0b1c4e9449d91ae15742c4449b939a032c0e644998c0a0c3a24bc9cf042205dc10244959396180c349449386b20d5418b41398272272a248c27311fa0c3a238c471131e2732244c8890911123646788c713c50c1618283070619122e140885f0913223418f448593961a7453886968907) (ReplayFast.packedGroup 6 0x226e3fc8810901320244e64845908a0d1a29fc3990b6614fa449c77b0a71224623789cc911f026404e830c84d71f7413589d490f7232c46d84e890f327442058041055d21ce187884d06e1219e2ff86ea8f87060c3e14863810a1692430c42907e9217e08d8a0f0241217631a80f50cd1216e4eb846f099921664eb845d02e2111a42ac66914ee1b0a429c4c506e1213e112820f0d8507364e681d101960732426c6330c620c3a425c0f10619211e17587f909921c02422c0850b49210611b82088c5718b4315830e8f83149439986e4898f131c1b842fb85f602643e0483f939a074c04081c6907b27542898981103920ee2b3877d0b66145446b858c905b07e411585aa904b26043ec8910904318ac28f481d93aa1f643da48138a2e16cc2c64811922e24543ea880f8bd60c7a406c8fb11fa0c3a405c7cf0d912026292872b0ff713bc53986e6844f089c4f047c3813e1f0a3fcc93d127e0c7a2a0c03f0de507364e681cb140a073209cc9cb0a8204e23fbc45b13ad00e604e80388feb016c18b4235846a08fc4f047f3806e0274074802c8fe3275c22d84cd088e1b3c4e647ef93ae116c0be8446899b13344eb47ed8f3627323bac7950eea1b0a3f5c141028a124a3f4c117142a04623f3c1210f8b05040a283168f8708dc10b80e704111f06041806d02dd00e601c810700591efe2af86768f7b1ef446983a713a91ef646c89d084db09b4138892c8f7709cc137892c8f73030408f47b79ad235ac27f8d511a6634f23dac9d5119a16fa3d9c9cf0c4a1dec33d47b1939e18cc2b786688f5f206c16a89d08f5b34e46a947ab9a7235323d4cd111a4d1cc61ec8cfa8e5f339c67d462399ce340230fc6230c3d1c8e6248c5e8e433124632471f889230ca38ecc1d1865191660e8c38886f10dc60740fb81f62faa321cbd117d511b607d8be488832f445f2440f881e1cc4689440f87b2190c67e43d987b2103c220846d19610f661ec8ce8881f18a4207872f18ed18a630d872318c1186e30c872118951866224871f18691126224871d183d112621b8629182110de217844917f510be07d843717cd0f0e194801305e60f0a07dc42f01f62f4a30bc6ad02be191225dc63111fa0cc430185e7097517de3d685f68be723d441d444592ce17ca1d5c3ab08890f561d58b6507aa186c5bc442f875610bc30b8b668a07140c30c47438a061d0a39ac7350e851e9e6de8dc68f4736ec6e3479f9b4a36c23c9cda51b5d1e466bd84788f1f356c6b7478d9ab235ba3c4cd5b1ad91e166ac8d6c8f0734bc6a347779a0e34723b8cd091a391dbe6838d1e8edb342468f476b889a33ca1e6cc6b07991da663683cc8ecf310462a475d987e31523aacc4118ad1d3e60b8c288017002c603445780163012222cb65085d0eae22283ab1681111659e8b5288573864215441d9c3238721e3c3c717dd100e1e38bec80170f1c0058bf08797100c5ea43c78e9e107422b844507960f1c5ce474f88062f623a4c40317ad10ae70d842a896b383c25a46199bfe18623a1cdfd0c31197e6fd865e8e6f37e432f45039baa140a39acdd30a05173e6e885ce8c3b373c2e7447b9b9a11ea23ccd8708f111de6c2847689e7360c279861d1b1913ce2798d968e6333e4321c3d919c9113665b844c889732d422544439966110a30fccaf08810f6623686430c3e32b41ec8cbc8c3f187c665464399aa335a1e6cc7d079910c663d8430882f31e420b462398ea103a236c72f08da188c63986431905188e3118c908e5f3174391cc470e4330c438fcc1b0e3b3034314cbf708932f8c21bc0fb179d10be5bb83d481f7186c07d8449086e2e545ba842e81f703ec5e0461b96c6185e59e8b50877f2b441df447d959e0efa215c47d0856185c712442b885638b223ec47d0c36185c711461b885638aa281c5031bd2186c6ef45038a0637ca2e7c5cf1bce186c6ee45cf8a0637c223dc47b1bca186c6ed447b8a0637ba23cc4790c3a364223cc4f31b3511de23b861d1b1d11de2798d98889b113423b83d9198911de30f8cd2889b335466f444b889611341ec8cc2889b187c668444b99aa3372221c44308960f64660444b8c3e333a221ccd519b51106220844307b232fa221c61f1999110666a8cd8879b0f342208643191511063118c98886311ec2188643191110c63118c96882f11e420b8643190d105e3118c94881f11dc20786431909103e3118c928807100c22683cb1732110a201c0fb17890f561ea844b088210c45cb43d581f62f0a1dfc4170b9e0efc20783d5080618a238dcde10852378a31ccd5d1abe0fe431c450d939e03d420a439f872a0e7a283c3290a1a141a308c9cb0d3e1842033c32900da019a2ebc9cf0f3a15c21c1c3bd11420e0a2cfc1d10182175c2e9454d8642153228fc3310a3d1676194808300cd05be194816e85d724e449d859f0b3901be194806f05d6019a2bcc5550af1137e19484de87cb00141f2471987a6275a38acb730b762dc2387c56d0d8e0f7a380c58b14b61642102c9cf0a66286c10246f38236283408e40958672025234bc69713951a7634e89ca8dd71c844e646e98e3a2732373c71f13991b9638d89cc8da3001c3da469b8d36272a191c32313a91b2600087c4868b0d144b943498692265a243c0050ff50dbe1b784868d871db44e746bb8ed2273a2a4c3390a91))) (q (q (ReplayFast.packedGroup 6 0xacc51882b082cb05840b289e09533288c6d5477f8efe254c3424a97816a02bc0d54a9594620c9a549c517063d2a462b7856d061d2a3e03c807d0f6927fe3de88cd064d1f6e28887d1061d0d2e1a68a33069509ae13587db13a10cae4ea832b13fe0c92540c9611269263e3f2898e8a8b273c315854494f71e6c31b4285850e0a14538c93714e224c253cc9d31396013421382c3006a12da53ac77d0a36162252ac40b14a9299616182c708520a1c4964a5f922229b448b4a5b913e1fe452cc00306ca0c5a52ac041023117062e089d081b303644f04a4f8fca1b2205fc0bf149b08840d54a4b8ffa202a16fc2df13c1292631284a094831ff436447b38f66273a251c4cf09451ece3cc87b2917b031408e42898d320664144831e8ac3158445e4a3f91be0e9c4ea82e5070d28f6172809f076627720b3cbf317ea057c0b383168bb316cc2ec4a3b8232022c08d4a39835602340d74a3793a2099c15b495b92b60fd251ac9d70791014e02989d2945f018c02f81a8945703cc08c49ef93ae0f742e882f30fdd27065b081509373116c19144a18ace1282494c33f063d23de4ea89c10d4d1c6e2a7867488fb1c6c4f789291a3634b468a89b8879711f45f089cb179a269c1e58be917f91cb638d89ef12521cb23c8c71b11ed1d264f7879088f71c6c23d44f393de13ca30fc47d0e910f66482861e877f11f448283bf07b23402221c9050885186e23e83bf0c363192225c90508951dae482876a880711f42014a2988fa0f2a07dc3bf08fa03ea1e3c47d078d1cc61df847d120a1cc238fc47d077e1c7a30cc47d077e1862207c3bf08fa24142078d2688db0efc23e846c8c5311f41df8628944f0efc23e861b18bd10de23e83bf086d10be23e83bf085d054623e83bf02a1112623e83bf089230e23a7c00b0e9d1cd638d87348a071c6c28147438e361d0a2e7c71b0b9d187638d861c8f3f24a43cf479392521e4a23bc9ef08ed11e64f78d7d08f128964948da0944724a46d141018aaa1564187402f823200bc08f40fd81fa040418645958b2a273a50ec53b18a1286e09784db0bb52866142834684db1b2c36689cb0f32181c136830f109a055c1e84a17842e03d408c4a118d4e2a043504a0f826e287409f49c391a2270a1b3cc4303de31121afc35f06ce278225ec9d708de12f2505cb730b762dc2504cb390aa62cea4d6c9d51a6a13fc4d64a0793961e7434e494b9b7e252c6e042d1881603d452283f4859f0b3c16889e080f701e403d85be940733dc4e98d191a3628063288cff13fb338467549f79a2a345c3288ce10e5d27ce3728a7b0c6d0eae3cd86cd0755081604f8211040927c61d982e5068d0f9e1f3802c8b970ef433f4457850e172a005c47d08ae002c5ef89a68017100c005492991fe367a23ecb91018a2e4a1dfc929077e134c23e492993a211f402383be920b24a448289d093df36041d38d7e919f233c4ea49ed8ac214ac33b49eb8cc62f324f4c0c30231253607989da8a33275428c889f0c15012e02580310059252e4a6894b063d035e06c80d706990eb61d6838893cf158429585ae93cb0214298834a8acb0ef4477835086e3159426e83708f8f1f1c3f086c8937f26fc49a49df809e274a4eec3950711259e4e888cd12cd276e01b802c93b316ac0b685a49023274418f88110faa0a2c34c49c98b6a132c46989c794b2162a2dcc5b70b72278a4e2c5b30a4a16ba3eec9d50fba270e28d85be9383296c29b48e78b6614942d540498062012401644df8a56137a472c65504fe1a221d3c8e511ce0e9c4e848e591ca2752257c03b0059129e29884ae80ff129c4e5406980fe01a24dfc27d125926f64e7821701ea080a4ddc3b30c5d26e6695872d9a86355439649b78a621c924dac2d9062d249e4e78237124d26ce34f831e8f931f2436449b19b6a370a4d7cc430e7231124d6cd3d07ab35446b243ab8a5618da0a8c3ab02a20f524d5cceb19fd26a66df894d1b81269e5f9814917e926966ae836b1abd09664e585fd126a096434d49a38e7a0c7a4d0c7e3063d265e20e842a82eb272c1e8860702e926565f986b517e9264e60c8c20932302944f0498f850e0d424b9c9cb139a17ec37582570d3525c60fc831e92df030c0d546e78dce13ba4b6cc430e7a31122cbcd5d0b2e357a373c1fb03c21a82126c6e7049a18da4b5c9cb139a17ec27782570cad25a629b82290b7d259e3ee819892ab2fcc3568bf4920b32a43ed8caa82eb05d434d472d8f1e1edc3c88d770f2611dc48247278e4e1cb24a8c7d9129317ac49f890c90cf27343948866928f144c18749458bc20c3a396c72d13c5250e6aa8d6880d301a43494929995209ac6554927820607fa492c04f0fe524163d18da311ee24066d588f99b6e37121b6c36d062d23de39a861d096a1cdc20e84eb085523d6395831e91db08f44f048eb984230da471c51910c923764878255122d19e64e781ff142e19e2260c4c106e1096e4e685fb0e521baa127c25b049e1baa46dc5af14c216a246cc7d903331a240cc869889f7275424584890a3213ea469c4cb0b6a163a467c489063e1f4c35c48cb8b66149c2d548c793aa1f644c085be9183274426789570d1122f62968676916f237c267878b8a361e2c2c448b3939a181c298898b0c6d22964ea85191039228e0d381990b1522862d985150b19) (ReplayFast.packedGroup 6 0x1f8c13a87e104f2053452f8911122e0314121840d16b6273c53f86cd0d7a2ad442683fd0bea17dc2f9895f05ce2c5454882a912ba1ffc403837081df177c4eb82f113ae03bc4e889d708b2116c52f8911122e031412183fd081a17d42f982ed061e14d40ef8a1081df03bc10789cf0d961b3455a884d041e273c4e889d70792297c488891712a603141fe8445133e15645b4899d156103be41c83c907b6297c4888917018a090c1fe840d0bea17cc07789d706420bb403885d081df2ad418789cf065203bc1fa483993a2275c0d580c516360f222efc9d113ae1b7c58d83c885e305dc36789ce85db042c1908b6905d9079623f81e5059d0b9e190840d05ce0bb64eb83f501e20bd441c88f685cf273c426840d15220aa44ae84c50ffe0dc2154c2f105ce0bb415485de96d727543058a8b0d4d2da64e884c50ffe235c34a4b67825e052c3fc4b6593aa233429b4b6394f22d7e1d98b3a96bb131434a4b5b81ea2d6620583f48fb7275447b87db0b892d5e288830e950f24cc543893496ab0314061890e96a703e40788304916727343d288b2879f273c10789cf02ee0f3a57cc38d15f128ae01b8a2a810f0d9444c808696a3010c0208694969b273c3be86669697105c6268c629693023c18b4b4791a2146c4324417920a105a1ecc90507b110c648284308ed324143b443cd920a0f32398c9050e61103e482840e9253154446b88c4810f24a418b4073810e01cc08f4b45889e114c58c4b4388a60dba5a0c9cd0f4a181c29289f2967f0ef42b2805d154915d63ff8574967b28e4249405d86a201741a34b3b87220b941c44841841e210259cc8df099e162259bc4270a392cd66828a02942f010450b4b338a9e1df43b9499398a21904327899290a713744294b31939a1e6455a830f0c0213ba546c53b189924be22a836e881b10344ac89d0912724b4546892e8f671af44e787990f6629ac44949b59a16343417189b48d3b1a7434d8053085219fa549ca9313a92bee002831e95272a4c245488993aa222457d49a1934224da0eac1d5039e2782597cd0b0b8e3432596c6050bc129465168a5110252416638822518dd0f1e48283c714422fa21e3c3c7180128865f98bf517c228845ef4b2b9a460bf469048538ab2214a1efc55707bd2ca62f687d9121b2434546890e964f24fc4ea87f90a2e122a06ac9d304f60d4406a82c6815706ac05581ac964b10a420f8934964714c44ec4b2187120e741c789e0963f273c3cc86350cd12c763ff84c09637244454189148abf157c2b1830e9633051c0a189e080bf144433b4059862e074403b805f00c2016404a4b178206082258ac2e507662bd2589cbcd0c862ff45ff89a716232f7c2204b0f939e027c10b8501939e14041014b0d8d422844585c39b13a12c264c48008960f2634235892c960b1f341ab86c882bf03040af811e908305ac4204b038f36153c2d54b019aca359c3268d490f552bfe4e78211012e14ca57ec07903552bee3eb88f695f30e5c4f04af7939e084404f853295eb0e441c34af393a21f3c4604a2d8a2e16cc2c74767988607ac622434992ee0d223aac7670eaa310c6228c3b185e28b461641fd8b1607f42c44a2382ee0822422cd0b1a1a194441189d08f8324744e684e90ff224843e0479f89d2278c4bb89108f2711bc42247498e921e7a23cc4790f3d110e23c8792882f105c221440388063002482c3c718051e7e511879e889b288c6d6444b889624142268cf495e3112c6784ad3889633ba23bcd7908ed29e60508ad294cb13fc4ea85970d661abc31c449f893e2992160c9d3126a24c44b28287058104d653c8134959f04b45674aab8fc22aaa577c211013e040c4204ae591be2b9238dc9cf0f3a1c6a50dc12d14351e561d989d28b6f153c3ca85b70b5120de44989ce8eeb1dd44e747bf8d8e144c3df46498c9227421e1c00d0785153626e854c8ac320dc2b04a1194222752507ca0f1395253604d894c87570eac4e6485590aa273a576c45d088d190e30f864293e727cc4e640dd81ba2782575c799109a1dca574c9d70ba12b9e10685cc95cb146c5704ae389961a52570c7d91302219256fc7d913a12b76190830e95b735dc23b4ad99302226a56bc04f00592b56208836e8427084c10589e095a7028c1864ad191ca0c7a567c7f90bd62442566c5e70bc12b2e49e87e312612b264df831e958f0b3c15b4ac5833e05b434e4ac384ee0c7a560c0a10d252afe3ec88c0957b1d243c94abb95522ab44f044e1885e10dc29e89a717bd014e02984e11395016602c805b035d28966b284f3944a35cc2794ab98f022aba031c29b09d901860308065035d017e02f8063035d2ade2c68a510b1d26ce35189b2956b1b34365830e956709ac4894ab1939e0894557c66d14fe1aea556cd0b05c23432555c80d0f961b22554cd0d1a160b744e942e185c2274a553c83305d227522b9c7ff0ae5299e09089f9023d22464e7866914ce19ea079c525112103be07780f306192a9606a831695472734616864f138730dc62649018c3a288c48045bd938627520e8c1d10b7901464e580510f3a195a550c5e9121d12c625889cc953f20d441b830e953b20dc29786768c83314c3208c2d186d2a6e3fc89349467274c1628a33058528c64d7896d063d189e46b84cf0b151536313854c894312844e742b193a2)) (q (ReplayFast.packedGroup 6 0xa5e1668296986b318c20b8cea98671b3426f4c31845a2192615c5ff127e17ac3948620941b06b450681ae985314f46114c1f96c2282c2244c1d8a7a1c7260dc4930bf1305e1d989d2982b342c6868845103e278a609cb83189a14f41b3816696db35746af89a5010d197e3c1847c89d7197c27547a996da1ea2608cced19fd021e44f8086981f145c44f85c4981b1c745b44c0b9a2a2e7c69e42d99a160b646864c0991e62e7a603c4db0cad037e3fc8932814b041406f80a515f130165d68c03800a28c2600cbf317ea059c19c8bae97f7352461d899318ce10c45698c37189a1dc46818c631a32105c5cc8ceb0f0633fc23e4b8398462e0a4b8c97113952fe620b8c2318c62e0e6168aa3186e2e0a2fcc351069a09ec2fc459d98c6105a035c0830b3a03240358316807f274401f82d305652fde5a78b6114161c7a15bc2b713a111462318451088d2e365c689d0958f2b1c4e84bf1844624ba563caf9125e2b1a4fcc9d1057a00ec1bb82ae856f0adc4fc82b48c5318a41ec425984b22b225f7c44308ee23e63d18a9911f21e425f6c9d10ca2338c6a48d650e1235443d48d3d0e5e34cc1ec83910e460adc3b3836708fd195626586548e1334fc6a88b010e12359258ec2f90732027c1c4497f89b22c724bcc97f12f2278a5f5c30f0f7f14b43df4a7d8f3a165453e866c97cf1cc420787a917cb194467046e78e561b9a5f1c72f0f5126863e68a4e84eb09e413a85368d7f1afc360830e928f1f1c4a3828087031fe44d041cd870213dc586409183fe02442994089839a02225eec4c90b6a1c023e4c7e10f91092e1f989cb063e136c1254bdb939e0aa45a64bd98bb21c025ebc7d90c152f3e3668bce84a30c7c3fc82510c1903764e8804701b927de5ef89f713952f560c2858c97a70e9c468837e97a323442c44bcf8a5e017a5e5c225041e19d24fbc46d13ed2f2624485170b892f1e1d388d107012f161188208972f146c5cb4bc384560c7a4cbc5030cbe265a5e0c9a5062e2efe6ae83651abd25c64b98615137e25c431b49f78a7a27ac27048f399ee274c6768cff13ed00264798008977b0ce43e24a599aba357c4d28a590b2d137e28884de97771f5c5b74bb98e3a059c29e4bb7971e2ed64448a9297670dac18b4bb18fa216fa5d7c6ad0d6a0c7a5d1cba303de27425d6cc4303d631125d5c889171e2a4c5d4c5d91436136c530ca610b5d2e9e47788c4974b310c626469782da067c34b4ba38e02011c5c3c1ef170e16325d0cab70b1e134c08c4b7596ea0e1a103c9cf041a08c41034b2b9aba0d846af455b8ab613142c44a4184f224ca504c6c109bd24b63e885bc857b274401d802d057a0aca384c4ff1a651c1e38487071259265e25a84eb132d1cde39b84ea81bb0abc15980db01b9241621182ce8a970be44dd4445888a2902270c4451412138223ecb2b0a9611f2396c54b0e591e462a587908f532cac3d443bf888a282448283be8c372824222861a8f072cac3c144f5965613d207dca0901f51cc650484450e611c7e50484450e3d186650484450c3111b6504846c8c5328242228628944f28242228a26886f28242228436885f282421741519412054229ec4450a7911262228a0908911d3e222874e801711140058c17185512d62a584b489d7152c2754b9f965634aa5cec44518292e6e2228c1297332cac696465d808e197408c4b67973227445b382b69733237c2698588972f237c4634b958a361df45c481850b112e264e8877d0cca2e243804b938b1212742b4837c9723153c2ec859296cf0e9c5b34b8f8bfa24fc5434b8d95f22b1a47ac72911e92e2e28d877d13a2153c2ec85910cca2e260238b87874e0aba3cac2810f2a0e9c468838690f327441cc8878881f11145958a0919ee103a5c2c53b1859091e0608a67011e06c2121c243048e243a41bc2a9106d2e0e6278c190e392e061ae831696ff1114504846d0a7a269a5bec1e713c11c86390841687c711741f187d9122d2dee1dd848e96f3023c0d94b778fb22d922a5c54b1c122634705454b8a96273250ecc3d0c8107de11d81f70d8507be2c68a530b2107ae0f781eb062d1b3e4ea882711a21a82222cc0902e6302a0bcc9cd185e30ec50e417382f2273c367817313990a0e141844513a10dc668587af1a190a0e4ea838707360dc2077c9d7050603ba176c9d705d92d764e888df16b92dd615d82b696e700fc16982b096e32a646db448d891a14da5b7c93d122d212e07c884a96db1cbc5b4c72307b12d9e0238588956324f452f4a05869e28141a84a4384ee0a2c538432d89260ba41964a419412282c27049c3983214ec61089c2851b09e41468a70938310341fa499f861e2a7c364499d86120df24afc9d3084e19fa4aec8d7074e0e1a41cca0916c2282c21745f7941227022facc23186e2a32141c275050629c227cc46f09f117ce5698d028bbf275446f8370888b27541c388e106e3146c305427d906a2902077c14b025e03bc3fc8a7081df03bc3f189d30fc209f413c828706e10ff623782e909990dc623783b305f20f241a384cd1222020c12185d106420c3c29a81df0d4d0c4618682f181060d1a176ca43088d0b9e188835085531b14363830e81df05344e68607137e258c2148b6714e21f8c13c87e104ea09dc07789d70792273430389bf13a625842148b6714e2) (ReplayFast.packedGroup 6 0x104465482f90ba227bc0be8d3308a234f45c68d5116022f3c6378c6c8ec7272c303879917be2744205803f02ee083c25c8d330ec627443288ce3179a28a41e3800b184a1d545f48b9b184230f4320876b0eee30b461b831108622b4c6818d190f061e1410781771bee369c2058b9d1aaa35a443c841105f2110c654845119422b1c23b8bcf1aca2fdc6428d508ec735746af8bc1010e030451d8175033e285c02387630e9a1c0225cc2e9097107164e889d3139a01641f7842702e2272c1ee88ff081610a44fc830508de21640e243a1939a14ec5e68a29078e30646128c2f187631445f4843113862e6c2208b6102a101660b889d1081600fc21184190742016415b82af17e2086c482803b08ca27ba02cc17113a2016416683a1146d32e65c788ef150e2ea446587f895bb23bc6384aa395ba0c12531c4ef14c6096a355caa30b391aa635486ab13c52b0646f84c514e906d60da8ac0948f291c3c84b998e3a2da41b38b9898c71df438d4c1382a21102420cd1917391e4617784b88623318c6098c4d0a7a0014188459f9ae219442188ad31a0634645ce8789157a1e8c3c88dc51b6e2a6456d8d690b3e14842788cff14f22102642c721190a34f265bcb690c452fbe6ab87ad17dd2cce35e8b3282cb0dac1b08164996b2b84042835b0695322e6708b6494bb2f7c4e58bcd0a422d941b882d914b93226623861698d33064610864518c531566ab8d68979f2fcc0b18bf496cb188c5cf8cf70e5d2976600861916d10b3e60c861916d22e1451341e5919a2d9452e86b883c707940f182ce8aab15545e74b7d988631140f88b7c97332f345b48a2712da2c1662a8bf295ef2fcc5d78bf489e30ecc2784aab8bd61882091c7fd02462c1251fc8d7147d1da64e7817715ed045608981151555112e3b4844a879b0f34225476b8ed21daa25ac3cd0ed5107625a841c8f072e643c14bff9732350a5cecb991a81100e2018b9c878f0f1c5ce443198d210c25cdcbff173511d64c6847513991b9e37389cc967f23bc59f4c838ba2275a62bcc89139d2dce62b89ce8fa71f4c4ea45718ae2273a228c45113ad29f653e89ce8cbb2dcc4e8441388261972577c3c913ad0ff61fe89d687c725641f144f989f2275a429c63310a52b3e0998ace82d705ac5774aa59916273a360c8310d8110462088aa49413143c5044b97972e27520fbc56903ed1ece3d989ce90431b2c47e860510411c8e6418b828e131c244d645f58bea2e0a1ecc72307b114be4e686cd0a5e1e642584bef9ad235945f74cb389b616a2658c60514f513660be806d0355130626c84c0995f117432d4cad91be29d426282a894f727342988a7a936f262c30289b6986b0bac3fc851703dd210662c8c3481cf039c4204a27944e0f62655c7870ef213a2654cc43188a07c40f38b8c93eb27344c5879913e92d9e3cc86bd0ee506161cd839103090e861d1845b063a0e840eac1d514190ace5b382b2994f31343904c83990617d25c5c4890ff2145c432418594ea19940c28b8a96eb2dd44e84c9189121fe4648831e971726045db461b971e186c5c54ba9825e2ea21fdc2ef07f5186e4c08888882f186c20b4c718a62262c47385ab13b21fe454389370bfe1f8c2ec4b5f9b4e34fc6ab8d690886328423b8d650f5a2d7c6994b7585de0e445ba459f9aae31c469e40598b3e116c02c4ca588de0222530c5d914c2176a4b7c45912dd328e3c28d55157a35a456d8ca19b66369c2cc88f8993f2e3c64ec48915c9326e44686b8993314f43224c978e3a300429e4b4793022d1a391c71f0a761c8a57ac2ef15e92eae26e8582932f187423d8996838b22245c785d911a2154447784e51756220c440823b038a224a64acc930b8921f643f887d1125324e435886f112532463f187d7090d323e4e6898b0a621e944fac60713e50f561ea8476823b047c4fa811c87970f2c5cd4c8d850e0172589cb1317352e7e68b8b9e9917153c3cd8c569913153c53e48bd8f8a22f2643c799112132166758c66990731dc6264c8193962f844d3840e806b00d41a84c71962a34ca479c4db0b5d1cb65018b9913a63524396847d173e0dc416c8c7111e51cb66a4872c8fa71f4c44c8b6482cb059418b4ac990ce2b2202fc05f061d31fe4048867063d31f64c682ec8cbf2e6432f42ed93ae0be41764c7b8996163c0cfc19f02da195a63cc33f136931de3278c2e98bb2f3462e4c6f98de0f6242fc85f024203144874c75969e2f345b08a0b09c1203e407860c951b2a344e645718f3615c2639c44d1b6d2c761d98b1c841b08341044c7187b23004637cc1d0e4511165a78bcd088906de0db865698db338c4e889d319ee19445f1415382a616225eacbd50b1131ae4e58be1134e1862625cbcd13962f844d38c4a882b273c04b841498cf33fc2904c6580621bca5c0ca0500ba2e02631cb830a763132630cd5d1abe317e1b0836913c1317638a84e098b7319c2184541987215045e04c578d7a1df4361408786d6021a552c39717e100d602e803515492ff65fe8b9a8623265451842f785ee0c4262ac61717e90bc618082f08d83144c36045219a2a2e7a283c5210a0d314e1f687f89897110429e4c4982f605f41864c4780b601941a54c418ff2183261fc2f9137506d60da81b293db34f46a846c18d8227b261ccd5d1abe2f041b4836102c9)))) (q (q (ReplayFast.packedGroup 6 0x272c2ae89cd0aea1e6445f885d0fb21b9c21482b7139a15d43fe87ff1396181c3cc855d119a01f428b8511061e20344268b2d02ea178c3fc83eb063e24cc0d582748dcf1ed44e5855d139a15d44bd89750852107c3cc88bf10ba23fc1f58502856f1ffc15b89ca8c37272c30381750d361aa418f460f995630d22b7c9cb139a181c3cc8429164a26fc2b7893f05d6145c18f84cb02ea1d2c38044eb9b4e35246aa878f157a32842758adb135e1d9c52c8d688b3f04cc4b685c90ad915be4e589cd0c0e1e642148b2505d6163c5d184cb0e8e1d2c4b8441d91f6268214ec8cd0aba234c3ec886513961e743fe87ff139a15d43038c33083a21343fc8971122e0a744a98502812b272c3ce87fd0ffe1574466807d0a2e1444426830f0c06125434d84db0ff224cc58d80c50a6a178c5e5831f02be047c01782750c2e124c22d82470102074c51780948adb369c5e68a29078e2fa42fb84411736309c6108c3d0c82002c3aa8431089633dc38e872115e2340c3b68a0309ea2e746aa878f157a328456d8d690f6e26945df83a102ce18a2281c8cd0aba234c4e5879d0ffa1ffc4e685750c0e30cc426830f179625c434d8b2d131203145d0811f0d6e16e2275cda71b6633dc3968ca119fe2b6c6768d6916d226945df8bb8848f272c301845b13a6273412385750f322cb45e581750d360ba406289710352047c23a8c8888f7178c215ca41063d10764e6822f03f6141c59843a199ee274c6768b6519fe338432885208357272c301845d11fe15d43cc8b2d02ea1a6c5e580c51212096408f81ab126611d430b843f19190aee042834e8573132c1c2858e856f14bc40682478ffa272c4e6852f0aea1e64303898b109a32fa06ec9cd01ba181c23a8351088e0a1c0b9893310121fe20e7c9cf079e028405185d0838b13a41424189861e20342f3890e830b05dc25c40dd96820a3418f40d78312085c104405990f20162039c56f0ada2a44406806b8fa2293a02cccbd00b201ac03989d281371af447a86fe80e71df428d898113a2102c214841f084e2dd44e588ff0a9e186c5c482b30b6a16cc15c82bb05f21e5418f87f9067e17f423f893508ea0172035cbcd14520f1c0058c19184a1d544e880591ae22d3c2fb86431b96102c67189d319ee107c213865116ea36cc5ef8d330b3211045cd8c21187a19043b5877709ea01ac02c89d10816274c5ba8d3319ee19446718bcd14520f1c0058c19184a1d542fb8643084e2f7c2208b9b184230f4320876b0eee13d420f85991b66372c32683db07ba0f246d38c7518d237dc2cf406b9a9213c45638c5918b62b4c6818d19173a35543c783c91b4e2d8463a8abd141631a43d1859d19d633fc2908d3d0f6e354456d8a991b6e371430e8503083a10ac275847b1b8636d46d484f31aca2c044d28bbf18da059c167405980b2146c65e855d13a2102c3be82b311a229d402382af148a0fbc21489d3084e0ae415d89cb00d601cc47f855d030901ce23782f113f21742035c42911a223fc5228059197a1df44e8840b0aba2e245ca89cd0d7a274c21389cb0c0e01ac3cc8a75008e0abc28d82b313020fbc37989f9072201cc3738475159101ce15d82b908460f744e8840b0ba20bd40be844708a200d422a815b01b901ae3078a8680b327444e9840b0b320fbc65e805913a6291447f8cbd15ba071202cc9f91a9237dc67b89d113a619446718bcd14520f1c0058c19184a1d545a785f70c86109c5ef84411736308461e86410ed61ddc205803f079229146d983ef1b9617440be80590ba205f41ee82f513a2102c4e9803f07de01cc2378083097a035c15b821b07660ddc349806b03463302039c5d102fa0f7417a84511a9237dc67b89d113a619446718bcd14520f1c0058c19184a1d546108c3d0c821dac3bb84271396102c01f842308320f246d383ef148a0f6c6e58c2d142e30dc21c831108622b4c6818d190f0610446548b8d04362f3c123853d17821c743c2872119d633fc2908bff1aaa1edc2218ca108ee35945f68d5118b234f45b18d3280b3273461783a100b211bc041853b13862b4c69980d7056e340c27a821b179e073c5b08d190136071c50584170c522e7462c80730e62103c67586231aaa2f045cf878f06ee2d7a660c15b14cd32fe0ba897095bb109c4e5855d08521e6456e4cbd939e2b1c1e74cbb861e0c842e84b8b8c0e26fa563c0a101461742485c41d08550ade4e8840b056e0abc15d82b9158d183e4c0893f0ff22e2c485822b0c1d321602989da978b273c35e87990ce9039e53c80e6958f0bc401d85d0946f11dc650490582ce2ff215ec46f05e1026e6718bcd14520f1c612842717be2fa41f785f708822e6c6108c3d0c8210c45698d0308de14ec0b88d4913a219446fb83c91b4e0f741ed840b041e026c38e872119d633fc23e8d7113f229e45e280d68137109c5ef8bcd07de17dc22089d1081614f45e780d7057a026c63a40d782e2108c20c83dd13a2174417a8083097a114422a890513c2035c15b4a1793a2274c3288cf719c62f3451483c7001630943aa842717be2fa41f785f708822e6c6108c3d0c821dac3bb89cb084610646fb83c91b4e36cc2058429185a30dc188843115a6340c68c87830ec631642ce8ceb19fe148423e8bff1aaa1e3c3db8443194211dc50b89f91ae1285e4e989d10816) (q (ReplayFast.packedGroup 6 0x11541ed83dd07de0fac2e88495111e0204025831706ca17e22b7caf11a0512561a580c906d60c5c0b2827d807a1bca0e7c1cf00a2021c4e5827d13a605c422d8079017e178421488ff07b60fbc5c785670f3a15ba13ec9d31396021c2f0805900a2073c3ce856711de1f6421488ff07b60f741f78b8f0d2e272c47f8b8f0f3a159c47788cd0fb201f403686b90ba22234244832113b214b4434827d09291a5e2b7845d16ee122426d89d90b5214b4434869704fa21322fdcd6708ed15be44781710442174c50681d30ade00dc025802d062e014c0028a608adf223c0b8830d060a019c0dd8446892b272c3ce830f109a180c24a8a8709b61fe21c0c6170de50ade63c8b2e839f107c4e941b7939a17ec3948a62835322344714051810e01640d483db07ba223c4e9805105de0ecc4ee405187d60fbc1e488ff139a17844e587990c0e23343ec842913a6106421181cf0ffa04544d086c905f20ecc0db89cd0bc2272c3cc81ab0ace0f741ed888f0c0e088422e897512f6260402882f9139a05f4036806708a2111c5068085164226340f386e480a3174401b802d0236014c02886b10d6e2ebc4f188e90b8506de4b4856f056e06dc5a841cf87ba0f6c44783c911fe27344e585e10f32181c46687d9035610ac1c08ab50ace23fc4e58799044211744ba897b1302073c2e88037005a0ea408d805300a20a7435886b713ce14ac14789e287032ddc4b4856f070200dc34ac3290ba10a3e14785a48bc3273c07a8768836f136c0db4381956a0e022b7c22113960ea408d8b1b09022ebc60387f888f713d45ce84ea8857272c3cc863309ba0f421c0c9cb0f32181c426830f053a05d423d429d909a25120e7c32909b2213418780c50bc106ae4cd88f1161106a620f89d2810f016404381a907fa2e5a0d4c1cf139627340438059119a157453a84cb15ca199411689810fb210a40d4841f13a506a63fc8607012905864068a4b061d025647f83c9159e10aa043c059039e05840d4842913a6108c1ed83dd07920fbc1f5808711fe05c42ae89cb171e02543ce88ef17520d4c4658380812b23fc4e583dd035615743ec82f908de21645bb881d192621ac288860304fa0a72043c3fd11fe0be42378859103a144403e88cd0fb225a45bb89d3076605c42ae89cb088e114422a80950f3a214c0438003099616d426d87010b5e089404285d30a060d2a043c7f9163611ec187811510160c7c143898f067e0bdc1b2808702ca3192281c0c9176511ee3fc860308f50d4e238879083ab0e4c18e838b03a90a76426897f061d09662218a3683571f644668247171e2edc3fc831f1922233c54387e314861444238860304fa2a8c42c41a9883e274a0b0c1cf139627343cc855d00b223343ec842913a6107c30381ab04b20bbc47f83ef07d605844e689cb083e181c2ae88cd0852262c43e88c5133626642b74161876605844e983b3079223fc22d82ef139a272c30387990fb201f428b851110ae00cc426811510160a1c14e80030996067c38082250e8a0d4c042863709de11d448e898f16360d540d443538766116c17789f1069e10f459e41618e62274c1d983eb07de23fc22d82ef139a107c4e58607084610643cc855d119a1f64214836110ca140c405828702c225ec3734161926a11d44f7898f06260e245f88023004a239c1a986f3058e056c0b08b3e8a0727342ae89cb119a1f6428186330d2a2132281c12b13a60ecc17789cd13961e642ae850308ea1fc40c288911162239a281c9d3083e10a44e589cd0f320f440298607164a25c424f8907156a131428186128e6300cc398811510160a1c63d829c84b306ac0e789cd13a6107c4e58607084610643cc855d1b96016446687d9085223fc1f783eb0e8e27344e5841f0c0e1e644668429083a14bc4c5884d192a05d428b82588e8f0be41d9874713a60ecc17c8d490792369c47f8d33139a37dc4e5860719ee2f3451483c717be2fa45a785f708822e6c6138c19184230f4320800b0eaa30b461b83110862112c3cc855d119a1f6428b85110066213408a880b15ee14f415b812d0006132c0cf85c9165e1c043bb82250e9a13d462c859d15e2340c5018b9d1aaa1e3c3a589cd17be2f342fb8441139628a45f48b9b183230846168c37062216741d08b6117311d2e69e87b71aa2110c65084771aca2f040af84db0cad1d1e3da86b908ba0d840198c33109a04544058c7b056d0956206840b080a245c487825505111cc64e68c3310991b9e09589cd11ce23c447487c08d2b2ad4283450385aa20520d4c0c503d606a214ec9d3076623fc17789cd1396181c3fc831f126a11d414e879086c308bc0fd86e509de11d40b98446856f0a1c1e488ff139a272c30387d90ff20c7c49a8475130a26244c7829d08a2111c22e845516ee245c44a8361129e254c4f082a3800e278a14ec347010a017419f817302fa25ac2e88053058e035401a8c65062d00ce4e5860707a205d434d805304b21fe423a893301aa0a1c163805d0c2e1bcc269803305460c5c34a833f0b8d09d63fc880d1269091e28b8c9a8357274c20f81cf139627343cc855d00b210a445f857510ba06ac13a87fd0ffe272c20f855d085201f428b8511061e203442683eb048d09d647f83c907d60a7447f89cb0aba27342ba8799117e21744ba897b0a0506ae4e9841f0766) (ReplayFast.packedGroup 6 0xbfc4eb8df71a920c2401988ff0792369c2cc8b6102a211045cd8c2718761d544c989d3162a26ec27883b30ca234cc63a8569158e0e1c50585f518b20e6c218859d08962bc43b884f502c6076c0e184ef19ee340c23e8cff19d633b4671844511a630644c086ef090223d20b1c31313961ca4319863105fe00bc01989d70a06259447f83c913a62c546998bcd14522f7c5f48b6102a211045cd89cd185a0f1c6138c3b1326002c3aa8309137631d42fa8431089619442788ac718b21674578877109ea0ecc1c3839b141615a42cc8df71b9635c4303884d04de24cc49e893f0bb2199460c844519da2cd46828b9d09d500ce01787290626140c4e8803318b233844e586330c62275c18482ff1a9237dc6e58d71139a1e643038db3179a28a45ef8be9185a0f1c005859902c6076c0e181dd09de0f246d38b6102a211045cd8c2718761d540ea84b518b62b4c4e98cf71376340c63a876d11be17d4469859d19d6280c67f878308fa0dc451888f518321cb20b1c59913a200cc62c8ce1139618cc31889d706120bfc6fb8dcb1ae225944e68607179a28a45ef8be9185a0f1c005884d101a09bc499893d127e0f245b0815108822e6c6138c3b0eaa075425a8c5b15a6274c4dd84f1169e31d42b488df0b9217642fa86650b3a30646758b99166a34145b2876d17fe1e0c27540339396275c019884d00020f7453c84f113a500ce4eb8329006613c44e940338146320a017c9d30832108c0178cf7139a272c28189650e521e641898831105e21343988833104e1d146e589cb139a181c3cc8831105e213434d817513ae35245ef8bcd01ea083c0bb803308a223fc2fb8c1912e211044c28989131a1d8c22387d908ba11540438163018a10ac14e416381ea102c08f81630d6215744f0834113c626643c3877282bf088452a4033939a272c25d842b06ad00be18987290a061d1c4e889cd139625943cc8831105e21341e880530c0e1a6c0ba8827151620cc07a820f0fb223fc4b8898d116a305c1f580d502be1adc14e80c5005e0c5c19c80328e8f272c4e68799106220bc42687308e8b275c1e44731917622e4334424f9396273430381750c6e093c375472993ae273c1e78ac68e03156c1ab424f83f2093a373c96d0d670d9c582465f936a0ce459745dd9a062cd432f41d5932607544ca8bfc8a07107c4e94311983230b44e68b9b11d60c420eacc5118060752238c9d319ee19446334445969e2f7c4e58c2d139a2d8463a8b98875b12243598434870308844f443138046275a127c935137e093c18f424999fe302a0eacc5113260d9c48241d39462000c5d641b78a4a13ba06ecb6118b901663e687b480a3273c3be855d178900d61c783ac806327343cc86bd036d008e011842713a5008e02880590852272c52283ef07d6037401189d30832108c47f8b8f09520f743ce854f17522e3c0b88c9f00620bbc22d81d507660e1a018c4890f3a237c0b887d9176a091c2e2845d12ea25ec18f8c9100fa001440b8a4310322834238898703a6075c0e8885913c616e418287790da200c41c0402380a2016425480dd02e2372c1f583ef07920f7452283db11fe10a423782f913a610642118c3f09e20ecc1c3802310b62e5a011c02308b60752011cbcd14520f1c5ef8be916c205442208b9b184e272c2228c23187a190453c8c5918b631a42ce8af100161d5422588df0aa60ecc3ce87d910b235246d38d711a6623dc4b485bf00fa33dc681876d140613d45ce8d550f1e2af4011800309b616d426587010b5e089404285d30a060d32011c7f916360c4c124833f0bba24cc0298287058e0bdc01a8022862735c42cb8d6915b637dc65040dd948a23fc4e58429139a181c06e898b11261f9425487990a5e21341e8817512e2137455a40dd985a273452285991b960f246d38db307ba0f6c47f8bcd14522f7c5f489cb1ae210a41e3800b05f22d840a884411736309c3aa8c3b1326037461f89d281bb31d45c18431089612a42a789d319ee106421184f1076629e41c38c590b3a2bc4681876d14061e0c373845b085a2c541c9831319c22df46758cff0e52237c4e687a50fb226045678ae513920372394cc191bee1cb2373cbcd14522f7c5f4815108822e6c4e68c2d078e309c61d8993170610c42ce8af100161d542258cf71a061db450187830b32272c6998b97173a30646fb84ea89530f741ed84a88d2f131440646578e4231dc20b44a9939e29e41e74477850e21ac1a8441d833e1fe21b2c969051214da178c12d175105961b28164843f359423b405180a2109c4e941cf939e29e42544087929e24e448b40738e1211da011c0230de501464e9808700a20bbc1d989dd013a02642e84051884610640e789cb010e014434b84bb1302016446687d90852079441e88a50ae6087c46689cb0d2e12ec41e8573130210a420e8073109a0c3c4bf84fb0bfa1ada10fc46f05f20ecc47f83db07ba0f241f783eb159e223c1c4839d0ace1e741788321006e276c4a3830f02c2014c4c78657043e317a35bc9cb0f3a2eaa34bc9cf01ea2c3a178c3dd11fe11bc2e882f501060bc41a582870fa6292c0b0831f109a25fa32bc9cb0232046c0628baf104a12564908656839f274c043822100a205c402c87d9039e11bc17c8859151e174c1d9842308de0be442c82fb02e20ff422884bd16ee))) (q (q (ReplayFast.packedGroup 6 0x15e41498ce11b4e109c2cf83b311fe0f4c1ed83dd1b6637dc26a87f90bea117430687710b8e03142f2800514660b242c282c5009a2d840e88d7109e20be407d89cd185a29e422380ff18b20d0c61084b506e107a6065831682d7310c62281f1175a079c16d82de8157275c1d982f907b60f7444789dd0f2a07a44e887d90526159c2cf816b0f2a159c1d982f907b60f7444789dd11fe27443ec89570bea07a4466879b10421ebc41082930f2a159c2cf82f913a207a422e897b088e119c0558573065217442e540ab90421e6c14985670b3e23fc4e88957119a1f642108427055a1a64462822711e2013c05547af94be0d944b4881d0ff222bc2b981b913b105ae1ed83dd111e0ecc21389cd05f605ac27785d10476013c025856d04f619fa2cfc1770b3d07a64e88957119a1f642108831101a07a23cacc3f13ad196636688548c83223c1bf44338bd224fc30643a1846623b20f4c9d7061227443ec843283c707a40f142e3822a0c3a170c2e106c90b6629083a105b20b8c5d68b688957209c4ba888b16ed01ae47d806a8527275c14988bf084e0a7c2e442ad91b2274214fc9d111be2afc4e84293884e0a4c4ab89d10b910a4e25582f90bee187c1e3800b13762d3c50583dd07b62d8407d80ff184e1d541e9878109e215a45ee83c907660e1c1d38a510ff229e462c85991b4e36cc47f8df71ae2109c26a860d08ba2a144c08975053e17a460c831f097a30844e68c2d187a19043cd8c5b08961e5418f87f919221f8c2ef898b0a621ebc49b82ad052616e432c82c28f2b17241b8c371000a109c4e88ce1099e372c3488cf70f5e2fec161804d1759196602985ae89570be44dd84f10ad20f241d98387074e294447f84270956255c4e885c889571e045ee87f909aa183432c8849108612aa3b1c9810ec51dce4e68ab514f513563fc8915177613523b8c78117b11d8e4ab8b288e9b11cc5bd474b8b52170c15e45a78b5a29a42d345858b0a06b403e8b38884327443ff84208e8f209c0d44745988e0c5a398c88f07320e22396c0f7166d1ca617f8bea8d171af43cd867489df041c27741ed819e1a2c1e241e983da07a418b40ff934e2ff205cc0b901fe04d238fcdcb0c391c0e41189e28e03211c1758517156d1ba637286e914fe2732033c17d00cd1ac64c087dc8beb17a449f89128bbf14c424487e313162212162c9d10ae62302068c0bd01a20b122e5c04f0fe505ae17c83c913a2255c46688ff02d611bc17d88590ba22a841b28321117e1ff442a890f0a6a16fa283c46713c110ce4e8895705c21794410843308af12f44e642e193a22a2c41883570ae6108216ec7f914bd0af649c893b18a5089e41089570ace172c51982871036292c0b08ab50a0e1fe418f85e9122502ae47488ef077a0f244ab83dd11fe109c2e882f5065201b42288161050e115c16e82e1057a1f0452f891308ba260406284d90156089a2eec0530b4917260758b588b7726040c4459f82e605c43f688548adb32944e645598f360f5a05cc0b90cfd140e02682d3146513be07f830c89070ecc1c440b981720c340838134839726042f38acd0a361df40678483039513ae3be84b18aba1aea23ecc4d086107ae39c8afb03d511ee49b8a73126511164e6898b19610f4649f82530c190e6e09685eb01350ce626585b50b150c4e2ac8ac0816f16ec05b42a5810a0a763fd89cc84933544676824884e7237c380426f8996162a12fca890bbd093e68c8782805f00bc21389d283bf2d3c5b08bf7141607765b4864f059d0756167871f0c9e2da20a9ca8b02a60d5a0abcc15000e2aea06ec5b909c900ce5e78aba805f27344e58965006610ac4e683130a0600bc0ef80330d961af44eb830902ae07544e98d71139625943cc8175183237dc6e581730c0e2f345148bdf17d230b455a82ff101a09bc3dd8d4912662c1c63e89bb0ff224f43f885f7169e34cc22080dd16c20c442cf41d5939a272c4b28033005e0c4c365842b06ad070e206840b02c72b7c3444157939a272c5e68a2917be2fa401780330d7a30b460c831313ae0c246fb86cb1b96077c0b9850312ca181c319884d06ae0bfc139826f0f7635c46a489330e06263463e8c450fe234cc49e893f16c20544220831113a626ec5a78c750b9215b2019c9d7095100be01780330a0627344e5896506261ca43cc81c3182e275c18485991ae22f345148bdf17d230b41e3800b02ae0df41c38569158e0e4462c86750efa17dc6998c19088230945cd831118761d542ce899318b6112c5788df71b9630b44e689d319ee19443a28d030ee2346423d415793960c4c2818965139a1ca43cc803313ae0c242cc8dcb005e181c6d9815703b618dc4e987451b4e058a0abc9cb0626140c4b28729006600bc4e989d10fb2272c4e6879913ae0c242cc817507a2372c3038db30e8a369c0b18615049e18dc4b98893101a07e40ab8ac316b9070e4e68607131612c443b889282c733845e68a29078e002c5ef8be9137617dc2208b9b184e1d544e68c2d1876264c3b589d709e215a44e88df71396181c3cc869b1ae2262c4c289891a920f6c1ee8a7918ea3164448867518c6282c2fa8c5b0b3a0a9412f8cf7183211145698ceb182a1ddc31185dc8067372c0178d711396273439487990a06181c6d98313179a28a45ef8be9185a0f1c00586330c62) (ReplayFast.packedGroup 6 0x5341cd42b985722742255c86913a9126e0be873a88c323ec423438389d6273a1bdcc63139d06ae3d081aa86db1e444eb4185830a275a191c4b913ad091e12389d4859b1e6c59942c388b632ba15acb7713a90a6e25589d484ef0ef42cf4271955e273a0f5c73d03d509a64158554824720ac3df41138226048a132c3a7070509861b68d5c80ef01dc19242598036005c0b3401d804200740b341e58926281202bc1e513a900ae164802b0cfd011602280571419089e6aa878500c507de3fc831f0fc629c20d6c5090f5d03de2f18b1a80ab015405080a313ae174205cc26113a9015602a89d680c7369c12c4055939e0154453856b00c629dc05c85890c8d02e604e80990ba1018e4e78055114e15ac03180b9013a02642e840b98f022f52031c56b114e015403183db07ba223c2d98ab680c7274c03189cd139e22fc07b80b90156275457789cf11fe1fe42588a5f02e6117427c40b9917e02e44e540f780c6273c02a88bf114e0ddc2b5826b01ee027404c85d081ef128c258878113a205cc336858909a20ad416982cd01ee08ec2b640f78172272a031c9cf117e15ac0fb89cf00aa22fc453856b01ee189453b89cb044e0004132827113a61cb4213895b13ae0f744478ab7035a16cc5ea8062844f273c2b582270c5507de3c08aae83db0cfc2a141bd92ea25ec4f141ad8c7a18fc2c44055917e170402a89cb0173273c31287810941018e3fc891280ab018c371805480c717044e780550ef615ac45f86bb01ee23fc453850f0a2a1514000826513a6109c39683f5081a17b44eb891307ba223c2fa893d03da1fe202ac5c1139e22fc02a86250f02128202ac68300aa15ac2e088bf02e6215411d89cf00fa0dec1bc837704ed015634185c1139e01f41bd837906ee15ac0d680b9000209943fe888f13a2274c21380ab0db20c9c1918269037a0154277830d07ea009403141bd99c631645a785f710322d845f08a0b16fe31a42ce8ceb1832187c1e38c25102e316c5698b35139e274c0558d3513a211c469e88ff117e22bc45381bd07a6275a0dec0d313a2274c21389cf0f02372c06281bd155e1e6c07b83f512b60a6c48985f509da24f402985da837b16646d989cf13a602ac69a8cf713a2194462c8ce318321d3c2fb861f078e30943aa84b50eee13d46d38781084e03143818c6d037a27344e789d301562754213840d12b60b0c07b81d10cda08ec24d8492837b244c2fa893d0bb2139c26487f90a0a08a411d8d5f0ee2140c2b68df4817317044e780b913ae116c4ea80ab13a502e634185c1139e01f445f837b06f20ddc2308a770c560ca40de81f713a6109c05589d5064602ec186802510d202e2230c56b117e170443e89cd06f612f213bc05713a602ac4ea87f7064602ec277830d004a21a409a41ed8bb2132427341ad93a61a0c47f85c1139e01f41bd8377084e02ac4ea86d9035a0c9c191878100ca09ac05d80d3111e275c2238a35148e11d40f689d3084e17220f6c5c1139e22fc453856b13a21ffc3fe84cf0c4e255c23086910bea14d42ec81f701d607b413b487d939e1e0455741ed819e07b236cc7f713a91a0e1ee89d684b335243db89ad04b117062e08a7907ba275a0f6c13d03da2d22163c9d3058e27ec16445c187b6275a230c95707d2189c2fa85d884d3275413484608587274c4e8801700320b4c2e08027058517be36d86d903dd0db66af89a506d9158e26e85630bdd09861308322878b272418f42b194a61a0a0f4c40b056104e618f85c70ca9013609c813d009a07a20f6c13d00520f1209bc1ed142a04da43bc77d0b16163426585150ff121a603b886586b20c9a1f8c9d307660fc223fc47f03c601dc5064727939a1c9c35e829c90bb03ac1fa4857939e153c5a6484981ea18d44e748478f9e293a421c8d71391087610e81e7035d12fe03e807909450ace25f82b284fb09f418b436984422bf20b2c36902c9159606980bd0ac920f605980b5023520ce156831e903703ac42e89ca8baf273c42685d68e43272c07584270e41123621a848c8517086c0d8427784ee0a2c49840fd81fa2b5a192c9d5152a0c9240cc61f13962f845f480fe902f30840bc8c3d13250c2e28d88d10b190b9e18582e6902b154c1be472391c22c2a224c5f70c3e2fa45fe8c2308921c8c20b480b909a321a335c4cf12ae19aa33bc6c70ced1fee04285f083f716e458141e183c207ec50842a3912a317c44e82a28fdb03ac20d87dd88020fd23e9c517186216323e6c1f30539195e30c86568f8330bc51340c380da030a3ddc0cf02791ebe29186768f2b2754418883c8ee32e743c48bee8e77003417980710d251cc6249832a8e43051402681388e0730644e68c2f0a76303220bc5f70c3e2fa45fe84410a7a31a460c8619082e2e1439040ab8156275a330c10307e919662b989288a23144459c42d7903e1c0a061c0c3149905ae5be82d702d502ae05583c88b97209c5d343b7876e11a433040c78586031c33f44b18f0212c22cfc2870cfd07b611d81ec8b0b1f5c5584579875e0e22037c86300dd10860b88c2c815702ac21385c886e313d43c242df8e760c7a16dc3b305f21cc2149c5e511fa243a0f1c2cd05a6078a113c79b0cb102ae4eb80ab169e17dc30f83c7001627442a788b7183230943aa878111be255c3ec84cf0d22228c0fe894b1416)) (q (ReplayFast.packedGroup 6 0x37dc38c8ca107910f8667b89d3031a1ddc5f28ad2874b05a41af40098f3a266c4c38008873710643ee400992c60022011c9d50736008a05cc3a5017103f6186803701f9081610289ce873709ac2df437d8ffe214a196c0f50a010c4642583f484c3272c5ef8663103107c640b8c5a823715745e8408d874e0dfa014c0c1011a06c2013c0270052046a03bc49300ee0c5a0f6c9f70e3907264eb83db07ba29e2065c0cb08de07b202dc9cd0102016c0e441ed85d2306a0cac7790f0e278a0c9c8df0fb2204c19c88dd063d06460f68260831f0e54320418d8eda33dc681412798a2108461d412185d22a9c5cb40e98bee1102069c77d0a3626041cd40bd8aba2dca012c0250796211c2fb8c4a8153111454f407593aa0d5c5cb402582e600940b888b2804b01d405e8b6102a22c4c42380d301d2159c3ce8025097605c41e480f918ea00dc5b0843d087610fc47f8bcd02e60464404840b081a27440c881950326048409480a90036008409383bd10ca195c3ec818c824f2d840a8800515ee14f422089d301aa013c5ef40a982a20c845e68af70a7a11045ef81450f8a050409389db015221741968b96831b1cc44ea41298faa24f432b4075817a2d840a88b13108e31d401b80d301d2159c3ce8bcd0c8610f421f8173183205dc0b88221184231644e68c2d1166167407c8c3702520c44626801b000a110462189af00ea2f7c0c784db0242049c2ed83bd01a904a65898c1902e230846168617186e06345d240d381a602f41be84f113a5034e4238b1316c20542068ca8d0b3902f61ed8c4880eb30640bb8171184231644e68c2d186e16746028c4c804b02ec62485f701f20f2403a826b087a10fc47f8b13108e312c074817718b216740f88c75006e05c44e680bd189627343cc803701f209ac47f81730ad2009405380d307d6103406883e10c2d034e5e6864307ea046408d8129062102f64ed8053017a03e44e68799006e05cc25d8119081610344e887fd15220f8205ec2210c2e02f4069856513ca17c230bcc2d179a190c5898c19062230842208c3717be1f9c62643e190122d3432b88ad10c904660c8819302310eee175887683e30df413581f086fb027463a41f1887e0df407c8c75006e07c44e940e982ee273a03ac3d302ee02ec5b08151162631244238c7518962f3432183bb087a10fc4e78c590b3a185c21f843b087a2d840a88b13189631d40b880e9139e1e7401b826b11fe05cc61688b310d219c41f0862f0816103411087e7189a30dc6108c191012195c0c987f9024206644b387c50f7a01d2338cc2d0fd230643798c210f8a30dc1b38c4c8c2f2f7c220853d17e62fd4338854f0f3a007c43486171196159431746719802059c21e843f11fe05cc49e867102e605c4459467180ba0a1c0b889cd062211ec338837a8fcf310c1b3818f0fcd21a605e80d306a11fa60c981910fd120665f48bfc87770eec5b08150877702ec40c826b1626211c0bb817d189231642ce8c75006e212c4e981f182e6312c0b883c9044227343cc83bd11fe30fc1dd83b10ace07c40c9880902322194206865683e330b45e68643162630641888c21088230dc5ef8c4d084e310c62281f107ea079c2e6486594361fe242ec35700e9215662d817718b104a60948b10908f05dc0b88c5917f120660bb89ce901723fc1e98a70852f29244e7422b8042006c14b41f983f208ac27247f7846208e44f047e388522d6a3efc9cf0f3a14e23dfc9d5104e14da3d7c7df0f96267a1ebcc3b18a101963d283d680b7016c032834c8f231e540c441e585ca0792192c9d505d2116c192477b8a36164a29ac9990a691dc623a8c7e80c73554031463d97c2272c5e6863c8e7b1764316473b884e1722392c02f13a9137e47383e58ff211ea14bc49304ce0a5a146c3d313ad04f63fc82bd1965032e06581410279047e41884de811f1f8c1468a4307c90236046808f023d18b63be862c85631f541584529863e23d429487248e5b0ef44778af4849b27343cd853104991c0e4e585fd0d6d1b8e22f8ad48db32e3c4e546bb93ae0f6c1ee8a788adb0c3c2b9856c8d470c844f746858bd219aa341c98b0ee502e64ea807908b602e232bc91714de244a323c79d05e118fe206840b1136274231ec9a7082d18b628a81ee8c57141c5c34627876628fa2b0c50f0ac117d61d983868bc7132c269831f177a217a03ac9d500ea21920d3c5c30b52069c18f45c192d214dc44b831e898f03e4257410b821615cc26343b79396136c3518484827f08e421183b6827b272c09e89fb027d167e29888ef0f36159c2d5420582ee08122c8c917081a21722c4c0eb02bd080e11d8799040515b654f84608837106c21289e082c7274446681628ad7021429881c68aab0b944ee44c78c5a131a2a2c20f1445150e3cc85388a6b237c4bd89530f0e1a12284c9d707a50ac64e882b10d31141e2c881ef0a0b011c4e843b5876a123a231c4630a0d140e23785f889df2c3413582ae89d714ec4b689cc89cf133c3c0859289a3154447784e489930c3c26e8872897315cc4dd89d2891b08943be85328807100c5f983c714522f3450f8bf483971b140e5409587a60252170c48d13a906d617089d4830306040da413982722742026c04d1395112632b8416886f10dc22440fd802203f2258c80b139d0b6616c89d28737) (ReplayFast.packedGroup 6 0x120404d40cb846e1aec104405b88ea27ba016c02d13ae1af44e681730d1e08ec02989d301d6016c4e980cb0b16237c28d823b00a61a3c01686bd139a109c06689d70ea21df4212830507920ddc12f859b0cca04da02dc46f05f20ecc02d8134826f0f6c0c740cb93a6109c2c5802d13ae1af44e687510ea61b1c36281730d1e08ec3be805313aa11bc174874d088e03ac4c68721168a0ec4065873b085a014c11d868f13a626340a48427026e03ac46b85730b3618640a784d70b26145436986db0ff218844e08ad08b1727444e9873a898b201c53a442580a61fcc2cd858c87bf148443943838fb216ea1bbc8d70aba01f43ec8981104e2b942448acf11fd0b962b78878842b33ac10a428998522592122cc29193107be21385c8805b1e6c4e6802d13aa0b9442d402d8b3629a43be851b03de00b44eb854b13a507be0f789d10e76274a10ac8651211072e116828882373074482402d8aba00b4468811b03961ffc3fe89d7079226043ec859b0b421dec1ef88030311072e08d855d005a234428d823b042a1d5c4eb80eb0b361e6c2d0877b09ce27341bb83df029e134c23782450fb20e0c4068981105e0d5c0c481cb081a04621c1c85b118d09164eb83c8842b085417c89d6842b00b428d811b084a1574468807d0efa166c3cd85a30cca273449489d706ae1f0c1c1824504820f2428089810fb21fe437f885b042910963be84c513250dde17c89d68237274439d89d280fb05b40ac877a808f0104023811a805b2754172877d0aba01f41d389d5072a0e4c1bb838b06e6267c50a8143028e08ec02989d708c6166c3cd858b139a134c01689d7084a2d144ca499f80a608ec347898d13a526560c385d084df05b413747eb93ae0f4a03ec9d713aa116c3be855d132a27444cf89d50fd60c9c03e859b00f207ba4cfc68f0476014c4c689d2932b172421389d29327235c2ae859b0b25263607584b692fb072462c41e983d22742282cbdf139621f4236850492e721f438acbdf13962d845a78a0b08da1c524b8cb4f141603ea06fc3d301bd25ae4e68c2f0a7631ba36ec6db0dba1ed243cc841140221e24b3c6631852198c62c894b0f661aac6178965986e256e29d8b4a9297306446c494788e2322a3c7cced19ee302467f8d3d10e6355c3c784431ad235ac4a2c64d1a92354249bc07913710e965f98bf5179e0e940b3449b8936306440b477b8efa1dea0e6c99d039924c647d891082f702140bd492199da188a0ffc23b0f3607fa48fc8ef0ace1e6c59140639a6a35243118b6510f2018a424ca0b0e39042608488491395176e2a785da8a7314e44e7471596c21c5428247099a921c2248dcb2f13a219444e94919936a274a48bc9070f05206e2a780eb13961e7440d42618bee09845e6487d97be21f2484c879120f33dc67f4905994e26aa476c0f5041e08223e4c5730f920c3a125c9cb0f3a1894125434d88de0be41a64505985227ac32142bb8b5e236c15d44d389a614122fbc5f717fa2e6c51080e891c7307465346a588ba111a1b1c9cb0d4a0d8c1a248e196d2059c60e48d999322d2c2ce88d38a76228a467cb61141611b20f2cbfd134d006e1d9801b04f60792464c8e91192231234dcc1d134d0d8e48c891f0d350d763e2835d06c62c62460c05300fd14e63c0853888d711ac50c43ad91161aa41d646b7939618cc35b45dd91de1772456c1c90411229e3d78178845f273c3198a7c842b08541178b6a8d331f644668698914730b460e4637939a1e6431b4897939a30bc29d8c3708f9225625d8074910b02642e8487d82a22fa45cd8261179a304a3a7c25f13a91cc63218c29179a198c398425f8fb2260412f8b9683e31d3c0f843cd8c8a1ebc3aa81790799032e06589ca81f7054407d48799a362e72439cd1b17fd1e0e68d8782831b2bc40c6486595e2341242ecad30319214e5698d048863313c218459d989e1672201c403184920de2018c268017100c00543c7878e30923d7c3c7184d19161e3800a89c31384322471d89c21c72321c4e1184517de2fb86428c3f17dc30f45c18f5e0c3a03bc07713a9157e2e089d4899320dc4e744498abe132221bc4370891123e24789ce8fab1f544ea40f791fa03da05ec0bd139d1dfe4be877e821f0f244eb410b821e042a0c3c9d708de061c1808446908f014c11d85a88fd308ec04285ae845709ec115406b905201aa3e0c5610ad918664778a9f118911863fe883508c107c63aa81f0865b085c19643cd98b60f320f8c1f1079905460a8861e89372734616864f07ad05761e3800b184e1d520adcc3902b60574630448f8c6216520eec61903b90c46205831082f7004c24d4137939608ec0678136817f01e422d817b017d07760ee87c0818700540068c4901851096212848e8fcf26cc34e47dd939e21341bd47d593022f5a3c3c26b0fb221e233dc67b14d619d23b6c4dd0f3a236a0fec4cf03f91ce64e686bd0f362022398c9a713950d9646e83648e5f275c17c8446801f003c00989d70ba119c65cf8cf70e5d02e605c89d486b71f54243889906b6275222fc7cf061d03de49f80f686df117c111839306dd19060758b368c5f07242414617939e157455c458f8aba29d224ac91b092914f64e3858e8a03179c412443392ae10ca249c07d00da1632220c73903ae273221dcd5d112a357a210cdcb13ae))))) (q (q (q (ReplayFast.packedGroup 6 0x40c05a88ff044e03f439c800d03160f0c06b86a500de02143f4833511e20a3c15e832b129e2aca090c9d300b2026c4eb83db07ba025c1e4854f020602d447f822701fa062c4e883010f361af40908063163601b449c8693010a218c478828e82430c0437782a500cd026e4e989d7079201642a7877d13a2210c04d8121020623fc21389d707fa05dc4e081a884bf0724278409b93aa026c185423f847e0ed20c4c84d0b29016602c89d280c726641dd405993ae018c4ea805905d224941ca826e80c7274c39d89d700b2018c2a589d280c7274c4eb818908de274446680630fb22604075842704be1ff43ff89c107061e4428988310e1e0ba465a425f93ae06244e888cd00c6016417c83b3084e27443ec898101d6249413781370ba20e5428c8083069906264e989cd0d82018c4e887d9130203ac213825f0ffa1ffc4e0818884bf109c39c89d1119a018c075813793a21f644c089c102522524419406393ae0f2202cc50900b2316409b806303de274a07fc98117761fe4407406393ae27342a782f913a2018c45b885b13a9018e4e8825f0efa03ac5a78b6112e203fc30f83cd114e316c670885d09ae282c2a78d71179a190c6e589d300c6109c313898113820ce447f889a84bf275c1e44137826e1cec4e941378a9e1af46e58b4f0c3e19145b0897101fe1ebc3aa8a0b00b235c43be8c5913a2338425a813701d62cdc4e9413784be22dc2a18be108da04dc50e8c5b10ba018a12fcb4f0c3e19145b0897101fe1ebc3aa8ce1096a27442a7802d0f3627140758dcb14161df45e68643143a316c42e80630a36237c5ea89d101a60c7c094842713a5018e6fb89d51a6a018c22f410b8fae182a02cc05913a5026e4ea851b11ae026c3ea822d0ff1018e1fe86aa80b3018c02c87b3015627341fe89d480b3275c3be80590e760f244e8825f01360ba4085885b1399042e031873b13a203ac2ae80b5084e01443cc8673185627144218129063d0166085806313ae15745a686bd139a11bc36281730efa0be4223845d00b2018c2ae8b4d02e6275c35e89cd08de1b1c17c844708ba235c075877d07920d6413984a106fa210c41d884d101a1fe43e78b1b0c7e2b3c36d85d9093a001426988bc84e71b1c2f788770a7a1a5c58d405993aa146c656827300b1042e39d89d080c7018c05589d502160ff44e6410b80c6208405a810b0e75117e10a84f509e5042e2ae89d10946235c085850f08be0b12031c9d70aba1df439d89d100c627341e4884310761fe41fe809b93aa2e5c28d807d04e5018e35e877d0bc60f246fb8be118b21cec4e8809b05d2216c03145e38f3619ea031c73b13a220ec2ae884309fe352430f8be901fe1ebc4d38bcd01d230a450e86450eaa316c225873b19c221743558ceb10ca245c3c28c2d13a203ac21381df00c5026e46b855d0efa27545cb87950626146c4c08273101a2f5404d40639b960f4c094806301a60c7a26bc54f0266135a2d0cd490b4117261cb83868b7712042ec45a387662cea2d0c7b70b2635522cdcd490f1a1e146aa84ff1a6608522c9c90710e511c61fc843b08e115a661689cd1812282c0ea44718d5229921acc08106b20d2a147c727051e16ba1afcced08e10d76281835f06b9148e622844118851476010801f123104b6095812d1235142e0a5814d1235006600b8019123113ce6d38d4909fe328a094c9c10a3a23fc09444e78d32274225bcce11916188c43943f18e1213ca1e5c4dd0e510eee46a877e82ff148c285867682b305fc0ac8690836f1cac0db437795b637dc47c4289960e0c8a137c885090506a64e687390d7a1e6c13740cd93021f6446e88cd104e0ab40d48810818f209c64e40b5805a014c1f8402d8a9e00b2053c3570f9101f647e8500805b274c066802d11be146c3be8053015603ac213807d07662cdc4e080c711fe04a43ec8981159e2e442f180a7016a120c17c89d6844f08dc10b81c90306082203ec02d13a6109c07580cd11be01f43be8b371382204c47f8ad883eb0ecc27b402d805a275a09dc053019e1a3409d41f3872a223c241416d939a1af439587cd0c59052664c895a805b00b44ea86bd07fa2732093c5ef163500b64e9802d0ad21574278402d91fe274c1bb8149005a033421380eb0c4e1ce41dd873b19c2372c3be816d13a6109c07589c106ee274c0a4802d019a1ce41dd873b19c2372c09389d5019a274c313877d108600b439d8289147a22fc361416d8a960ce44e08127825230b44e6864f179a28a4322875d19ee274c4ea82e909fe34d43fc826f113623d418f8c7f1bee0094537829d0b1617fc310847519d602146a4867d069633fc1e583590f5e049c15b876b10aa1ddc290821509ea089a0a4c02d019a03ac31389d505d21ce41dd873b139a1df4029895703e617b441086750cd605b433e8149096e07d447f826f913604a43b886a483e727344ab88210c7605b461588ff025207ca0b6c77d02da09bc14484e70a1e12e20f9c9cd11ea0c7c14e851503e6139a1bbc3fd13a90a261448a8306ed023646b808c8b1b19c469e41e597d207922c5c9cd1316219a26bc14b0e79109602980cf0d1a283a1ddc0eb166d0dde0bf8ae2851305fc32a425f9332266c46b855d0775063e61782891399053e0e484f0826f269c614413593021f4452f40cd93a21cec4e9409b8482) (q (ReplayFast.packedGroup 6 0x1dac42e84f5067635243aa8483071607d43c28bdf16c20db42338451046e116c4e8839b13c22df41eb8bcf194e151467582150126250c5068443097e12745e6821f0c5216523aac61f18320f1c3a18a1d185a30dc316843117be1a444e58b61139a36cc0e4897d0e9a1a0c0fe8d708d0733845a7861f18321ad41e38a1d0ed630b461b843110ba13d43c289cb029219f467582150d050cee4e6860719c2274467b85f3067614461be851087af187c60c86b519c2316425a8c2d078e2df41eb8c5b10ba13d43c289cd13962f7c0fe8bcd04c203a467582150ea21a0e4a186828ea330644f08b7d179e31ba341c44319161d42239ccf713a635242ce82d90d2e33ac2d084728b6305642d842c593a21f6446b82c48bcb1e042f24511939a118434142c58f02208428882c483fb1e642ae89d111ae14e4312857515e607f239acd3f0e691a1669985599a7a1cd20fec7990aba274446b84cf12ae14e43c081fd0d0a15d455a88e512fe0c7a236c46d025a1562335c69f0bd2189433546858d3e1a122accd3313aa352423682150ab11d4e22187519a7a0f5424e474d985a166430f8c190d6a338425a885d0c5a16746758865122e0ddc16c85928e9304bc0ac8a608e87282c5b08b4f184203ec4b9473599d621946e587290c9a166c2d0810f15b61cd239ecbcd035230640a4863c803f265c6d4801e8e6f23bc46545e593a20a7c3ff88d7099e28b43ec8957067214443fc82c5101a179430646d98852109c36c473588f2369c24e450f9b52371400f850e88e734f46a8847289ef0f6c1ee8a7909ed0cee67b8d711a6a275412f84ff18b21a5c16c8d3d0e51035e1d9833b12be014c06b47299b961e2462a8adb0e511cce28b860a8e5711d4405472988f212740878da688e72b6c3c484790f4611ca322c5a10c891c9e221849c8113338416c8592803f36cc2cc89b0802f005c4e6801f107e284c04446ef8d221a6a217c9cd0a7630bc60c842f0ddd1c8642989088ddf1c7465b86ee89271eac2fd416f892605ba387c54f0f022f72384c2330a891bfe1c583a08c5716e431546ef983214844a3851d02ce25aa373cb6119ee077c00c46d39a9233844e88cf713a60ddc6ae8d5f134a19c444f82b7169611b216cccf70b3a26ac16c46239832188a03bc2e900ed188e64c862286770d0c19d84468a93227c2a446d183c60b2235ac3c706691a364e58c190c3e0f1c0a38817185a308461b89cd17be2f34074836719ee17cc1308ceb19fe1a342c94677844e19dc42046b38fca29c2355c3af07160e22349c52709c900665a780188aaf33ac34945118aae1442349ccf719fe1a4a34cc9cb0d6a301a207c5430bb1006660c8be30a3a00645d6840e8d2f210443c851d00322eb45a5462d969e18b2349cc19169e0b6450581ec881f282c2074691969e233a02ac0550b4519c627f867113a91a3e60c89a5177e19c447042619832051c6108bdf13962f3407482608d1b0b6432185208cfb2f3461685df139919ee12789170ca227f233bcc190a3a00642858bad1802238a339cb4b042919c6291876714b115060ad87b90a8119565e4831e8c8b110c039849d9b661272321c51d0a16325a31dc51d0a163002316cb61141607b2311c47d11a610c21afcc1912860eb46ae8d5f134a354444f8b051a7a25ac1af45e78c522f8a2efc5df17be179c4e5461d8c4a185a1b3c47d06ce11f4218896d160a307230cc9cd0a7630bc60c8b4f10922da22f7cc1d13d61c722f3c1df0d662da22f1cc1917be272c65386b3086d177e2758b68829309841ae81490b9f27ac137435d92b609866168c37139a2d2c37388d8828f187c1304145906e05e204bc3db07ba025a0a0c1450282051c0a1835c8b2b322c4f64097812e273a100c4f50d5608541bb4097812e08022c7c0cd139e040c2c783dd07b62bfa2c7c0cd02ee273a2acc01916da0dda2a1c8ef104e177a28cc7970da1144e6a88d3d02ae1482229c453088d143e2e78303094112765b88599093913ce1cc838888db15bc675859b19fe2af429087a30b4211b2239c32b144a11ca24ec7a3093911ce639847289c3269c40c44a3928613d456d878916e21d2422f849c89430c0448540fb934e03ea1bbc78512862af41bb449d865611ce6e28473121511b61958adb08da242a239c61d060111b64808300889b11343d3445f95321e9a1e1cd571ad50eee6aa878c875b35546b5436f8c8a1d7219ac6450ea9002e0058754865737dc39a43039bee1d0a180cdf70e6d0b9652e89d285970d2c4e940df91fe037a0c4c189139d0a9644383ac847f11cc11f41b7836e2732010c93713a9006e010801a851f0c0c165881f0e66151c2e342738cf6273a137c1a909c108de204836e846b0424430422785ca274a0d4c5f70c8503ee07d8bfc831713d43c44121991634f2066c9d7001a04840c588ff13a61e1c4c0842701d606a44e0890f0bce048c39d854b0ae603320d4c9d30e7627420c5c3c913ad04864eb83db07ba275417781f313a5013611a804c81fb014c05a40d791de02d62b38558813723442c7406f909a2d9a02cc1c903e900364eb800d139a11bc02c8183046e040c1ed83dd14f21cbc0d08208801b275c02c800d04be274a006c00d13a61cea006c79b13ae274404d812113a60f244c089d505d229bc22e805907b60f7404b80630a9e) (ReplayFast.packedGroup 6 0x33dc16c80d90c9605ac5be82c70682071206cc7a900e500ce5f081d519161b9c039402b8fb225d449d8590803333845a7861f18321ad41e380d7095200240558bcd0bee205c3b58c2101d6109c4e088ff0792269c50582f9076600646b884f116c220e44be873d0c4633ac42e8865122e00cc17c80090952035c1e488ff01d6109c4e089d111be1f642a7879b0a6200ac1fe846f10b223745b785d90e922c0c43a8a92805712a46708b4f01ae00240558a0b179a0be41e488ff01d6109c4e083b3003220e4278897d16c21cf46758c190bee308430f83c7102e269c31188650d6a1dac42e891704de35c43268c2d0d360364616853109521e6c6708b4f01ae00240558a0b179a0be41e488ff01d6109c4e083b3003220e4278897d16c21cf46758c190bee308430f83c7102e269c31188650d6a1dac42e89171ae211441fa840907b61fb41ee854f08b60db4216802b08ce2df43a88c81191612dc39a40d99a66085439482d91a7900ce4e6896b07fa322c25b86848033109c4e888df0fb2209c477801913a21f64309846111de209c21388df0a9e1e6c298826913162ad42ee856d0cfe111430289b706860ff442c8acb07a22a4c2ec85b0803327341fe846f10b2091c3df859111ba2dbc43887f90bb205642d34009803234cc6708b4f0c3e306435a83c7028e205c3b58009006613c44be8c5b10ba13d46b8810f1b4e30845ef89cb1416372c2cc8db316c21a440a48cf708d900ce004810f1b4e0be422880191a6633845a7861f18321ad41e38147102e1dac6108bdf1396274406b87d91416372c2548b610d220a6c29d846f10b207d447f808710ba13d401982f9053612f422a8b4f14162d845ef86910a7607d423789d1139614d41d98d4918320b145e6826f035608dc67b82e11696105c62c8bf317ea096400e8bcf027e18bc0b480d90bf10b86670861f18321ad41e38147102e1dac42e84f50f0a33ac10a8cff12861d4c29d8ce1183214841728aa9155a31644be87f701ea1512019cc2f186e18b46538ceb042a166c43280330a9e1792019cbcd19ee00ca0d5c96303550a6e5ef869116c2272c6708b4f0c3e306435a83c7028e205c3b58c211416273461682c5186e0d9c3168bcd10ba13d414d8ceb042a166c4328cf700650a6e65384eb0bc500ce6a48ce113a233fc019829b16ca148431d86288537352467089d10b4234f42218d51093a087c0398d5d1abe269444f8b05056e179a11bc8df0a9e10ec1fc863908e206542dc85190672151c2cb40338a461d9c338865f128614843a9400999ee00cc29d83c911fe00246b880d70c9a00646998ce1169e187c60c86b5078e051c40b876b18422f7c4e589d111be12a42a78a0b09e225f45b0869118b6052442e85f319d619ec10a8cff0e5234f417285210866294448d41f58c3e30641e38147102e30844e5847d0b9e188a019c009003234cc67080d7141630b467b8c19169e051c6108c371ae2187c35a83c7102e1dac5ef89cb09e225f45b086910c5a316c0a482d910ba17cc33d82150ab1002606b80190952272c4e8800913a212a44e5846f07ad00261e488ff00120f5c413829b0a6a237c3ec854f05f2216429b808705c221ac437877910160ce459340198c3e30641e38147102e308406b8dcb1b66116c1b68a351b4e07d46a484f909fe30b461b831d18b60cec25480d706da07d418e845b09f2273423382ef08a213fc6a48a351b4e08dc6e58ce1058a3064616862d16c233dc30f83c7028e205c4e589cd184230dc5ef8bcd01d20d9c2f986b50ed621741ae868d0bbe155c33d87891286110c24e807317c600cc00c433b9ae21d3218ec23705de116c62c897d0c5e0e2c18e8a0d01ea0e6c2a2809308c507d647f836d08ea272c06b84a913a2023c0fa89d106da272c254846f07ad07d6237854f0f3a0bbc178845b139a14c430386e903d6283418e83b3070d07ae22089a2803f16646d98b711b8a1e245128abd089a007a06bc0d713aa0bbc22d84bc8243250c10f872681af274c61683c91b4e275411b82ef1a6a282c6e584a919c2187c60c86b5078e13fc1b6845108ce1d0c50e8c370ed60cec4d380eb0fda07ac19d87ed134e338430f8c190d6a0f1c3a18a1d0ed630b461b89d506da119c177845109fe12a44e6879b07b60f7411b845b1a6a153c298802b17c21a44377862310ba13d406b8d71085a048412f8c58824333842ce8ceb042a1ca43a8812083d7352421880eb09fe08dc17781f519c2187c60c86b5078e1d0c50e876b185a30dc2cc8db3039225f462d885d09ea07ac6b8842d06ee2df433941f583ea120c1c589e10e1231640f5443197c21a44377862310ba13d40228c5912fa18bc37f854487af27343038510808b1e14670894b042a250c02241eb99c22d3c30f8c190d6a0f1c3a18a1d0ed6316c42e84f50f0a30b461b8b61139a07f45e688390e3a052410a8943008b110c24e821f1aa20b6469e402b86da0d0c21384750766273430382f10dd2035c4af802b03ea013c0f5804506190cee670861f18321ad41e38743143a1dac6168c3716c2275427f89cd0792369c69a8a0b1b9612a44e58bdf0c5a1a44218885d09ea0cec6a4875503ea0f5c07a8c5903fa1a0a1ebc9d505de12a46e58a0b1a6a0f246d384ff185a30643a18c37139618b45a7861f078e28742188ce10d6a))) (q (q (ReplayFast.packedGroup 6 0x3164670861f13a21d8c5e685f70f5e0cd425a800d13962d3435e88a718b62174617831317b616646d3882f1ae20e1c38a831b186e005a098cb970fa60c6c18f80a7070d049e1e489d100361f64004898109520724189877d00de237c28d81270e9e0bbc07a813f0a9e04c41cd8bd50272209c5708489159e23fa093c00d08de0be439789cb04be18bc18d8894802f34cc27a801681b7042444840d98a42142c5a785690a42147460040bd92f21a82037c06f13a200243a78c8f01b101be4e680db003600244e88551024e272c05e83c902822e5c3ca84a9105e1df4037414193a200242a888b705f20ecc3ec88df0a36055c15c814082af03d44e083dd07b600bc53c8319071105064e686c113a21f644c08613101a0e0c44d8657022624745a041279302109c00680eb07920f744e08129139e23fc1ed819314f2123206dc00913a2036c3a78c8f01b1036e00480db139a13c409384f1001200344e780a101461742093c9cb0f4a2dcc05080a31905036e2a984f0819730dc068408d893a013456d401b81b6275417781310036273c09f80f5040e0e6c046838b075e0e2405080a30ba102364f085cd0195006e4ea82ef01b604c400d813f01ea07241cd846f0c5e114c0a0401b801202343ce89d109ae27542a7877d146a036c17787190b32369c6d98dcb1a6a338430f8c59154a315c42b822f0c4a1b1c1548bcd101a1f3c2fb88a7079a316c42e84f500361f3c40687e505e21fe4405865708ea261c4c18953129e1a942dc81268037352400d800d0c4e13fc1d9846f02222f7c4e486a506b2256407487f9159e2c6c0b38235063e1b6c0c787e1094a085406f8803100a0ddc34086c906b635c445587fb069905061c580e6827310b41bf839301cd04c62278465088d039e3fb820d13c1032e1c98219168502364ea8a3501b60bbc4e584270012274407383dd026204fc0818661138223fc1ed81cf14f2135c065808d1392226c35284650d562b9a098c9cb01b6039c4ea8a3505de109c00489d1139e135c07589c111fe0446313846f13921a9444d40e78aa6153c49340db801227445a78ce11a6a27541778a351b4e13fc1468db30b32372c50589cd154a189c1d980db01ce323c6a481110aa2210c07a839b0262273455287a505de323c30383b3146a1af416684d70c5e1fe447f813908ea111c35282e70c7e0a1c09d413191fe0f741ed8a79091a120c04888a107160e4c23184470d4a04c2088c9cd0c9e187c616836f028e1ebc24d876b1ae213c44be8b6118b6141408840bd939e1e6405e413b846a037a09ccc7f164a04a2098c44f1136278421189c08223217410040e793aa0ecc4e88627146a00244e580db87ba109c4e682ef154a040c4e0812911fe0f6c27b8a790aa2210c24681ff11420c7c44d87f90bd61a9448984750f9e31fc370855b0d7d03661e982ef139603ac21383dd07ea04a41ed89cb084e03ac4e6898b154a14c453c81ff13e617fc06c8533022204ec2538a61077a23bc40a40d98a9e00b453040d7939e2ad40c440898b8e0ac409c404d89fe3152022c4ff0f11002600483d28067275444687328033352416c86e70c89005e6708cf70be61a5c369400993a6274406b88df0fb212a42a78a0b1b9633845a7861f18321ad41e38009134e03ac21380ab07920f7447f83db13820fd45e68da7081217dc61088170ed600646a482f90766005c00c8ce1169e187c60c86b5078e035c254800901562f342fb88170ed603ac21383f508120f246d387ed1416372c2cc8db301b6274406b8009084e0f2447f802b00320be422883b31a9233845a7861f18321ad41e384a901562f342fb88170ed6308407583f50812369c1ed87ed07ba269c5058dcb006634cc5b0883904de188c42e84f5011231ac06c8c2d047e039c0a08c59008a26945df8b2b009903665058b6101ae12a400480ab169e372c3f688ff01d6109c1fa83c91b4e00646a482f913a200ac0198d33011218f460c8bcd0bee308430f83c7102e269c41c862319c233ac43286b50ed6217427a859b042a114420480d918b225f41078b17047a1c246308abb1286110c24e821f1aa234f42908cf719fd036e6b884f112fa2d8441c8c5b0e7a21746758865122e166c55e849d15b616845b280db19ee11b200bc9cd185e225c29d823f01ce0ff42378141186e217462c8d33002e21645a584f516de064c675822510ca217c5b0883909a610bc4b58a2d0b4234f415b8cf70f1e35445f184930939036e17c845108b60db427c842d08ce30b43a840d996c22d3c60c8c6b17c2338430f86b5078e17dc40b876b184220e4311885d09ea09bc6a4804503be19c46458c810c8902266708b4f0c3e306435a83c701562f342fb88170ed630844d388390c46217427a8a0b16c209bc4e8853508a2102421386070356022449c896107c624d423a8446811308dc3c28cf70be602241d98c5912fa083c3178b1702620e8406d84ec81131a5c39e8045128633ac2f7844319fe30b424e823f0a26087a019c4a901ae274429a8009084e0f2447f802b00320be422883b31a9233845a7861f18321ad41e380ab179a17dc40b876b184203ac1fa84091b4e1fb44d38a0b1b96116c1b684f9063a13fc23a8467185a316c5b08839186e217434d873d19d6219448b80890f0a250c221849d006633844e881ab02ae) (ReplayFast.packedGroup 6 0x2f840748c1d0031022600f89d713aa13fc69a861f18321ad4670800902ee316425a801b139e05c461689cd1a920f1c04489cb17be051c0fe8c21102e21546e58bcd004a30dc42e821501d233ac27a83bb19ee33fc0a08d3d1aa21fac09083c880b301642ef4089803e275c4ea84ff1a6a187c60c86b519c200240bb8c59096a05c46168d49078e274c28483c91b96022400f89d7001227544e98177139e006c1e48dcb0a1233dc27f8d350c3e306435a8ce118b212d40b88c2d139a35241e381fd17c21384610881710aa30dc42e85f309ea1a5c3c281211aa234f405482d881132f3401285f719d6308440b885510ca1c8461b885d0cf60eec0908d511a7a016416c401b8272007c5a7861f18320f1c00d800902e6275c0bb808902e227343cc89d307660be440a8539179a17dc40b8855004a338435a8c59096a217467588650cf630b46108c3719ee33fc2848d71107205042c98c5913ae16646d983c91b4e372c36941398a12187c60c83c7003600240b989d702ee02240b889cd0f32274c00f83b305f2205429c8bcd0bee205c42a802519c233ac4328c59185a308461b86b5096a217433d8d7100b2275427f8d350b3236cc6e5847280b32d3c5b08a0b0e39006e02c8c191396187c5f084e1184200244eb8171185a30dc6708cf7078e205c42a85f30d6a1dac42e89d302ee31644e685090b3236cc0448d71003e02ac0548bcd004a0b644d383c919d619ec2d086e71b4e166c56d83f1157a006a02cc05913a502a65f089cb0ddd01666e589d5003e0ff461689d7169e187c60c86b519c2016462c84b514162d8427f8d350a1216646d98d711a920f1c00489cb17c203ec3778c21102e215461b885d0b3a13d410a83771b4e1902044c009139e05dc4eb401f93a204e400f808907ae00240b889d6811300240b9801f0272275c0b8817d13a2022445f88b5115e05c44e681770aba05cc3cd8531088a196436184e3153902264e989cb13ae17440278321084e03ac4e089d3139a262c2ae89d111ae111412680a9076615b427681ad0112274200fc00902e6275c0b888b3003d050660c85210c860b62046c6010a3d007e4e989d70012187c60c86b519c2050462c84b513962f8427083c7102e215442e8171185a308461b813902ae33dc2f9808d13aa34cc05584f50d2e2f341e489a701d2369c60e82d91a7a35c43268c5515b600244eb8171185a27340a08c5919c21b9c3d68dcb003d023667089cb0c3e2f84270800913ae30641e3881710aa04e40a0817102ae33dc2f989cd0d6a316425a885d185a308461b8d710dde167416c8ceb0cf6164c022816901560f2469a8dcb1b4e34f455e808c82d32f341e489a70dce369c69f8abd009a2b6c6e5849c82af275c1e94141801205dc4eb41398012273c0bb89d68223342c6868845051e151c16f89e2801300244eb40dd97be272c67089d119ee1b9c5f1801d12aa197a03accf700e9032e6178b4f16c206a406540d9835230da03accff01b1005e0df81c1068d00261e489d30012005c254807501ba27441e9874f05de17ac47f893f16362bb4088846f005904463af875908de162a06ec00900ea17ac25489d1001a272c088893f01ba04e458d88fe822304444e9413985d2117457684f908ea273435e879904b504466b88ce1169e187c00484a9001a051c3d7833500ea272c4aa8bdf13a21df43358bcd01d230a450e876b1a9217ac4d48da70a4623fc27883d312fa36cc60f8c5b127e2d2c42e882519d6275469a8dcb0e4213fc25140dd93aa0c4c44a4075879201d44e940d189ae0f1203ac4a913a2002403a80170a9e04e426b874f05de1c64237862715da23fc4e48111063e1fe4150894f150603444e5808f130e220c43f898301b90346213859080eb274c00484a9001a272c00b813905f227441e984bb0b3236cc0a083b30c4e352442d854f0efa27444ea8b97062622e44ce8dcb12fa338430f81470f5e0cd4453876b18b6217461789d11b4e275469980750a3613d46b88bd516c225cc2cb8c3706ee034410a414193a2002400b84a902720f4c0a082f910b5050600689cb0c0e0be42a7862708de2bb43be89d5172e146c3ec86651172182c5ea88ff04be08b444d831f0ff22f144ac8279046a24ca09cc9d3095200244e881410a9e0bbc1e9802d13a20024254801702820f4c00689cb09760ecc31382ef0a9e27343be84d706720c7c09c88bf11720df450482e282731fe44e6800d1396181c12f8387178a042409488ff08522a6c4998475050e0b9c223402d939a262c35e877d0f36323c4e580eb005a109c1dc812912ba04e20a0c9cd001212a43be801713a227543a78b970a36237c4c087d9001a22e4305825f1396153c5e286070cca2f54084822d063e1fe40948429012902f64ea8435017904e619c8c7e82632f340ee41279316181c3cc852881b703d406d41219b4e048200bc01713a501be6a484ff07a9006e5b8845f0a1d005e00b806f08de0bb200bc9d100361f640048981024e12a43be88df0a36005c2a78bd50262002400d851b13a2237c254877d0a9e2f543bf8313105620a417f84910552140436187a1186904c65708489159e23fa00bc3d31b9636cc4e8801b0fb200244c0812709520c4c3be806f11be146c006846f07660be44e584471726153c47f84bb09962d3456786c70262)) (q (ReplayFast.packedGroup 6 0x11bc228820d01f20bdc13d8cf7044e05b455e842115b6250c1d689a51aa2059c0ff8c0a812b0f741ed88ff1b4e002420589d3038a053c58a89d503ea1c8c17c83b3102a146c3be866513022f5429f87f901fe013c671885d0142181c0698bc50bb208d43eb8095021502860e2800905f2274c1d98815162a27540278ce301420a840fa87230efa146c5ea853f0ff229d45058bcd029e13c44be8d331ae235244e680cb02e212f42378215034206940cd816d08262af407c86351096108417b837b01062b6c14286d7038e250c15580cf08e22aac2cb41c593a613c44e78ac68017002c0d4c1a9106d05460a88836834711e45b8845f0345028600480a113a607ba051c391054e1c92050c0a10a9e272c05187810c4a274c12f879d0cd9028e5a7861f028e1ebc19a8bdf139602840048d711a922f3407489d30ca22c5412f8d3318b20f4c1e48db31b4e2d842cc8a0b02d2316c22580a3183204040c68207032a35c417c8bcd0012274c3288b151a66028412f8c590792369c1ed83dd16c2282c4e5879d0146081c5a7861f028e1ebc0b4833518b6112c5ef80e90202063460c83d311fe07d41cb838d13aa0ecc2a7846f02e22164228820d01f2206c42582f70e221c4c382808303aa03bc142834b127e1fe42ec85170a9106566168059032a21040b68abd0f46064c4858301033a2dc456d8943075a26945df867103890836004865108162f346a48b4f07ea0e6c211804513c2077410d8195108205b455e842115b615044a14207969e187c0a387af02d20cd462d844b17be03a44e58101031a30646a489cd185e186429d8195108205b455e842115b6250c1d689a5177e07166a881670389028e00483c903ea0e9c58a89d504be272c2a7877d10ae08bc28d88a113022f6c5ea87f90fa21b7c49840a1939e274c27880a101461742100c24512b6228c2ce41ff859e30420b5cd4909fe274c328816a8237250c1d68d5d1abe26946a8889f160a046c60541fd8e820d220fac2f90be9042e4ea8981021507b64ea8981171e122a0f2c5b30d25077e490858c83ab16d447941cf8c22295c1f941a3833a068c25041cb84761e7433c41b1836227520e2c12d181501d655a807481132754099814b07662f1c04441c1981e27520d8c7d7113223da080cc19020104b621b81dd19da0efa088c12d0a160442097c12f029a150a0d6c3a304461b8a0d4c61f09c2051a0a8c87d02a207920d1cdc5060506766e2871e832b33b443241939b960caa0c4c783077505b627a83ba82d7093c3c24169835228720abcc29143905262908d3e82832f9c4e9410182020522093c6bd024d04ee2da840e8057284401541398792275a094c41f0db104863c0866a823f1a6c0f6410180321cc207dc61d139d03760f1847f018206c2068c827133902a64ea8981176102364ea88d1104e15745ea8bb4811319544ea4075811a0c3a039c1a3033a299a032c9d5130220bc496405f8202017a027c00911be1312022cbf317ea2f3c304402d89ba0192015c4ef0d4d007e261878a803303ec0a3400993a60022006c0eb139604243be854f178900264eb800d13a2007c00c802b0efa146c46f80090a9e2f540b883d3139a034c2448ae5061200b2006c00913ae05c4670800913ae274400f80190056013c17c854f116e0094675851b11be1df45ea83d31b660ecc1c38dcb1ae2187c00681470f5e0cd40228c59096a272c6a489cd09361e645e28c5b02da042442e886509fa0f2448b8da701a6165c18f837702521c8401783191a65013e00489d702e2274400f87d900322604004851b0056011400689cb13ae1df40b9855d0cce237c5ea8665139a014430380d30c62054c57287d3063e09e44e888bf0396256409d4045801205dc4eb402b939e00240bb89d6803f007c4e789d513ae153c1e982ef0056006400489d102e200b2015c01f18b2338430f8019139e00340a387af066a12d44e58dcb0efa275c69a89d5001205cc38a854f0fbe28740128c5b0792217410a8da709ea006c0228443005600244eb801f02e600644e7800d13961df42a787df004a338469a8c590c3e051c3d78715143a316c10a89d5066a12d442e84f5008a1c6c1e489d10c4e2f3442b82e909fe372c1e9801919c2187c00681470f5e1c5450e8c5b042a00245b08d490242354469e83b3117e22e4458804f19c233ac00c800d139618c4319879d0a9e2f7c4e88a09109a058440687c7050e034403a87930cde30aa027c171139900ae6b883d315b6127200fc9d702ee002200dcd4909fe250a00cc01b0112187c60c83c70012275c0b889cd02ee273c00f8509058a2f342fb881710aa00946708ceb10ca316400c89cb185a308461b8cf719fe2f7c07481410b42372c4e986b5096a217433d859b1a920f246d38443093a01cc00c8089003600244eb8171139a05dc4e782c5179a274c62c8c2d1832016406e401993a60ecc4eb8009011205dc4e7801b13a214d40be817301d6109c1e489c111fe1744015804f146619fc1438113003202a44cd88b1117e139c411881f05ae06542db86870e3502a600d80890012275c0bb8171139a05cc08f84b08033274c4eb8009011205dc4e7801b003e05c44e685091b960f246d389a70c3e30641e382c5179a17dc40b8855004a338435a8c59096a217467588650cf6166c6168c21186e) (ReplayFast.packedGroup 6 0x25449a889317162504050822b1832040460081d3044e04b400d8c0b01d1000e01480dd045601dc00180270ff2127c1de88e6801b272c04a801f001a12a4312870f0aa21e944688a51007e272c31280090f4a181c00e87e30ba21adc12580df11fe0ca400b403f8c2e14e436688ff139618944e988d10aa229443d28607076622fc45c854d00ea1f4408a86c913660a1c34e40178fc201d2006c2f90012102c5e68b4f14162d8400c861f0f5e005c24d8c2d003e272c3d2815d012a15442cc8da71a9223fc1ed83d31b66274c32884a9035600fc62c8c5b089633dc1f0800d085208d418880510652306413080590ade30441ef818900be34cc22d8323035a01c400d847508ce283422181e30f4628cc0c9805312162714180819d16e201bc0a483b318da0b2429a837d050e0a1409e81131162035a006cb4f14162d8400c861f0f5e005c24d803f18b2316c0ae844b003e12a41f08cf7001223fc1e989d30ca236cc2058bcd185a272c3d286070b32369c6a4800d012a007c4e58607002e23fc1e989d3001212a401f86b7169e282c5b080190c3e1ebc24d8c5918b6057422583e119ee19446d98bcd185a2f7c2cc8da71a9200bc21180230646099c23a8b07126a2e2c05081d318023064130812d028215bc1ef8189029203ba006c3f5021200340ba85831832098402980590ade28cc60882d307be06245b6894308861e8c0c9890b060206745b8821f1aa20ecc605867f1a660a1c144405f979a2f7c4e58d49181635441e184430f46064c4858301033a2dc410f85fb1aba357c4d2867101fd008e5a78a0b16c2006430f87af0936316c0ae844b012a0f8467b8bcd185a2f7c4e585991b4e35240048d33004630641308059044e1044608816d181635441e184430f46064c4858301033a2dc410f85fb1aba19c45df87ab074a050201fc4510012005c4e981c911da2d6c07a8009081618bc05180a50de5008e03284bb0d820c3a00bc2f9002d007607c800903921f8c46084ae802f02544688551002e2944237801f1396181c42c88ff0b0a26cc25488210e1e189426a87f9063e281c5368a5f09ba18843e883570e0a1c2c02f401785f2007c04a88d107fa274c1e984a908de11442238455002e0f741ed88ff10b2272c0d587a50aa20ecc00e810901f2212c17b8083069603644b080230f4a154450d81d511621c4458f402380462614389871701b6266445881fa80470a1449f87f9007e22ac473401d812a007c1fe89d3076635245a7861f14162d8400c87af179a05a446883d30012102c254846f08a2111c22a801718b2316c0ae844b07c234cc67b8bdf0d22272c42c88ff00460404113816d0ca2181c6d383f50852108c00e89cb0c0e1adc237809511a21e942a8800902ea286c0ea86990c6222ac45880850e2e1c4403987db109e0b2c49a85d306d6296a00ec09b010602042e8803b0de6056c4a184430842087c6a88c0b18220b3c12c801d02ce011413d8b8081b3272c3d2860702ea026e1a58347050e224c1f2870d0e2e145c2d98548802f23fc04a89cb035600242a881c901ea1f8c4768239037e2d6c1cd80e706820ec400b8287057e11ec263893d127e32ac2e885d902dd00fe0e081b1063d007e00f80090e76274a00fcd49169e282c5b080190c3e042c62c83cd0f5e05e462d8bdf0d22272c04a809b12ce06344e683fd1a66273c2a8879d13aa33dc113816d1b4e00244e986510cc6007c60c896b1822302c6a883c308861e0414b899b133223443808625076e11bc20582f910b2108447f8a5f043e09ac3ec803f16d9007e4ea88d1003e0194264409b939a045c5a78a0b16c2006430f810b18b20f343d7817918b6273429d8c2f179a03645a5818d17be1a444e58da7012a352400489d319ee19441fe8d33044e05b40118c190c320d7c60884431816354404d8420822f0ff44ea409b843e17ec4d28bbf0f56059c0a0402387fa2344004840b139e272c3ce855108de026c332898100ca134c01180f1021203e41bd82f50dbe0aa447f8447090213740d281a10bb212143568116804701944c0851b0aa223444e78665139612ec3be800908160fd4214802311fe20c40a983570fba1c0c36f85ba8217273407a89d300122d6c211839b039203d400482f9082218bc228838d01cd03fe3d5889f160a0502077c04d01d301bc0d140a1927e272c2a887a51682176418f8a1b09b623c424a81970d5e21ec29e40958012274c0f789cb012a198c0e287810c4a2f7c00581a9028e00244e9814f0a1236cc58a89d503ea1c8c278897d1a660be41d988150ca235c4505870f0f3a29443ef84fd021e369c3fc88ff0d22055c62d844b01d2181c5e28cf707c2028461684bd0e26117407782850fcd03a64e58663028e2f7c0d4869102ae002c62d844b1b4e282c4e68c2f031e12f40c6845d0b0a297c4d987d1090a33dc26e84c901432f7c4e58d49169e2d843488101044e05b455e87a30326242c180819d16e22b6c4a183ad0d1e092204ac3c914162f7c5a78bcd01d2002c0d489cb0a1236cc4e984f112fa002458a8d330ca235c46a48da70b322d840b48c5b0896025460c82070e7a06340ca8b4f17be06a45e68a0b05f200244e983b303ea2c541ed83dd16c205a400584f112fa316c22580e91396025439e818d1ae219446d38d3318320e342e48d4902e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1cec4e586250bda154400188ef1332266c3ce813d05e21df41e9840b003e1f8c47f81cf0496245432b806312ee1bf4135827f06c618aa00fc62509760dec36388bf0006153440685c1122a0c7c36a801e80ef27544c089d700060c7c24488890fae0c24141406f8f660ff44e6406383ee000a02bcda7135201ba013c3c9004e273401189cf019a272c303805713aa260401f87d90f2a23343cc86bd036e12ec2b98063061e0d5c0b088c70df61bc4498891d0c29018e4e78567139627343cc86bd0c66130421582730ff21bdc3768b1b1246185202bc9d305d20f6c1ee81f2805300a427440278792008c4e780cd007e272c4e9807700fa009c02b89d305d20f6c1ee81f280af11bc4c087d9139e018c36386c50ace1e7417c83b311fe021c5678057133622c445c88a50dba04f4412405793021f6446689cf00c615cc2b3879d045e0d5c46288a500ae23c404b40278d8a1b1c2b98567119a172c3ad899b11de009c413806313961e742b6813d0eda13742428263054a2b8436d882511fd01f61fe89d480ef043c01f8023139e03344e589d300fa12ec04087950ae611bc4c087d900c623343ce85670766003c17c88ff07b6021c16d888f09060e74041899b116222e402b87b512d204f403b82730c6a18cc426839b026e05842118094812f029c1878161063e0a1c4c784db068e227404283ed0b5d0256151898e810726043ec8087139e12ec3ca857300c623342b3879d045e1dd436185d706ae02a446488c50dea23c43cf408185d2274c1ed83dd03e501f64ea82e913a60f6c1ee81f280ef1be437a8b1a80e71e742b184dd110622043a5880a809b01340394075897615b2039c7ad00bf110c02f4071930607f202fc7a3043e017a037c7a300bf2dc40c9819d0602242a01fc9d113ae274c1ed83dd05b500ae67b8776804b30440ef8be51815008e4e98a3d13aa008c4eb89810f0e00aa011c9d313ae152c58e89d1147a0f243ca89d50f0e260404f82f909060e9c1ce805f01ea008c4e5821704060e6c1d98607004a12ec03181ab0ace12e447f808700de274c51e89d70792027c17c8483071e0e7458e854b01ea0e6c10b83b300be008c2378183027e039c104803f0e5e06fc072834c80df1ce409b8429084610ac1ab8161014e0ad4143831f0546136c0cf82ba804b274c51e89d513ae0f2404f82f909060e9c58e89d10a96017c07a80231396085c1018607065a26f401280970642276c03788b5115622ec1ab8137108e01f4214841c80df274c51e89d7163a2e5c4e8405f813e008c4e589cd00be275c0c1821701ea0824118823913a60f241cd84bb00de274451e89d50a960ecc17c846f11fe1e5401f8b210e5e0394502834b050e020c0898cba807f2754091898113a2272c25d84610ace209c4668027007e15cc4268137098210a438184fa80df275c58e89d280bf275c3b4810d139a275c17d85d080b314b42b64055939618943ce83b709761fe44d9813507961212028c0c90e8900fe2b6833109760f6c20a403b89760df43e0402b879223fc567402991d204f2013c981119a1f643a34025939a008c4e580f5042e143410181731011008e2c789d6803b31544a283c28033275c00189d5003a209c46889cb0aa200240bb80030fc6006c00c89d50a36000c00482d111fe07b200ec01d13ad007e2fe893f0d3e2aaa00ec9cb13a627544c081770012146c0018ac716b6072c1e788ff0252153c17884890766073200dc20f01ea22b200cc23b05e1005e4ea80030bb2141c244802a8007000c4eb400d8efa2baa001c3c90012000c4e9873a800702540018177139e15740b88c2d139a3164004817d02e616646d389cb17be051c3cc81a90016126c29c8c5b179a0094225840b031a274c67b865107a615bc6d983db0ba2212c01d81191832005c0018171139a272c303817302ee273c4e9843d087e05f404a855d0f3214e400483db062200bc00683150696021431b898917be06a40a3849b0016316462d844b004a063467b856f02d6174401d840b1096046460c842911fe0f4c6d98651179a30b42cc8da700b2075460883df0036110c3d1819312160c040ce8b7100de05241d98c6d06a214d414384df08f623a4307401793aa34d40b582270036110c3d1819312160c040ce8b7100de302c02c8c10801b000c04a8177139e15740b989cb02e227343cc8539001205f42e883db13a60c44211832107a636cc3288c590045000e004800313a61cea001cb4f0c3e282c5b0801902ba1ebc04a801f0b32369c00489cb17be181c3d28691001a275469a845b05d2000c33189d319ee055c32888ff07b60f741e98db307fa111c6168475002e00245b189d2802f273c62c87b301f6259c31283ab18b630642b78227076e112c08f876f02d6006c22187a30326242c180819d16e201bc6058055117226ac608854d19c62da403a87c71461000e00689d509fe0ba422d8d35003e272c5a7861f14162d8400c815d0f5e02546a48009179a102c0d6816913a623fc1ed83d319ee0ff4223847508ce005c4e589d508b600240d6840b0f4a181c2a880f5041e1f8c49a8893171625040508002802f316462d844b07c20dc400b8429046a0c440288071064a283419783330da1005e5a7861f14162d8400c87af02d2316c1fe8c2d1b6600243288bdf0d22272c30385991b4e) (ReplayFast.packedGroup 6 0xbe4018801f001200344e9842316b500c64e9800907fe00c420c83f4803f00c400680090076274c026801f008e082c1098af90af1011e0bb820904622be42bc8048803f000c4e6898b008e272c459804d13a600ec018800d02ee00241e9801f15f2024413687e2803f0dfc1c4801f075e084c299404d801a1aea024c9e1080e24ba023c00903de274a01dc00d02ee1142019c72b088d00c600680f4805b024c07180ed13c1005e0458b788017005c005402b874e0e544ea89d10fb20d92012c107009100862028380803b1164061401993aa0e540104017804603344e7400d8a120be45a78a0b001a272c0058b6118b22f7c3488101139e016c30f8c19078e051c40b8c5b03e20f8467b800913a619446d98599000600ac32680191a66089c0c5802d18b22d3c30f800b18320f1c0068147102e316c50589cb16c22f7c348810119ee0064699822703e20f84001802b0c9a062c00489d30ca2273c29d81391b4e00746b88abd08422b6c62a8025181612f40fa8b69135623fc22e83a70c5a338c61787d9131600cc047801715ee04c2016c9cd185a22cc297898b0c5a1b2c1e48da7003e35c455e87a30326242c180819d16e22b6c62a802518162da433e89ab0a4625b467180631922133c47d88010891007e00189cd131614bc459854f00b623bc00f802d0ff220343598ab4803b002c29d8c59169e187c60c83c7028e205c62d8a0b13962d845ef8691020233dc699822703e20f84001864d0316273c2a7805b13a636cc477801f0ff200745b4862d185e262c13486070a6204bc2cf802d15ee07745e68275096617643c087df0bd21c14310401d8006209c4688da71a66193467b8599004a007402f87ad18da12f43ec846106fa11742df8bb501ee2d5a00cc9cf001a274c4e5800900322c52015c00d13a600244ea89cf13962c5400cc54f00b6000c477801f0ff2006402d800b0a9e007c3fc800311de116c004841102e213341a9846911fe0f6c4058063050e0cfc094847f06220b241ba837902f612b200cc9cd0a5e262c303802d0ee6203435940178e1e0b72006c0090e76274a005c9d313ae002c4e78ac7079d002e2a7800d0012275c0f7801908160f4c00689d5130200ac25d851b0efa002c001805b14fa08bc47f823505fe2e3c4448016801b003458a80088057272c00481ee801b002439d89cb0016003400c855d00ca08bc5ed400d80560024205855d0efa002c4eb800307a60ff44e689f50a5e181c4c58b670d7a1e6400686eb11fe08d43f287068057002439d89ca8017275c00589cf158e0f3a005c54f0016275c004873b139600ac01889d50efa14542058981097627540a5812b0266000c2d980170eda0bfa018c0030012153c57a83bd03c900ae026800b0256052c00181330012275c39d89cb024e2734535877d0056209c0bf8515008e223420583c9007612ec5a3826b0fa20abc187831b0642061c2e8402b80121cec001800b0256052c09989cb024e27341fe89d4803f000c3ce87368017007c004873b0032273c4e5805b003e00244eb873b003231640a38bdf13aa273c02780d3028a316c4e58955000601346b8800b0e9e338c25a83d30ca200ac6d9864d1a662d84348818f042a062c1e48c59169e051c5ef89cf01a6051462d8215141630bc4e58955000600c40a68da7157a015c56d801d03be0f6447f80551799016e001854f0c8d013e00f804d076601da026c9d51302000c3a7800913ae1cec00c89cf0efa272c1e9851b081629ac468882706161b3c4cc899b011a1ac45ea85bd05d60a4444585fd05661aa416a8aab0e7e02f44b081ed12060d1200fc009003e2c5201dc51b0efa23445ea89810006013c4a880c6803f00244eb873b07a6272c0018551191e01f400489d70e76272c00188ef0aa20f4c3be899913361e74178813d0792007c2a8800913ae1cec4e5800311de26644cd879d027a0bc41e9840b02121d943ad88ff046a0fd42b087dd025232e43f2831f00c61a043e589830be2236c32b886d00ea16e200fc01f0a36011c1858123130223fc03781e905aa32445c78acf12c2214403885b8803f00244eb873b1396000c2a8879d05e2323c47783d3081605c400f86bb0ec21f8c01d88ff19722e3c32e80cf063e018c002847503a227bc2b584c700a617c200fc00913ae1cec4e58003191e34d45058b61169e2f7c0d4801f179a05a41e48da70b3215443ce82f10efa0f4c6d981470816187c62c868b06f60f3462d80cb185e1b1c0c6806f19c6197410a81910316016c4aa8cf707b20094636804c80b7154400489d70e76272c001837b0d8e23fc03984bb0f3a0bc44cd899907a60c7c031898300b622fc2e0407393ae002439d89cb00060f2425d855111de26644cd879d027a0bc41e980730ec21f8c2b088ff171e195c18f80630f9611d4351830e80e700244eb873b1396000c647817107921544477899913361e7409e82f106f623fc32b80810bd60c7c3e580730551020600489d70e76272c0018c8f0792245422e84f880fb273c0c187e3003623fc5c7823b05e2018c23a818480eb0a54243406f80060df403a405b93961e74001876d09ba16e414c8484803f275c1e4800913ae1cec4e58625000615443ce82f107a6007c329848500a601bc5ad86bb07ee131c47f805b00c501be004873b00de272a00fc00913ae)) (q (ReplayFast.packedGroup 6 0x2640338085004a03ac4e888cd000a276445782ad13a6109c4e0400593a223fc0058043009e0bec4e689d70f36159c019809900ce021400e8329004a000c0758005117e22bc2ba84b913a615c414e8427048220b44e08c40800b010c0278033013201544eb80430016013c019809900ce021417d803502fa114400e806d004a08841ce800508ba111c26c81af08ce031458c80170156274a00bc9d101d6005c4e0842713a5005e23a88ff00361bcc30683e908020fac3fc803b005a008c3dd86e8800b010c1ce8373004a274447f800b000a013c17d89d70066026401a817d08a201a400e804d0f0e005c01f804d13a223fc012800b0086275c027801d002e233417d89cd0f36159c019809900ce021401a817d08a201b43c3822101d611d421c846709b206bc58c80c516aa1204488840d007624fc3fc87ed0de61ba44b4802d0c92109445581a6807f00fc0a18b190f8a106c1da812501a900fe47f822101d6015c075840d138200fc434802e80af006c42f40558906274a027c9d70086274c49285d0809b275c01980430082013404e85d0809b010c01983950906274a020c39513ae026403387ef067a0e22012c9d5008601e44eb839500420d54019845b095601040608317004a27bc1978043004a275c4ee80990ba101064ea89d700860104021800b13aa116c03c8369072a008419789dd013a0122020c9ef13be1fca012c09d004900fe11080eb0baa09f201cc09d006e088403c80b680670be44eb4005807e27344eb80051162013402788bf118622a4075804307a6167c48f80b50f3615fc02980330b66010c2bf89d701d60f4c4c5813b038617fc1fa88ff08522a6a019c01900aa002c4ea80bf072a01e41108041007200cc44780b680ab09ac34488ff138210a4638404f860a0f72026c03f139a010c07e87f280930044624400593ae000c01f89cd0086001445588bb106a167c05a879b0b0209c43618155156900162b3804908c2274c021803f13ae23bc492804d0ffe1a54002404d918a23344ea807905de116c4f7833713fd01264eb804313a2274c1ed83dd05b500fe01f817113ad00fe4e9803f0086274c4928048807f275c22e856711de109c021892501d60f2422d89d5104e1e1c055804d007e16241ee89c1119a00f418283f511fe17441f1809900ce1fe40428159070a16b2026c42701d603144e0890c8093002c11089d70ba2011e4eb806d060e026403381af0376111a006c0030019010e4eb8003001900f622e845b103a08a415a403393aa0bcc05c4023939a181c3d285250dc900864ea845b05d20c9a008c011002a275c2e8401f9a6627544a186710235006e021804102c5005e4ab88cd0fb2135401888b512d100264e581ab0ace27443ec84dd0ac618cc21587ff090a16bc45588e912c20d9413181bc800b27344c584990ee5000e4e980051396000c17c8a3d002d001600285b5000605dc04f801b09b600242d482f9187e2c742418035147a0994457839d13aa0a7c1568451081a03d42a2839b07ea20f408289908013153c2f04005800a272c00482f9002f27540018211013e05dc58b823d0466040c10289d3015600d4241839d08a2173458c883c8013000c51e89d2800b000c04f800505de27741d989d2800b00cc17c8009000627543c38023042205dc07a801f0bc2153c04f801b11fe0f6c1ee800500660be40018023042205dc00480f5003e027c2a2845d088e005c303846f1399005e22e83d311fe27543c385e10a9e006c5e98017127a1fe42ec80f30a2e13944e984bd13760d8445586b8802f11d449a84290042274a002cbd3009a0c340368067010a012418f800517761204023840d018a00f408e81b3002e1fd2024c5b312d20124272404d93aa17844ed803700a6011c18f85db12d201261de88ab1339011e5dd8481081a0ea2019c2f90012000c4ea8787004608440bb80f5003e027c2a2813307a624fc2fe88ff07b60f74019845d088e11d454d89d308520082019c5fd127e000c011821102ee03d400f809f0a8a178400d88dd1222103406282530752057c51580ad01662744186808712a6019c0c08085139a1b944c2898903f60ef41c4402187360fd44e08409122603141e08a970af200b200fc021015a25ba00dc23b0f3a125a004c003013e00244ea80f50bc215142a7804705f2006c00f8049006615ec2728847010a019c4a68ae88093002400f80030bc20c7c09089d1163a274a023c00305f226ec4e9403393aa234417c87f902ee00cc023800280671714140827908ba00ca023c8b5053e2c744e9403b83ae07ac4e6401f93aa145c001809f05f2006c00f89d313760ecc58e838913a20a7c45a82c2803f0be42d9800302ee274c4dd855109ca03cc223401b93a60be400189bb163a22bc14f4009800628f44e940038012000c02389cb003e275401d804911fe05dc1a9801b07a61f8c11d8b8f00c6016c1788553079d01262d9852703ca13442a983fa803f274c0048ac70b460f7447f800313a6002400f812916b5007e47f801f000601ac02389d3139600241e983cf0fc6016c02484890ff20c7c0318a870fae11d44c58603139a013441588f705f22162026c54f061e1124190876d0aee0c142be88590c15012604483b301a1011e4e9800903dd00ee001872d001100c64e88957121a0a4c2f481b4803f) (ReplayFast.packedGroup 5 0xf240078b5301e2042400289cb00261e640218003163e05cc36586cd002a11d43f8844711fe0f6c4ea845d111e06ac4e98787130a120c16d87bd13a215d400e89d1010e272c0d589d50f32158c26e8009115616bc24289530b0e23da00ec0d706ae029c08988c9007a00ac49589530c35005600780f90086006400780f90ba20f2402180051396004c4e983b30c0e00744ea8787001e042400187990ace19b4374825d03562c7c36686cb16a603c400a809905b6120c4e887bd0aea23fc1f780230ac61adc26e897f001222ac4748961090a254c0de82570abe278a011c9cb0c0e035c00d80a702260a1c13b869d00a6095c2d78ac51785006617d85d0801f0be402189d30046274c1d982f9008600744ea800f0732120c04c809d0ba1003e0218027000a272c007801313a6181c17c83db07ba223c01a8483073a0e6c00c8475087a10e423186e9015e087200cc0051396274c02183c907360be41ee83db111e120c1ce878703e623fc00981ab0c0e0ecc2b387990006006402180270006316460c800517be100c5b0887d102e316c4e58cf719c217cc0078c2d11d6274c17c83dd07b607cc699869707921e1c2848599111e120c6d388ff119a004c0d58db303e20f8430383b30ace1e64110803700960f9c4ed88ab11de22bc4748d4902da0094206802b033211744bd8b6d180a111c4a1805f169605cc6a889ab053a0444605402580a623bc1fa8429057e01fc02e8a3b005e159418b401998921744223832908ba021c00c845d0ace103446e8b6f002e17642d5401987ea10a421186b7003222c4455801701ae0ad44a980950225006600185670032117446681ab13a6181c1d982f90f32276400d88b9133200f415a80df054611da011c9d10732120c04c809d0ba1007617c855500820274574401b81ae20bc4624019917e1ff406b4017915622bc015400f800a272c4e9856705f2004c3cc8043004e11bc17d83c9002e21643c3800f00860bec17c8399090602742e8400f93a22334266800f11fe0f6c2e881ab111e00dc1f389db090622ac4578053073e25a4018802b04aa16bc1d48953057a2442009c043139a0bec17c89d3003200144e5801313a60ecc4e68043004e11bc0b883c905f20bec11084cd088e003c4ea88ff07b6174422e84550f0e2334043888f05b6012c4ed839b0906014c2f888ab11de22bc478853700f600ac2e989c112a6140c21182a2803327441cc8483013a174200bc2f913aa006405f80bb03e5004e02189cd01f20bec2e8400b82e208841ca845b0072011c2e8400593ae010c0278013002a001416d89d2800b010c02782fb139a275c3cd85670066))) (q (q (ReplayFast.packedGroup 4 0x18cc31883db07ba223c1e985991b66316443e81511832205c62d81f1010a0be41d981f305b600d424180671a662744670839d0ba2058402c885d009633dc1438d49069e17cc1a380e108ea10f421c80f308de119c23180450c2a0184616875103ce091410082b70cee077c145801f02da35440608bc100bd00461ed83dd111e06e429589cd05f207cc16d848308de274442c865a801f00144e5879d0006159c33488b10cea0f6c02183dd111e002404282f900ce212c2e889db00a616042d4400b93ae0024042804300ce1742000c00b000a272c3ce800903b622e445d82fd0086275c00180270f62123c2eb83570002275405f81f313a5002e00289cb0f3a002445d88ab05fa0214021817313ae009c00783310d96273409c89d300162754413878707b611bc00c83b3111e0d1c42c80f913b6090c15f89c0801f010c00481db13ae009c0b9800f0086002404289d705fa0c841ed83dd0ba2223c033400f861e0d5c00089d5072a02fc1b680790042223c1978554801708844eb845b0016011c1ed85a915d2212c4478c848013275c00780090022212c19488b1000a272c2b189d307a6203400986070f32159c2d280530b5627645a9804301e203e402488b9003207cc1d982db002a274423a8aed0af6207200ac2c10dd207e43fc40098ace) (ReplayFast.packedGroup 3 0x564e882f9001202141d9839b008627543c3839d0f7a003c0b98027044200040f0839f00f600c412a81af14721bcc02880b108c5004e2e185a9002620340b989cb0f3a159c4bd84bd088e273423a8ab50c0e06ac2ba801b0f8e0af43ad8b25090a2b144e082508027004c32d400b801e010c4e882f9076615544ea878709060e743de8009010a0764110800513961e742b3800108ba00f4161839f001621c419080f9006e276c029880d002622bc00b8255006227043798a3b0872108c0b2834a802715ec2d4401181f2012a007cda7001e00144e58043001200040138221021200445b08bdf0c4a2f3460980030736)) (q (ReplayFast.packedGroup 2 0x14c422b40018016003c02189d105f20ecc2aa89d509061ef4004808500ce00d40ec8003000a272c3ce85670002174419080f9006e276c008880d00a6004c00289cb05f2002404283b308d60e6c021839d13aa003c0b9879d0ace22bc47488f1002a25ec25e8447139a11d407984630c0e001c0de80291501) (ReplayFast.packedGroup 1 0x4eb89d30002152c00640018002273c00189d68003275c4e983c90086000404c809d0ba10006021800905f20ecc279800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a00000400000000000a000000004000808088004000020200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a00000400000000000a000000004000808088004000020200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00000400000000000a000000004000808088004000020200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 74, 87, 91, 99, 107, 122, 157, 159, 206, 229, 231, 234, 242] 0x404a00000400000000000a000000004000808088004000020200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)

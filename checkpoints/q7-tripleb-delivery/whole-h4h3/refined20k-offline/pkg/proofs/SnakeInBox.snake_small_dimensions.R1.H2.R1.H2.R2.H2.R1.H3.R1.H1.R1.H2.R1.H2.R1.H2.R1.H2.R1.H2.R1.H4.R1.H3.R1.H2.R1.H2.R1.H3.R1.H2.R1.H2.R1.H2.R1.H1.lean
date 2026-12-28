import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1696cb29a)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43584d) (leaf 0x123896))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f899) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722844c889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235462855)) (.fork (leaf 0x1ea1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1538f6)) (leaf 0x1822f45689d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0x10716f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1111a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d234464889)) (.fork (leaf 0xea19422825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x104a07) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 52 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1726dd2a0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae34c63857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x79072)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1887092ac)) (leaf 0x118a2f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0x121812))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x18624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14f86e)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21842c857) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744c821) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca35462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x181efc2a8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x112a23)) (.fork (leaf 0x1131a7) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14227c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043e841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1776e72a2)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14224447889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744d88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2b5)) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x122894))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16b6cf29c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xb215c2a819) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f821) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e2744d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc39837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x1da2b45288d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x154878)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a625449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466891)) (.fork (leaf 0x1021c43786d) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1518f2)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61742d84b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c456891) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18bf102ae)) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac3184b) (leaf 0xce595242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f636c6985b)) (.fork (leaf 0x19224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x16fed829e)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e821) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1111c5)) (.fork (leaf 0xe619431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10813d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d81b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b875) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1857032aa)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63746d89b)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x179eec2a4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224446889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a232462889)) (.fork (leaf 0xda1a432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x17a2744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1322240c809)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bd)) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x1b22644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1d439865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2dc59897) (leaf 0x167ec829a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 57 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14e86c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842f85d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023c460881)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17def42a6)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x10a16f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63b4758ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 53 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1736df2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xba16c2981b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce35c648c7)) (.fork (leaf 0x105163) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456891) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15787e)) (leaf 0x2023045e8a1)) (.fork (leaf 0x10815d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16eed629e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x184f022aa)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120890))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f63746d8d3)) (.fork (leaf 0x20220438861) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 54 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x152874)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416829) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431845) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2b9)) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da39452865)) (.fork (leaf 0x13225c4a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d439865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16c6d129c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21642b849) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e899) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e851) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1da2f45688d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x180efa2a8)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742a84d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1ce2dc53827) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 59 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x176ee62a2)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be35c6789f)) (.fork (leaf 0x10d18f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219431825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456831) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3184b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 63 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x150870)) (leaf 0x1822e45a899)) (.fork (leaf 0xc21642a849) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11218d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61cc32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43a869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15687c)) (leaf 0x1121bf)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x128820))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a432849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x18622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17aeee2a4)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16228448889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c234467851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d452825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d232462889)) (.fork (leaf 0xd219422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x63e)) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(finish h)⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1696cb594)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2444688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844f899) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f460881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17d6f32a6)) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d855) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c48851)) (.fork (leaf 0x108a0f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1171a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d459893) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 52 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 58 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x172ede2a0)) (leaf 0x1722d454839)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x188f0a2ac)) (leaf 0x2023045f8b9)) (.fork (leaf 0x10615d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18628c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14f8ee)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b849) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844e891) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15587a)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15229c52889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120810))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17e2844f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043c871) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1776e75cc)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a232463889)) (.fork (leaf 0xca18c22825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x17a2844e895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d459893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2b7)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da39462865)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(start h 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16bed029c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642b855) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c48821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea35462855)) (.fork (leaf 0xf21dc2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1548f8)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x16626c49883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0x1021c437869) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc758ab)) (.fork (leaf 0x14227c4d88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62dc59833) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1766e55c8)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c4f85f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219431845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18c7112ae)) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 56 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1706d929e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21642b819) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1181c5)) (.fork (leaf 0xe619431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x6604c)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x185703604)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a452889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63746d85b)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 60 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x202384688a1)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467891)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b232462889)) (.fork (leaf 0xea1a432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15222414809)) (.fork (leaf 0x1762d459893) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bf)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422644a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622b45588d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14e8ec)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10c147) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f891) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32462845)) (.fork (leaf 0x1021842f851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc39857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x17a2b45288d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e6f52a6)) (leaf 0x17a2d45683d)) (.fork (leaf 0xfa1742d84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16625449883) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x10c16f) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 53 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x173ee02a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b61742d853) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1578fe)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10c15d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3a472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f636c6989b)) (.fork (leaf 0x15224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xda19416825)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16f6d729e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21642b819) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744680d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1c5)) (.fork (leaf 0xd619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10213d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x5b036)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x184f02602)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x20220438841) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 60 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1528f4)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x14224446889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3983b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12222408809)) (.fork (leaf 0x16e2d459833) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bb)) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea39462865)) (.fork (leaf 0x1422644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1161ab) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3344684d)) (.fork (leaf 0xd618c2582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x107145) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x19623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2cc53897) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16ced229c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x124818))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e821) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1da2b44682d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1816fb2a8)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21742a81d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1111f7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b6334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be2844f897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043e871) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x176ee65ca)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xda19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17a2744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2b3)) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1762b45582b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x122814))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1508f0)) (leaf 0x1822e45a839)) (.fork (leaf 0xf21642a849) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11518d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x72064)) (.fork (leaf 0x1822c4568a9) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1568fc)) (leaf 0x1141bf)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be27c4d897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x14624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x153876)) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e234467891)) (.fork (leaf 0x10616f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x102a03) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d459833) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9da14acc130add0a4e2498568850322a406c8a9c84f7228c08e4135826a414213bc135209d09d65538aa5175909c634786be84a309445ca880f101509be344864c84d715f42b541958e6a0472062c163018a150c0ca4267972614cc11e4265937e2eb209ad049026a412a131c6e918721baa061c6930d7902f606180bd101509865cc824504a9086610c8b9284bf210c5ca425d816a033c08e425b8d7a30e435d42598172047212bc27b173108261048b9c84ab09dc5cc425385022e62125c56b1741092618f8319022d07ee19481fa848f0494397876b0e51090e09282510e961ca2120c28117f609ea11fc409080a046a11ec213172508ee40e87a710cd08e641e8845175908de4908c57124908d65d08c67163d081e4d98206845b0e941d38116841303c44ca8207936e04720fdc323022d07ae59a8b250add07a62c8856683cf22245548a7e83cb0e841cf811681e32e744c880f1132907861ca8393022d077e1b7837502350776836907c82cf059c74d41d982ce3a620eac1671d2d074e0b38e9483a3059c749413d827a36aa0e5c13d1b51072609e8da6838b04f46d241ad827a368a0a4c1491b39069e0a48d9a834b05246cc41a38292365a0d0c1491b29053e0a78d7e833f053c6be419d829e35ea0cdc14f1af106660a78d76832f002c6b7418f82aa34620c6c1551a2d062e0aa8d14830f05546894183828a33da0a5c14b19cd05f60a58ce4829b053466c4157829a335a0a0ccc902ae050465d417b82ae32da0bccb890c3505ce5c3817a81832e2c060416f915a2a5a0b6c7070e122eb20b5c1230cae256432641699d5a22bc75741679d1e00047484165841e2e4a0b1cb8b0e9a06320afcb01154105766778cf102b719845ca414f9ae604946ba41499b22364c3a641479b022fa46c141439b5a36bc09fc1c5172504f66cf81291b4104ee6af8d5d17c634ca042cd470255002e0058d591a8e04e4005815302aa35640428d091a3234ac0058155028a35640428d5b1a7e35046998d271a2e056c68341399a3a2f7c68f40859a8e33fc5e98d008017057404281551a36054c686814f19fa052c676813d027604fc0a181470272002c83d907918f9002e0058c8a827304e464c4147828e328a0a1c143196104fe09f8cc0827704ec668413d8292337a042c15502a605140a5814d1a5e34c468f8d191a12342c6808cf919ce33640af8141027a32e465d8cb519520214653415f9992331436e415d82aa054c0a28d431a8a34cc0ac8d2b1a32342c0adccf719de2f3c67841599a6634745ed8d1e82af055c6528121194d055e09e8ca882ab343c0938d1082a705140a78cfa828b054c0aa8145028204f46658ccd198a32e465d8cb51952020c6534155829a336a0a9c14b19d1053e0a7814d029233720a7c14b19d50536669800319a9052e670812319c5052609d8145199d04ee09f813b197d04fe0a1813f195d050e0a381431941051e0a3814920f241dc63d4149801632220a3c139192d051609d8141197904ee09f813b195904fe0a1813f193d050e0a1814520ee41d463c41458016321a0a1c1391929050609d813d195504ee09f813b193904fe09f814120ea41cc63b41418016321209fc139192504f609d8c9b027a04fc838906f18e504fe0058c80827b04e4647413b827604f4839907118e904f60058c828277324409ccb8b1919002e5c38c7e80130024613800a826f0024612800a826b0024611800a82630024610800a825b002460c800a800f00245ff800a800b00145de8006825300145dd8006824f00145dc8006800700145db8006800300045da8002824b00045d98002824700045d88002824300045d78002823b2e345c48ba882372e2c5c38ba682332e245c68ba4822f2e1c5c58ba2822b2d54005410f9622002a086cb0f0015042e586800a820f28ec00541059182001a07cc8bf000d03d645e800681e322ec00340ed9172001a074c8b7000d037645a800681b722c400340d990da000a06bc869000503563b2800681a71d8c00340d18ebe001a067c75d000d03363ac800681971d5c00340c98ea6001a063c7250005030e3908002817f1c7c00140bd8e3a000a05cc683000d02d63408006815f19f400340ad8cf6001a055c679000d02a633b8006814f19d400340a58c82001a051c63f000d028631e8006813f18ec003409d8c72001a04cc637000d025631a8006812718cc003408f8c62001a046c62f000d022e2fd8002811317dc00140878bea000a042c5f30005020e2f880028103001c2f7800480ff001c2f6800480fb001c2f5800480f7001c2f4800480f3001c2f3800480ef001c2f2800480eb000c2f1800080e7000c2f0800080e3000c2ef800080df000c2ee800080db000c2ed800080c7000c2ec800080c3172c004405f8b92002202ec59f0011016e2cd800880b3166400440578a9e002202ac54d0011014e246800880a3121c004404b85aa000201dc2d1000100e61678000806f0b04004403583420012018c19b000900be0cc8004805b05bc000402b82d60002014c1690001009e06b8004804b03440024023811a0002010c02b0001007e0028027000d00760028025000d006e0028023000d00660028021000d005e002801f000d0056002801d000d004e00080170005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa5c7d241d383a60e847c941d3852e3e820e4c1c903a605a475c41d3874a3b1a0e4c3a31da907160e281c902d23ada0e4c3a51d8907161d18ed2834b06940e281691d6907161d28ec2834b0e8c76841a3834606940b48eb2834b0e9476041a387463b3a0b3c16703460eac73f41a3874e3a320cdc1d903360eac73e419b874e3a2a0c3c1d5030e0eac73d4187874e3a220bec1d302fa0eac73c417d874e3a1a0bdc17b0392038c6c481a482f7050c6da415d82ba07140d1819b1b0d05760a18db282af061c1c8815d02fa055c0bd83a886cb1cf45ca430f901a2044409880f06ca228c08e862512420d6c1b542799ea63d5418782788683000446c88a910e50cfe3f687eb152d03fe00080fe8247048c344833e855b2e842be82ac84d72e841c4857d04d62fec2b842e582420d02171caa5154e0b9417140918246025c1c5809084df048c1374251848a09420afc30302bd10c635f8c330d8909f65cc82bd17e209f2217cb950fce30d43f24137888e04dc28585a70b8d10b65d0857117f615aa214c56f1741109e2b38ba0884b15c45d044238fc62e52210c7e11729101e003886687870f0c5ce4405800221ca002c00511890fd609b85c687e7049c34343ef932e2e721f6c9931739030633980c085af000416b43eb932a2e721f4c0030c8505c6092817087830f045ce43c5878a2e721e3c3c717390f2e1e58b9c825b04b424843c987922e721f3c1290ecd0d3e1a78b9a87cb04840194215842a2e4a1a6c34d17350c5e0028316826304c42aa421184222e4a0fbc1f7172107c60f88b9083db07b45c841f383e62e420fac1f517210f860928728859b001c166435786ae2e6a1aac35517350d461a88b9a87bf1e445c843d98f322e421eac79317210f4e58f8ba0879f1f7c5ca43b98ad22e8213fc27d1731090613f8b98833b09045cc418b824619320a6c8331731002600485cc809b01345cd40e3833a038c6b38d5d1abe1bfa09ccd1d0d46347a071c3b90316351c09c818b1a8e0ee4071814d1a7234840c3839102ba05f40ab83a902f632cc5e18cb4827334cc69b81390299038e68e80e31a3d07be0f78b90879b125c08b43a98752331a0c5c18b1aa10e661cc903c877f0e6481d43b98316354a0aec15d19e50e461c88d02876f2e5432e83b5972a20443f143b3a0222c0c80943779e020ddc78143b19c6e205471c43af972a203c39987e6875b3d4c4dc8f54875739d442c8e7286a7391471b8e3917f909e64e38bac842f0d4c5cd41af97360d5c5e08352832f0bb41e1418d842e2e4a0c1c9b513622eb20acc533035e13f20aac76b0ee204620a9cb9905120af20a7cb99051209e40a4c24f049a045a0a3c1210bfd012e5ca87e718861f8a016c02d0096045a0a2c749101e201209ec95912aa0462042c40708062eaa005c147075604f40a4814b1b1e053c0c68183001605140a981551ade35746b88d1d02b2021468f8d5f0d5233c2042ccf71a16021468f8d5f1a021b22042cd191a0e345c6968d3f010a35520c1c1831a4e065c09d8d3a831b065c09d818d1a7e355c0058d708757050c6dc41479b9a372c1d58dbb028e36f21d5c14b1b16069c0e5819f828636da0a5c19f0756062c6ab814b031a35021d5cd6d031635446a38d6b1abe2f946ae418b829634f469d8159029b0504691414b8282060c694414183160eac1d6814b029a0ea40a043ad82ba33d21d5c3911a090ea6661862919890e9e74080071d050e9675d80051d790e8e76488e91d950e867c68a331f1d0e765cd839d200a2be4803439d972240142919006873340dc1839034872f417409b905e831f41940049066831b060c696818f0722054c6844183831a0e5c0ae8182872f0e4468341439b5a050c5cc87731b5d0e565ca8b2307271ce43ef439199fe19cc68043819aba357c38b87110239084e77d8f0f1e223c047818ef5181e3bb2107cb9d070e0b7c1e540319726083c018821286f30474196c127023503fe17f832d05ad008601080fe86db0c1c58b857086d724fc5d64365923a249c312835b023a24dc5d6435f924e2484074862502390d6e49a834686b319643f4434b8fca2e521a4c7390fc90d1e49d811c868b2b9c56d43418d16181c2ff433f92be1954326433b8d121a2c08c433787022e6a19acb95164a1f82199cb95019603243f0432f9502315454140ab815602e43754315931e2e72189c7dd17290c461c1837d023502ce059811a861f3d4c7aa82a7139e2e72186c56d17410c2e5c881b90a1e07c2184ca491496046209fc13f0ede2e62183cb3317290c1637680a906031be408e42f98a02142c5d542f791b6238408c42f581ca039c08b42f38942127c08b42f1973a265462a899681531bb405486e885d726445ce42e98afa124c2b942e58e261c545d642e395562a9c5528aa9023a1c343878bac85bb3f8c5568fe485ab272c4e8811c85a730f44f842d197320aa4167c1ab048109ae1c4826a8597286c5138bac85931ea43d28bac858f1e9c3d68bac858b2abc55a8bac8587294c5288118858337a46ff42bf93322e7215ec27917310aee54d8c57153d0ae636686dd0d7d0ad605380ad0ddd0ace80e8131203d0ac65fb8278855f2e641518260855b124c2b842a79ea6102c7aa429f9fc63f9455d8abd02390a6e1c4856c85333c9479d42979f3604b47ce4277a08a)) (q (ReplayFast.packedGroup 6 0x86c25f446988d210e229dcb9901be14ea2dac6730ce20fea222c445087116b634e869f0231091e08c82c30e96091a01ec03d07c916ae377808f0dd1158e5d08b430ac516a60ad865f0791169e37c809f0d85168e61886be8b431bec37e8bac8b3f2e74448859d8cbe0baa15fcc33057d166e2cb8c3109a10c1608e86250609166637b86670ddd09be336826e89a32e5440784d08b2f2e5440787370695147e57d810f15410ae636686dd0a3e0ae22cacb991096210c12b81ab1721033e1e780cf0845115e2ca84571735165650a8b9c8b2701041f2458f8146027c35d458b8e061c045d640ab814e02aa2c4cf210a8f3ce47a5854687a729041e9454997320a8c2a440a7815a029c37542319bc608c46f24585840613a22c1cf3302bb3d1c7ae4141972a108461f84228277050409d815c8b03026c25c455d851215745ca457f9dc23bd22b9cde30f4637922b8cde3044637922b7cf5308363d522b6cb91023612e402184e88ad72e4439987a307b115a67e18fd68663383470a42d59ea60b547aa432b86620cac08b456797320a240d582568ac731c41e9455f946608dc3124547891612ac2468f75091e07542a34551901a1542055c0ab07d513de40784f68abb1ce45c8455985122e4414783491729155616b814881a303441a54553823a081c45089ae8aa3204c5d6454f9e963d822a6ce9d05de3a7a2a5cb99055215260e18254813b0f5404e83d88a8f125c7da853f0a8b3f1c2a1cfdb1fdd15064568b01124d14fe22583a1026a11440cf8277031d14ee29d8b988a7b025405186ea8a770a24168453790220472297c81107e514a670a8e2a8a4f1eac1ef4525823200040a4451f98621b0a28dc653031509fe5cc825517de09fa28cc6f70cd21bba28ac33304a1144e32f88430d7914365cc8287053a0672057c3cf015e0d2a285c6f70cb21b02177c89105de2e72284c9f7140e09d21a3c3471046209c2844347903e209c4148823068e2eb2284c93f0239141658385331239140e440834089ff2a0c265809901420f7a27dcb9b0a1e01241a744f78e922022115c245045502de33980b70dd113b610d837889d32e440f88be703ed06d60da811689c30b8c265860d0861137e43c889d0809038623b80e108711376333881910050c0e16b80ff0606247226dc1a902e1136632d86f70d81135e39b811c89a72a0c07a8a7c89a31cdc21044cf9486291408c44cd8cce204424ac80b188a201a141ca43092908ae0758282844b0894115823e89972aa4264caab0239125643f8340879b12541e644c385be0b5a25fc17703e912f60158029084d12ce5cd8041096512ee10d821f047d07b60f68bed03dd12e610d821f023512d607b8477087112ce5cd82ed0a3a0d3a141c2a3051206ac14144af914e1012256cb9b13fe115c5ce44ab9ec23d8c1538f471e523cca1b5cfe706d512a67df8fd283a73ebc7c181d2894f3d647b644439e5e3d2221fcf2f1e8510ee7838f1c886b3b7477843a79dba3bda1d1c3a707450eae71e8e52875338f472c43a59c22389a1cece111c5906b60d68dfe8287050c6ed43999b82376a1cbc1431ba907466e08dd4834705f41d58f0882fb05a41d28ef282d305a40be81a303a23a920b4c1691dbd05f61cb817d088639aa1cbc397087e39521cbc383087638fa1c1c37d086a38a21bec37d0752384a1bec1ad073a38020d6c1a1035a37aa0d0c1430342375a0a1c1990286370a019c00f001a04840338249006508ee41e800704750de61c1893912860df41bc4391946a187a0d3c5430a81064e2e0819282ff16fc0bf41418282069a0aec1411a9a05741cb8d64833305040cc83911a9d0ace159839888b70acc22d444b8896116a252cfe11fe9128e7ef8ff4893b3f847f944979fbe3fca248cfb71f99123e7db8fca891b3de40ec448b9ea23d9a244cf4f1ecd121e7a88f64890b3d3c7b244839e4a3cf2240cf271e7511ce77f8f1288e33bfc78a446d83923ba20b3ce5f02cd11ae730816688cf38d472444659c663922231ce351c9511867038e1c88bf382470f400b801637da0e5c00b1be9069e6a681988283069c0a08d24834f348469c418fa0a6063a0cfd05320b1038e0718dde82f7038c6ee400b81c6002c6f0414b82f63712071c45f033e072c0d380e30296363222fc17b1b9111760bd8dc6831f41540c74135a08e04d21ccd0330731116e8188398877f40bc1df4451a05a0efa159d0030565112e80082b287173ffc1c543a19ffa0e2a1b5cffb06d507667c581d883ab3e240ea42979f0e0a5c1d08f94852f0a5c7d143ab9dde0e960b48eda83933aac0e441c59d5207120d2cea703490e8e75181a282d307441d183a51d4205a475843a5874a3afa1d1c3a31d99059e7388166833739bc0cd41879cda061a1d3ce6902f9074622181d1074e399c1d58e76874f0e9c74244439ca210fe71d843b9c4a10d670783a99bfa0e766f381ad9ba606860a18dbe8333358c0ae4143872e050c0d681a11b0a35840cc4143828636c21cbcd4b0723348469a4157996a055a0eeccb302ad063e0ee818f072e418a0c7c18f20d507760ee8391072e41821c8c18f20d10ace159901b073a403a159c2b3204d0e2e1c59019073a40321c5c2b320490dae1b59017073a402a1b5c2b3204507660ec83a11f31076614b8fa683ab07541d08f9683ab) (q (ReplayFast.packedGroup 6 0x1c34389829e8d7339942ae8e6281c7038c6e88dd8871b3c6478b838d12b62e7235bca7b18d229f22d5c6710b550b4e63082d28d67088410e8baa8d6336f41cc8b911bda37bc2b88dcf03a10ac65cc82b104ad1abe1db86ad819e0472355cb4b152d0eb67ae8f5f075a3cfc21f426593760992354c15b0d8915360a3854c8d4f0e344ab8b9c857f222415f42e580de0b92352c3010b85111e2238baa845f196c37b86c2844f089c117823e85cb055417245ef9e160ddc2fb454d809e2e6a233cb99057a2f74120446388ce118c71b8e391c5e2ff471044ed8cf215f4216411594fa045454044dd9a8e04e409d44918e722e441b2873709da07ca247ca8f04ea132c54884dc88bb117424841d983b212420d2c1d9091d061e0c381a482f705ec6f840e381c637ca248c5ef09210a5e2f78fc883930a5c7ac8f72838b07142a681c91dd51a0e0e28ee68be307147724297852e17c20eacf7703a91a0607d86828abb212c5ca44cf80f21a02140c89f099d036606c88a905023114550430980e60c2225fc4bf17210a3e144828f0aba0f621e9c3d31741166e2cd8b948b2b20e42ca455f88ea157a281ca430a0508ae2d9822a80e301d4038466392720c444a181288c5f18bc5cc459d8b3a2e4a01ec0e70079062e3d986510cc6062a141c95505051a862db830716320c322e5c5cb1bc90e661d183988d3f2164429819c8d3b09d4171883f0d811a6e47388e502311a6602a8baa8d1b026408e468b85e60b5a1cacb950cbe210c1ca42d393e20b4c34d82568d133dd40ea468780d20f92342c08d0d85158e5d08951164a1ed42b1468381fa045a340c4cb0e6e29fa2e0cb910c0e17021f0c73107c119fe18086c28cfb2aa44528a9a861301bc4a788ab061119ee03881188cf3126424d81168c772e5431d83ce88b32e5442387390c76116223cc4790871091e1518b9280e301c403687b1048d19de07780f3022d19d622e848e8c973b6477043378c960cdc5d5466f834206b416085711b9d19967ae86618be23dc414b42c79bc60b1c6f242339bc608cc6f2464f8d8230a4361464d930e262453e40d381a6047219bcf01066e3c0a267c4cf10f21012184c30910fe1012325cf031e020dfc5cd44a79e02303c78141d3894e074a324c06b1725191e5d083b9182a10a230ccb93038618622dbc5b716e62e62322ca290dd1190e5c881f7178a07d228dc7b30cde146a320c69b1a3e04ec6a385dd01be34cc0cc416f960205ba31fc6930ca61ecc319463d8e722b9c53e463b98960c4a31cce21076238ac7204637874215162f78544881f103c5ce43af972a210c1d7463592c2259408c463392ca19bc0c541cd839a0034194803f0c4118c601f834e86a7391c1a98e211c5518be1208bd904a918b62658a9e8c5703cc1f24621822e0bd41f245e99c6e17a471c461f97220a240f8461d9736085c6008350832f12b44fe8b9b032e2e7230dc5ef1f8d186629981648c2f30041e346138cb60472308c36514f5183e1fe8c0707f50bbe1778b9a8c172e741e58bcd07891826399811c8bff2e4428785fe8c0b29fc6208a848c07000c20a811a8bff01240f745fd915610122fdc859101117e61b281f28bef3bb47868ed9086907a65d0824503d111161c280eb08ea1112180c6f7060117d60f7803503e1170e3768c370de117065c8873915ce0f52149cba10afa0a4a2c4c6910d81151e02081b703dd0f065cd834d18160d521d9cb9d078230441e141298252047215fcb9d057e0fb20eec3b30b82170c7888f231e1616220a5c1dd1ba22e4c5c88dbd0ae2052c6ec8dec8a7f0ecc2e085c30a8d12361d9853e88bb170424641d38b8617040e9436b87660daa14bc5c1052d0e8e0ee845c82d315341d1415783ba15340ab81691ded06962a681a4838b15340e2446d8a9a11b20bdc1dd02f517ce0ee814a8287055c0ee814281c70774071417d83ba15340ab817c870707740ab83828347055c0ee854d03463c721cbc15703ba0e5a0d6c1dd02ae06b20d0c1dd02ae06820ccc1dd02ae066209dc1dd02ae04ea1bec1dd02ae0df471644618016118222fc00b08bd112e1d9844a85670ecc159445b8766116a1c5c3b307150e861d983a08923170c248448f8b86123a0eac5c103a907662e08f7b03b117c62e18fb28bdf170c7da41c1837a070408b45ed973a0bb422083850785094e5cc824117c2094a2f5cadd15c62eb22f4c827104604722f3cb950f5e1796408804a8bc7047426588a3153917865c88289037207ba2efc95d12be04621e9cb4116420f4a2cec21117e6086220bcf0106f23c0a207c9fd0b390dd62078417175501165cd8375008a0d52190c321064e045a2eecd5f0dfe35722c1cb9d1e560a9c2c145db90fe2a1a2eccb990386175e15182408bab2e44303884307a9174e0ab81dd1ba206b22e8c4ad089227c21b8c37106e62eaa2e7c6210c06051a2e6c0490a3a07e22e5cde30ae21e9c5c845c99006312c40045c78f6e2e522dfc8110cce20120e5c87f14f9002e0ee81cb0b8e373c2e285bf0015171e0bd800a8b8b15c46dd45c39f5229547d541dd9b020d946c141578b86055c30a81dc8b872e445cd81dd009e055a2a6c54d173517067bf84571ef916fe0a580e28b7b1a74336818a8b772e6406f82a90acd1166147855d079d00f60db803c889f113c22c8baa897f) (ReplayFast.packedGroup 6 0x4dc04480831282248a09bc6bd028e1f4c09b80f1058a0ab45a5815e826f1b0c047811c82232e5432f8421166104063f887ef152d02f6136827309ea13c40a4812114520b4c56c8ad3048604f202fc4f309de139c27881591725015e2798061004205dc5b68b99006e2e84126805509de139c58080fd0d0208b416b88af01fe093434080010d222e5432f8b9b13fa10ac46e8a2906ae0d3c48e8927009e0ae431383790d8605ac08c87450da60942010c0210a622e4a010c69117422db45cc8037172a197c5cd84e700be27f427a84f300c2111c13681f900ae093402a802101e619dc27784f316021b5436d81e511ba0c0a030c11109f500864fe84e7172a2cc413686910cbe13d4223806113fa1a445ca865f048a093c12684ef09e62c04027804100421af40a481e50202212416b80ff034e22bc29c88dd145214143698b6113e20ae4313830f027a02f4210406183de210c289878b079d017e27384ef17422db45cc8037172a2cc4126805509e613d43b280fd0d0208b416b88af01ee1a445ca865f17362c044fe842b088e0d5c1a786f706ba013c46e8a290da6247449382b912721454182405b8af204da01bcb9b16da2e6427784e709e613d4278805f02a609fc15e8061006e2e542ae828b0cbe120402d89fd00a6013c12d405f8d2201545b68b9909de13d427889fd00be15d41428241053a2e4a02fcba100c2017c31782410e4610a45ca855d12b60c1c2be865f0d821af402580f104ba0f3a2bac57509de13c432384c48aeb27f43488b9b16da2e6427784e709e613c402d85750aba0a2c1448b950cbe1af439780528aeb13c427389fd0d222e6c5b684f504822e540fc8203172511462288276871b31841c6405580aa171c27784f10c8e1312240c365057a15742404053869e085c0298698871b27f44a6838c89032e5431d8b3080ab13c42e384e716da2e5432f8b9b09e613d44fe848113fa2e8427885c709de191c2bc84e700b62db45ca865f17362e6427986910aea157414282890d7a1cbc1a7821700a601545d58531172515d634889fd09e2171c2738b6d172a2e6c27a824103f2080c5c9448182a60af42ae84810b8e13d427882bd0aba09fc01b806102a62e8427786470af2139c02d8b9b09e601545d58053069e013c12d4481842e013c12d41f98b9a07d40fc86150a25016e5d0857509aa016c214438d8d1e28944f84353871a0d4c24044a586a6129209cc755027219ba0eec38d06a607722e9c7550272174a29fc3530a7d12361a9848c88770e3421d41578eaa04e435c815689070e342414299871a0a620a1c139028505f609c875502f90e0e09c87550705068e09c838d0eaa068a1cbc139072d06b609c8755035904ee09c813a85831d54160437d8eaa04e41be44618eaa1182005c7550016381c70f413586a604d213bc35304ed1e3e1c68f208f1b1d5470247898eaa380a3c3c38d1e451db65cd876d06ad1cb61ab845717361d9439682168daf026435e46d38da61b5c48e414d95b205323c2c2c30e962a5a3c0ca2d0eff189c48e4773974215d42c384248edf2d2451f88ad15411d5e5ca865f16620afc3ab476d88ae1cb229bc80f0a6d00ce02080328ed3115c1a7476782ea05c23b2cb9b089213ea3b1c755071a04e40be843b08be068a3b0c007175518461b28a7f18d618423afc6c903e10ea61d481868ebb2e44024875c869b30241a641df9736046c0ef82d906a91d765c881750eb714740f7475995ce1c7223dc47b0011117e2538eec86a740fc5a59040844f1d54702845e844b38c41a940d5844a089c04240d181aa034212ec09904b906c60d88b928eaf0f3c12e8422811302240418b9b0a9a147410b47559bf2171c6fd4753974215f41c783b88ea31644391cba10e46109a3a7c61b1fb51d1e46c88df02311d0e03f807b09951d06397834e8c631154318473f95522a120dac1bb03691cf621a873b875605a2397c615009e2e42152cb99054a19dc13f472d809e1af2395c43f03a51ca60bb81f28e4f046431a8404834304e46a385dd034106660cc813887b3385c71583d88537164414d47258be23be2391cc1b06190fb65ce831518ca0fb20ccc1990bb91c8633889ae8e3f1a0423a85448e3b318456d471b8aba20ac23344478d861b04327804f0aba07ba21ec43d088d04a620a89cb02511c6678083111e051c5e0c38e411cad1c4e78087118cc63c0a386c36306c2085a384c9fd0e111c2e1d283ab02d20e9c2f746ad876a1ab2033c62900ce248a384c65f1335061e35c818682d31ae40b4419b8d72066a235c6b908d5059e35c816682fb1ae40be41a38d72068a383c737060104a6094811a8d931b245cd4701870e1bfe17d82d68dcb11545ce46e18c5201a45148920894b3f3c14b8fdb094a123416e8fee8db32e6415182548b030f2c1e382e70b011b462bb857b0d650fd62bd83f48a932e642d885488bf7134c06a811c8a8b11041c2843889033b8477d821308e23c8c2408f37090a3d2c33a8f61092e1a242a2848c8bc32e4402485e0866339141a983b106610ac612b82b10bf515265cc85d917b21522367cde30f563792366cf0112863c0a1ecce431c160e92069c09d01a60f62288c5111735184e54b8c69153108265ce861304111b2e2ae83ce857f2e744d982be8d93148c5738b908d8f08bc61484d88d77)))) (q (q (ReplayFast.packedGroup 6 0x189c09e425f89de139c27984f102b22e4a12ec02913fa1a440804257972a197c15686bd01321aba0a6c0dd0e11014e5cd804f00a5040646e8089945227c202cc66f0609014604c86c080532d945d0839b172605340448ba10052008427784e709e613d42788b01147e1a5c5cc82af172a197c598859b00a201642ae825f0b2a0b4442c8203041a07d451484cd06ca2e6c21081e70b2604740a4862505ae098c457810080b31a5c5ca8b310cbe2e641e78b9b06ca1ce439880590292000419d414d97420e6c0a68b9283df28fc5ca8b310b36197c27384f516020f3c1da83650e722e6c2f185e10dae111a0a6c02916da13c45d08b951662197c5cc808909de139c27984f5160228fc028814d10b216541e7804b06ca1ce419f8b9b115e01642aa414d8042139c27a84f1147e00a45d08b6d01122e54598859b029a157412f859505a2080c0fa8a2906ca079c182414d960213c427984e709de00a45d0808916da13d45ca8b3100a228fc32f8b99079e0ed41b287391736178402c82ad02920b5c0af84cb013227f435e40598082164c10281f280a30ee4213805900a1048e3378c450bc502260448b9281f721fc257408997420e6c5ca84e709de13cc27a84f10b8e00a41dc842700b21ebc028c5310a562e6415e808905160142067c74d06ca05c2014c35d0052033c353839b07a5033e014839b174100a65c9835d029a0e545238b950d2213bc27384f309ea13c4580861501ee03ec07e8699019e157441f884904ba048c08b8149024a00a41e981ef0bbe2b5c56c853882472e5432f8b3109a2291c5a0866f0602000416b88af02be2a5c35c85c3060a095c371812284bb0e545ca8b310cbe1764120885904062d0426884cd03ea19bc1bc836506020c1431283350de61ae434240cf89ce13cc30a80eb0a6600840a68a47172a2cc432f835d0d222c0406782ad0dee0c0412e857511462b24087469989ce13cc30a80eb0a662e54598865f06ba1a445808839019e0ab437b830104ba228c56b810e8c2b05345b38b98829b2e845ca8b310cbe0d7434884ef09ce13cc5808b93147e1a64268814d01d603dc07e827302920b5c457815f05f62aa418082ad107e212430a8b950cbe1a441568849107e2e6c5a3827514161b0c21587408c2b2a5c3a686b90b8618a431286150b391ae65188a2104e91a6627384ef09e613d42788a3f172a2cc432f86911602109c5a585cd0cde053407580f706020ab42ae8839107e2124421824110b2080c18281f5185e28c451083650de609d421086858fde2a7a0a6cb950d222e6441c814d10a510562b7811b1ea610547aa466f80f601fc1bc43058b320c12331c78102d518561bc81270971180e7a98f550ade180c16a45cd80f201f41bc45798aba09022bac8890e7d0d765b2835c8a73189c2a6451590fe22a420240e981d2043a1aec5c709de13c41ae83070c8d0ab61568b9a86bb2e4c1ae87af17290d765cc8b950cbe27f41ae44819286157a214c07f00fa0c043798c2f0b311046454892286f3132c55082bb11461d2408e435d89e213d42e380610042139c27784f3147e14c429580eb17421a441cd85c70772109c02c837904b61b0c11787cf0df2079c08e84cb0e920d721bccb9b087a1d021aecb4b05750cce5a4816e85a71d2415d42c5888e03c4180402196ca008215cc12702390ab6218872f0ed21b02137c849107e2eb212ecb9b019e1cb41bc801b0cc5095e3a583330676046418082518c4e170a030c0611731090e266811c83f33d4c2088f54834f2acc55c8bac82d71e1408c413786ca07d2088c6930a35043e4918c2f124d02f6598859a80c30a1414e824080af1ecc137402180ae27f4010895b11ba28a434789f080bf2cc4535840e80ab21fc207402180422e4a01bc939023900862788b6d004213d4044868f0a66237429884f109de2db45d08055006e00843b989fd173209145ca8b9b09ce13cc27a8b0100be052416b88af00c2015c29988dd16da015401b802113fa2e645ca865f1736139c27a84f10092013c35e855d0b2a080c0fc8a2906ca27c4569800480c3085c029828b0af2095c212885904062d2c0fc8a2909ee05dc030408997320a1414e825680c30de4493405f97362e6402083e500a60834145819c80b7253451189f080af2e841cd8b6d173600845c98ba1173213bc27984f509e214ac298877300b60a2c142805680a32e6c21e8bab06ae014421c405b9732095c02d829d00af2eac21e846880432db45cc803709ea13c4139826d00ae27f4010895b14520b4a010cb6d17422e6401b84f300c2017c348805713fa00841b28055017a02245698004820f0a9c794400589e613bc16b88af11ba27f45ca865f1602041c5138a1b000a212441f81110aa22044407815f058a043c08e8923011e1a12083c4f309de0b5c45788dd13fa2e845ca865f09e22c04181892715b22d745b08095048604f404186bd0d8620fc083813708420c1c5958425175a2d2c28f415f915e2a74622815e800b2e5402583cf0d7a1b044068811101e2cbc4b9896f0132047409b82c5000904de408880f0aa224dc08e408989e613bc5b68b99174200dc348802106ca015c4fe805f017a0b5c457800109e213d4139826d11ba01845ca865f00aa2c041698a2714362b645ae8ad3048604444068811101e1544080816b0232) (ReplayFast.packedGroup 6 0x1784598839189d207dc1b28a7c868f2e64317819d01ce0522074c8a301d22a8219fc74d153d0b2e45182ca85a338dc1a38e38827334cc6de8b911a8e177409c42c59552228c550429b89ae0cba148cba1048a16cc39142178082085a12dc08100f601fc2f14247843a0a42113c2971fb506c623a831b067d066e06c8340809f2db402741698aa22884187404f96ca2e840b48b911602013c0cd853b1725066e5c88b990b6603dc1418b951662197c09189fd147e2e4c154827f0b2a171c35e86c10b2e0edc04c85e3188a0de2027cb950cbe013c51f805902d22c0402b82f715b6145419d81190c4e051c300819b147e1bdc37e86fb07a5066e4f185c2830f3c0449e8f0282f3091414d40e1849e09340a4867901c105362ae863a82471a8c349869503e9017e0d58049051216f431740598f620e4a027cba117322e6c5c88059049e09345fd805f029a0c84027847701ee15145cc80f7172a197c598840f14f218ec2ae82d11725013e5d08059172205342e381b1160227f43478a2915a22e54598859b009e01ec03f8122806f3c0478186cd006d05a64fe84f4829b27f427a40e183ca0f8202fcb9517422e6402c8bfb049a093c2e38b9b1e7e2e44598805f029a0e6c190847701ee10e40708545095a103c2cd888910fe2e5432f8b310cae1a3c180816903e9017e5d08b99048a2fec2e38b951c16393c8148e2109ba1ac43c48e150c72395c0c3805f166228fc5c881b117422b144ed89e313de15d40274169810e1b0a0a6c9fd09e902fe31285c2809f2e545988b991722197c2cd83010b8605340458b9b172a2e44027808d02f214dc1c884210eee02fc3ba414d8d8603ac144869f0609017e76c8dbd0be6038c113878d1c32118c0b3846d076238bc7228e5b033617c47708efb08e2084c3c3848305ba3ee45cd8fcf1fee3da429f878f0cde1c2a02ccb9103622b44379805917222e842db86f31732017c07b827f05522e4a02fced91b7a17cc07182270f1a382c70c84631c9e059c2368b9103622e842db86f30d5e34cc0cc86b10f1238541128e5b033617c45ca83b11a8e177409c839d1c82395c0c38ee11df611c410987870906197c02b8b3105ba3ee48148b9917363f3c79f8ff713b60a0c5c98dd10ae20e0c1d58169074e17bc3c78f391e96122c25581a5092e12347f78fdb0c36075408387631c421b5c123811904a6021c12d405997222e545d085b717361abc58089db16ba2d844f78ba107361c8c5a5851d0cbe2cc402c84b7088e0b8c37b86f9153e2a843a4811d1112053202ccb3117420e6c3918b4b0a3a197c3238753098a017c02c82c48e0f2ac42d0425b8aba096a379c9fd09e91b8e04386bc80a3014435e40b18162046a1e9c3d306f11b6e5c98dd10ae20e0a36bcb99017e2e4c31d82a30aba094a36ac4dd033214ec699466f9b7a2e445c98dd10ae219ba369cb9105121a9a35ccb9905ea054a2fbc78f094e17da357cb9901d6054a353cb9100921d6a074c10501d1106e72d819a87f337b43c440b18162106c1fc46578cae0dba352cf0b0f1d1a66024861e8d0b05b4265466f83a20b022f0c049173516f610181f086df1ecc2de431786de0c5a1f3c74915561cdc40783e686a73be423882991db23cfc77083531dea3d4c7aa81dd13a2178478046158cea1a241ca45e19df211c414c8ed917363cfc77083531dea15bc38881dc8bbf0b0470b45d989720862214c2c1074904a67a98f550ade04a21dfc667085109de1df82768aab1cf421d45479dc63bd2094c9d10251150e1d2873a8a733c2c3c78f3289eb1a3c08044ef9e7e38bc1988e5b033617c47158e4108e63be472b8f0f030e1e1c77084831dea0772273c547172110067a38664816710041fe82fd016512be72b8186885f0b0470b8e2a88473d2c330848b09561a240ec84a486ab0d545cd43e185fe0b5a1e9ca3f188a2d1c1d643cf88560d3a1aac357178a0d521d6cae30bd609d459d8a9e872b125c30d85430919074e0e98fc4820f3cd47a383ad020e3d72148c29103e10e4e3a583e0826f108c210855d026d0d76399842e867f0e6c22480eb08710c0e21a843a85f70e6c22484b4859724e408740db81ea036c54e42ad8f621ecc08c426385ee1e0212fcb9516620e4a12eca2d0ce21bba12bc60d0df210c2070c39b0892038202cc749153d00a62e68058800b00145c8802910862e52014c00517222e5432f802883df21643174029972a2cc4010c7390c7500165b2868f172600840028ba100522db412b8b9909e2098c2a582d10b76171c2ae81ee84af13bc27384f309e205645c9402980521a3a0facb9502322e4c3d887310d960b42014c02913fa0402029c7070c7500165c984f109e613bc12e8ba112b61a4412f8b950cbe0ab45b68b9901e628fc06f88dd1662139c27a8b010a6200145cc865f1742256c4fe85c70e36119c213806100a5001626881ef0aba20fc424884308ce052400282d706ca1cc40af82fb03ea04f45548aa5154e12e416581270606188c08e41ef947e2e5459889fd09ce13cc58081ef04ae0cd6622866e80a71af4145858700a50ab627784e709e613c40ac8b9284bf0974348802104be098e27884ef15a62b1c5b08b5d145223745ca8b310cbe2c04187857504c628a44ad85c70f62109c09e8b4b0c4e1734352426389a2108418087310b86)) (q (ReplayFast.packedGroup 6 0xd8c01e80e102a618bc072820b0cf21d9c1f086b880bf2e4c063804f172216ec51488dd17320a244ab81a312b62e540d58b9b0a3a017c36980490b8e0d941348567068e1a8c24c8b5d16c22cc402c8a3f098a0c3c210813d085a19743138b4b1242170c05183788727005c1c943d99dc22e547768e4f172215c46de839907f217cc0718e1b1c5e0cc420d86831c1638541d8800b08c607142778f011e0624e430a866f07490e4e00a80190ad90d4e787848283472e844ab804e82fb1cec1d88b9482db1d8c0be84e50845013e002804e818f031c27889570b6e2e82083c21b0c85031e5cd870913d238845c980050e12393c5c885d70cde146c7fb85711b7a0e641fc83d9095e3b8c2f980e31c3638bc198841b0d06084c77d800b08c607142388483018e0ddc16e8f691f9e255c814894d1e7e05b45ca81070cbe00143848e4f17222e4c2eb866f0a36388451f825b018e0d844ab8ba118ca256c5cc851d0e1a085c39786d70e462d2c2e6868f0cfd05b67dc81dd074e3b6209bcb9900661b5c23341079c422e4c00287091c9e2e442eb866f0a363fdc2b88dbd07320fe41ec84af1dc617cc0718e1b1c5e0cc420d868304263bec0058463038a11c424180c706ee0b747b48fcf12ae40a45d0894d1e7e1c2c7dc81dd074e3b62063ca3f05ba3da47e78e4f172215c46de85d707320fe433783d9095e3b8c70583a5172a17cc0718e1b1c5e0cc420d868312ae40a44a68ff70016118c0e2825b018e3bb477a8a3f172a2cc416e8f691f9e084c77d84710906255c814894d1e7e2e445cc81ab0512041c5c885bb145201245cc828911ba2e545988a3f12ae256c0d5851d0da613a402f8365096e131410185c7084a159c5a586a3158a2d745b0830f084225d432e8a8706f22a9c552816c820f3ee40ee83531e5225dc56283090e220e4a063c6150dc62e5432f8d331c9e2e442b88dbd0bae0e641fc866f07b212bc7718eed1dea28fc12d8b310be6038c70d8e2f0662106c34182130016118c0e28efb08e2120c70583a5076237444ab9029129a3cfc7fb8b9903563b6421a854309da3d2c24584ab0d1207642528661020e10ec0d186cd1a8e14dc34780c7026d1b8e28e8fb8826f166c09b40c7818e098c37146159dda3bd41098efb08e2120c79f8ed906a6150c79484ed054e3d2c24284ab0c291c4610d841682db18940b685c28e172f2c5c8851d1732137402f824f04920382384c005009d1c065cc80eb0acd017e5c8805f1731175e5cc813b0bae0aa46a346f38cde146a365c0a30b851a6634c8b908bf313a42fc86ca8dc73194371813c81c300f407046d7849a093c12480e088332e6412780ef04fd07e67aa841903f1085e5cd831f042d1ac670a86388a37388428d46698c521412331c9fd0111195e5cc81490d5d040e081812c87530ea41d841d59eba0752320cb990d020aba128c251023118c63418ef88bdf3d7c0ea45e9951e0ac2044c68f0111108e276810708450cd62fa811a831f1cdc12c4135826a063a12dc33504b504de20b821b026d17862cd83048baf2e640cc86410ace34ca2dec639095d11e618d847881f7292407d4585827607422c1cf0f099d16065cc81ab0bad150e35284e50d9a10d42f4873a8a372e5470583b10a8513c6278804e88db2d24456861288d73d347b0420980fa01dc10442819fc62ab47f241cd973a11542c0406f80de01cc140400f8022003c0e641c588d607120b3c1670389067e0b3846c826b04d40cf44838f0e120a276c7871e71133e3c38f3682f705ec3c640e381c61e3221bcdef0f1110ae18d871e85f716cc17d4137828204da1e7c4ed174103ee4a780fa86d318c45cd42e580c60b92184c07d099d0b6e4ac865680b3291402c40578ca6015a131c5c70e3506de16d870082e70d940b94107820e160a019c1b70065069e0d38fe4809f2db4027422d8e960cca0e9c1d31fad08ae5598fe4841b0d843b6870c840f282c2f5419d8e961ec440240998cf20ee2027c04f16ca2e82027c20717362e445cc8b930356013c58085b301320a2411580eb009214ec357819d049a093c5ca8859040608345a486710642172430f86210e961b2451f80010e3a28942d686570b09026604c8a3e8307288c2a04111915a098a082c437079d02665ca842b009e081c5c989e316c22d744f78c61172204444fe865f173216cc5cd81ab16022cc41848183055207d412a85950242171c126824f0d821af40828321045a026423c84410ead060e1848b49160216f45a48b9b16020c6c1b480290ede15140c1442b809e081c5c886910a3610dc2158c6106aa2d24580830906c216f20c1c851030516f645686628b1f1a4c34a81188b0b1724374874b01160462103c04f071904164fe8b49115a05bc5118aa1124e03342c78105040e047433589ae8a7f15f432345158cd20fca0c1caa504ea060c50582f085830b041ce44f786320f8213ccc6113e105760ae81d483f307e43b0827889eb1574274414b82961e22272cf0d0f1d138e1b28420836316cc0d844dd97220a240d9875c89af0ec4720448d8642164a23ac30106761b0a055c0ab13b202a20d1c1a30bb905360f885f9029900ce079803287a7133427b811c876f2d2c5a083b684d32e440d582690b090ede5d0839b0e450eae51f871c865b3f8c7f2829f09ca138c19643939722) (q (ReplayFast.packedGroup 6 0x592012c02502a10bae5ce800505de0baa044cc6701111696198841a88e717ec197447196ca2e82125c30d183a092a1fbc32507ed041e1838b230c8d00be5c8802f020d056629a815887eb22ac393428b8516169429083f485ff11c4239845f1df102ee51488a90e8e2472009c47d01760bfc00941d1833207420a5cb6d029612be5cc8e4f0d1612ba0c8cdd907f105fe0b1817302fe0642386cb9d010a182a115c9fd0d2608aa16bc32305ad0da65cd832906d1006600f80190e191606122858084e30c041384543874e150a367c9fd00b51b367178e448a871b342a142b98d9e0ae2185cb91043e011c18544fb9736039417a81fb05be13ea062c301088d030606280c08b4316842e1471b8b321c4626580c68e1b08fc173831684f327dc13c41e9974207a460a82948e170bfc261461186ca07b2277caa915560c121a6c4ef0d920d345cd46058c22181454286c903d91926364850f0e3918e63248638812b025449345e79072179a384c749155628fc54d434d869a0d3a32dc6290e9a186228ac65b0a291bfe3a686b8869f1b24277834e8de72a146218a808ddb1ce43ce46e3973a08fc1e2453f8a7e2e8236bc5070a6613f2017c035005e1ae230fc507000a13f228ac6f7136e1452223c447173513562be82ed155a1352204c65f0b11051e47381468197018c036874714462472064c0c90195026e5ce809b0811010e08d84b90086187a065c0cb06951b5605486ed01460472245c48b03e11b3622f86a48cab3bd435286551e0518f64e4811c8b9319e408b81e507c30b841f041bb83760ca42c9443d947e18f20f7c43d03de172235fc65d07e51af633589b7135d0fa6073803f07d11ae65c9818d1796086235ac15505861c7215cc5730572071a358cb0105ee2b6a345c245172a382c358468796020b120eecb910e722b9c269815503b91a16126876685272e840a482928cff14ac2988baa8bcf2e5432c85e6879b045c1e6876689a71ce457384d2851f2b9c147466f8c46051a330c567082d1956352854312723c0231cc74d0c31185e3358265135d03ee46d80fa8c2b2d2c3a582ba8baf1aec0d345cf9696184a2ddc629145224722b6c72f1735068e2c381a2816716440594545972201042fa42e98b6e0ba223bc55d10720af21d6c4770a8905ee0bd8de301c617cc6de8dbb17ea3792105c31d04150df663583ac846308c45ca41ad835a0df21f4c01107d1129e0d684a68223018c08841af863a06ba09cc31d0271082603f8208852b2e8414a842681ff0e7c07f44b397361104259456b803200540e34567803e006c0e341ed83da2e421b6cb4b06d9033e54180cf153d13c62788b9c832b2b9c0ca42d985b21bfa296c09d0875146e17783c28a03196436244f185be0f0a1dacb951646166a166cb950cb20ed2088cb0102210a86287861c82a30a840a882cc84232fb4108440988120f1a277cae7172201245cd44d79722143c34c44bb9732052433b854a88af1a2c08b429197420e6c14843f791d20222009c013002207942c883f6886310c436286bf02b6115c1e144a98b6e2d941dc43fb915e22b41fd423597421ed45a0823486d712a41b544a786fa12ba12cc05104b11296314891c891712ec0e6443d90a6172221dc0af01a2047207fc49f01fd108e2ae82890d790b3e5cc8289059d0ff608b824907d3070434343c5973a185c1e243319c2a38c41984021972a210c01043d98cbe27f4360402794462374456891c804b009c01283c4875304fc3ac437d83320e8c6ec83f91c2e0df426b8b94848f091c5c84373899605b431286ec83f307e47a9423187060ea20d3c1a71fc5071e6f18de5172608c40e34363847e182a1b0c3fd1466247217ccb91047e12ec39442b78f560fa211ec56b047909a6180864e816f02dc048421795ce28fc10b425f85321212115c6550c9d06be2808373035d002615b800883cf079c08e42298ae61b3c08e42178e6a2aac197421390fe18f2106c65f04bd06562658a830aea0652105c37105f20d5a0eec0d31505071e114811a81c3071c07041bf8b9e04620d1c58d175505b65528aa70d0905662c6847a8273143c0ac413784563f8a070c1bf022d031e5508c451539017e51f825a807b2c045b6803c809f1684377403d834616dc01e8b9505ba3ee40278e4f17222e4c2b88dbd03461b541cc83f91c4217cc0718e1b1c5e0cc420d8e0b1c2a18e425786830016118c0e28fcf12ae25348148f3f00be14cc7fb8b9b1db227a41bb8ee11ed211cc1098efb0906077437983a680bf013c4ab9029172a00f44a682dd1f72393c5c88b930ae236f40d186d507320fe47058e150c7212bc7e78e21000a3fdc76c89e91ed20f6201ecb9300be14d42968b95007a197c699804f129a3cfc4ab9029000a3fdc0d1895b1c9e2e442b88dbd0daa0e641fc8e210be6038c70d8e2f0662106c7058e150c7212bc34183b10016118c0e28b9903560d841b184a708e62e6c76c83550a3a3b8410b82130dae120c03087230b0e10f47b480c717322e6c1b0851d042e1b5c1b181ab055204dc13f855d0d460832063cd470272177428d83a71ba205b202fc04f000a2e4c06388dd172a197c5c88b9903561a3c5148b5d16c20c3c5988059147e04f438e8627028e29d431d84210d6a098c2e1403d809e068c4ad8b9117262e640d5805f1796) (ReplayFast.packedGroup 6 0x3fbc1c5461b973209f41dc80e701ca19e22fbcb990b661aba04cc57d0131175e37a85c990a2215c5d641cb9492072a2a6c38b01c2153200eceed070e106c24687250532121433a849707f204d400883a11fde1d3c344854f0e5600742c1449d960228fc1d485b70c5d06fe2d681be887311241908438837b2e640de824d0c5d062e0c586b4883f18c477083fb1dea19d43528497081a127220ec8ad14461af217dc32105f50d76407835c86eb192c1ba43db8dba192a04fc09f07b50c5e18b841d083e2eaa22ec6890cca117411384970949078617e8b9d03c21d1a2cbc5c503211536008813487872e7422a83c2828704ec2e281428a3712141cac54f0cea0e52252c3f91fde129409a449d87f21a2424e8134894b0e84008449d8c6e0042232cfc308c9123676c85a483933d740e44297852e1272244c2971fb911fe30d849c88cb186c7ee44639e9a3d8a22dcf4b091111467a58f628017002c232444b8016118a1fcd02908950386814845a802340a4228400d802200340708b010dc20f9208bc249022d086635c8218865f0cbc23f43618c1e0d821fac3f502310e76006848c863f1a542a6404380862e420c4c189172501d61c4872080c701b4031407380e601d218cc399073906a618c81a8836706cc18f42fd801a0bf21ccc199073103a604a80e90239050e0a183f88433086458084a489571cc4210447f8a362a0a1edc0a507bd069e2eb870f034d0f161ed83c485a32374580805f0daa08da08bc1a90dad019603281ba816f048431380b7022d0ae6042844d0e29007600e82b90b79002623f800885370b4439d401b966215d4265829a802b005438980370036165c18386e289170bf4118445f895a142a206cf3f09560dd47a543fb9e7e12242428f4b054e3ca426743758b92117c27642f9972206ac14482f886c30fec1b040b38ebe0e42040cee31dea17da03fcb9d17220124245401f81660dd4206401d803e007436f407780ee01e401b401780fe020401b4015802a005c36f472b9db2133a1b1c2db050604620e3c36305ce071a1c9cb9d1e560a9c39542f9973a0e2422a80490a3a1c541c982f8872b1a2481483948d4f131435347618cba204423c475d87ce0472377cb010edd162e2c586ee8a871cec2a1475b8ada13a210ac6290e9a08523acc4351e65104e6ec84128b3b18a43a6859c819b22b45808aa1019a05ba3abc4930c3d1d5617786f286b314dc1ac4195947e0652064c0c9015e04723a9c66d09290d661ac811c8d531a94276451b8de60c1c28d41978d52065a3a3c6d7173a115404b83c28cab3b6432a44cf9dc2133a15cc2b90bbd195633086550ae610a2330ced917363bd432a86a50cc210a23a2c5df0581024e2f38710811b024c04683de8e831b9c6a3473f96522a0a267c5bb099d1cf645480c68e6b006415c44b5864a110425a47338ffe1ff4309437b86f60f02397c1fb09f91aee3f586ba8e2b2e74176857d07951aee3f685371146184a308c65300950f0e5ce82ed0afa0f0a23ccb951662012c0a0861108410a861508b9a871f0e3c2208478834f1aec14f8715034d1cb618189d10e251ca64548094804f2c0401347218b0e15dc21645819dc216022f3c5e717291456249851485d30e24174471f973216cc36643a79dc60e9a38cc85910a60952166c2cd06f11c2e4ad8957084d1b96256844113e11b7e38c8b9a8dbb0d4c22f8482899f160c267845f88be3bd236bc2fd022d1536473854c857b157441b82bc85232e842c882908d6f16c424984fc88e3091423844378e722cb457986b68333066421b8dd103a11b365cc80f7055209520a8c15117251a163428b948d2f10a46e885848d0b1c5c1d846118aba1842341c30716460c32209c3f90b8a04ea01ac4d7006a17fa206c4b9081a104c359406380c61d1c3bf45f183a210a22e9cb950cbe2cc4010413b827610dc6e8858488c30e642ef86971b75067e230819e82cf002c1d28463070e059a0a1c3cd0285133e78884ce89db3c4427644839e22120a2e4cf0f09d90bfe34182fe8b771a0c77d45a58be20bfa2c0c5f11df5038e0718e18874b038c70d400b81c6002a1cec5d307390e8e2e983a48733174c70b419983320e62105c199074504ee09d83988177082c5cd40438356010a03ac075017500be0178b928a2b0c7436b445380d216ea118c2490b9106b60d68230841b08345ca426784ce2e4a1d5cb0107550fa62c08b9887c30c641f0431f89361a1217ec31f07d1092e1258ba08517114c145401985fa0062088c06d022106be0d78b9a846b290411a419f88c6067a0b3c41b02cd067e2d2816682f7067c6e8817a833f002c7058e1908c614540cf42e591c20b9228acb6d1c9d0f3609d83a285cb189c17243879c420ec43664383902214520d4c3870e1506260d48189043105f61c1817c86d71b7c36e891c836b06d41e6427786d609da1eac841080d0d8e5ce838906c50cd65c882e70a1e0cd2026c04d00920f5204ac09512391a5e2b88b928bef17dc35245af97420e6c2d7842489cb1a8c34b8254886b1a94272845f086913c637284f08d170d2404686f08cdf045c02083fc84f3286413c4345947e0d12334cb490e4117ee5c982190cd206322d1c31d03861b5a133c06b04cd1026300866e8693168c36142118df620fc2044165972a210c1a441518422))))) (q (q (q (ReplayFast.packedGroup 6 0x2e741c48b6d17322c04053873915ce28a405285b717361154006862f10b20aa4039849f0942017c17a82bd001e00743d9803f11521a3c38d407396da2e64580804d14aa029446e85b7001a18bc42c8a2916c22b9c1d58b5d0ee20c3c0398b6d1c9e0f345cc8b01014e013452a80a50b6e003431782a91a8e374420983a5070e106c5ae8ff710b228a45b088a9015a28a44f489ef068208e406c40ad9ed202b43518239018d02b67958ed902f6123414c8dd116da2e6431782a91a8e2e7416e8fb91dda38841538e4f02a6382c6dd8e150b0a16f43958ee1090e1954799846b034a1a2423f83f9026a00441d08fef1f9e1d3a039c6b5055a1d4a01fca290b5a02dc08c401d899a14dc265804b02b60cba007c8dd14522c0403c87290c4a16b4168400d97362db45cc80a711ba2d8457387391602013452a8b9d049a093c00e84f9093e13ac17982f506d200fc00782ef001a187422984371502045449e894112861724247401d973601342e388dd14522d845808b9d07122db45cc8b5d061e00745cc855b049a0bd408484f0803b00743948625037e113c11b866d0ab224ec49f80bb092900765808a2911ba2d84053804d14aa2d74187855b16da2e642e38b9d173611540528389003a2b9c1d5877111ba2c045ce838913d201cc0ad804b06de15743bc81550d3e0f9c26f824280e727bc4f48739065e0ecc2658503031500767b480d1115201cc0698b01145223745b080a7009a2d741878b6d079a2e6c2ad81c71ba206447fb8f2b1db205ec7278e0b01c60e1c20d848d053216dc16e8fb900e22e7415388590e820b3c6dd8fcf00be10ec2c280ad0039034e266871081a32b9c1d587710e722c0435a844f0aba012c0ad865109960cba05dcb290b9102b65a48f3e814f2e741c48b6d0afa2e6c1e185b7015a2c045b68b99173a0e24026849b09322e6c51488dd16c2124c52a8b5d061e0f0c0ad82f50b8e029a056c11f0c35029e0a08b010096299c2ae80c71152113a026cb6516da2e645ce804d048a16dc0f4404d96ca16dc5ce8b6d1732013403a83cd1c420ec40058389054e3cac7278e0b01c60e1c20d81c5014e3ee416e8a3f015a191c21381071f9e15ec2c6843d05de2c04052862f05520a746a38b9b1db206c422a85a51ed20a640578ff71ba2104c70a85bd099e121c33a849707f204d400883a11fde1d3c344854f1e7e0f741e4815b004102be5cd8371173a11540d780bb07820344042846f022604b2056cb9d16da2e64026824d049e045c5cd40a796da2e645ce804d0a7e122c5cd40a583860ea2026c5b7173604fc5738739147e28a45ce8b6d17322c041c483cd009a1a8c06f80a5173203ac7b480e701be1a8c5738739147e3ee45ce83890b8e052400080a7173a0b7c22a88dd14523cac70580e3070e38841d8800b1c9e106c0e2848d05322c040388389054e2d2c2ab81c7041e0f5c16b8b5d16c20c3c21d40a7885a0c1c5418aa515562a9c05640a5884e041c5a58a830b9a094442c8b6105a208e4312884506f20ad431d404d973a115409f8ae70e7228fc7dc8b6d173201d41c480a7173a171c057813f009a2c0451f8b4b0b9a155c5b68b99049e09342e38b9d08aa2b9c39c88dd145201c41c4832108720bec1e8860b041e0bbc0a481c1086e2a0408a803f154a0f9431484530dc201cc54885ad0b7e0b441ad85c8809b3da42ab81c716962db45cc824f049a171c5738739147e3ee446e8a291e560f3470580e3070e38841d8800b1c9e106c0e2848d05322c040388b9d054e2d745b0830f0876070c0fd8ad9014a155c5a58b6d1732093c12685c7173a11541c484cd0b7e1a7c2ae804b009a056c278832f029218845488452814b0de43128729037e08dc33680a5100e0a3c34f40af87122db45cc842d060e23745148b0116ba2d841878164814f191c213827d020e15ec5a5858d050e116421e8a8302b60bbc1e480d107ba035479f8233154e2a945b68b9904fa1164144855d1602017c573873914520f3470580e3015e1ecc1af81c30a962b64295871901a6029c333821503dd0d7e5b08b5d16da2e6413e82891b762c0402f8fcf15ce28fc16e88dd14520e1c1e68e210762002c727841b038a2e741538f2b1fee0eac1d4849d02aa374438c82a911521ca40c88d470e223b642c2844508f60072128cb99093a070c3174239954e2a942228372815b23745148b0100e22d745b0830f08420d2c11c835f0ca202b4128435f86b60d7a23dc9ef1ed1113e5738a3f16020eac1d481550d3e1d4a21dcfcf0b8e2b9c51f82dd11ba28a45808ff707561dc46e88191095e1cac2438675092e0fe409a801107423fbc3a786890a9e3cfc31a8671004e060c456876f0cd2201c31287110a3e2a9c4dd85c8827f2e6c5ce853f173a0e241e1815b0b8e23745148b0116ba2d8418788430095035e155847a81a32e74042844f079102be2ae88dd14522e6429680d1087602bc09f876b1596189404a862f06be035c42c82a90b5a1b52245c24f049a122a234c32108d1159e5cc8bfb1ed219d424b83f9026a00441d08fef0e9e1a242a7838d1e7d14f62da853c838f2e741c48455013615ac2b381c6879b17cc1e68dbb0a76351a2c5c597033114b62ae82890a591116333858a86570cac22246379fee0e820dfc0710d3605540df41458e9205142e381ee8717) (ReplayFast.packedGroup 6 0x107a021cb9b16da2e640058b9105121374021848b05fa09f4072823080872d845808a2916ba0c3c0058b9116da2e6414481ab1736012428e80070d4e191c2e3865f08f100fe7a3838d1e7d00d6514868f0bc100b60fe8170800f23745b285b7006a2db45cc802d01ce03941798006805b2db45ce83891732002c5c881ab17360a241f48b6114aa0be422a8049051614ec28682cf02a61a7c15585c7049a093c2ad8561099a01fc3648517015e02143868b2d041e0bbc19e83fd0de618840b6862914522c0437580270085001e5b68b991f9e03ac7b48b9d00162e440d58b9b0d463cac76c817b1c9e0f346de853b1a8e04ec1d2828907d20e1c20d85a50532295417c82dd1f721154024828b054e15c47fb80070ab615dc31780611c1621641558e15066e04242de8403099e3b84243851b01aa3cfc77688ad012e0974580837108de1c44382812c800f2db45cc80e701d63da45ce838900162e440d58b9b0d460a2422a828b00fe026c28b8007007e03940738b9b172201241448273029200b401d8045005e077a01fc62f00c20c340d1846f05562e7422a80850e1a0f1c1a18102800f2e6c5ce838916da2e640058b9105123fdc7e78f2b1db205ec72783cd1b7a14ec6a3813b074a0fa41c3841b0b4a0a6417c82dd1f720a9c7768b5d000e16341868e0b0296034c01f400796da2e741c48b9900162e440d58b9b14520a2403f85170d923cac76c817b1c9e0f346de853b1a8e04ec1d283e9070e106c2d2829916c2295417c8fb9051615c40488fcf05ba2e741c482a71e5636f40a581491c16133c770803b090e146c06a870d1e7e061c00382750ddd0246317806110b21c3411c8754808719cc1b04035816e16dc5b68b9900162e6c51f8b9d00ea0b7476c817b08aa2e44024828b071206ac79583cd1b7a14ec6a3813b074a0a2472783e9070e382c20d8e150b4a16f414c84cf014e02447fb84fb0a1e00d426b85ff061604e409281bd048e088c25e8859055604241f38b4b0d0e003c08e8127066a0dec021409196da2e640058b9b05f20b747958ed902f6393c1e68dbd172214ec6a3813b074a0a241f483870836169414c8b9d1c1638542de84cf014e0a9c0758f6903561a8c03a8fb908aa0124145809103520d1c42c82ab053a0dc40848fcf080611bc28d812d1e7e058412e409196da2e640758f6916da2e640058b9105123b6472783e91b7a14ec6a3813b173a382c70a85bd17360be47dc8f2b02f60f341d283870836169414c82a7099e0b740898b6d1732002c5c881ab05123bb45cd82f91f723cac76c817b1c9e0f346de853b1a8e04ec1d283e9070e106c2d28299173a0a9c7058e150b7a133c24386751dc2388416e80911ba216143308f3308d61a2423f83f9026a00441d08fef1f9e1d3a089cf3f1f9e146a069ceed16da2e640058b9b05f23ee47958ed902f6393c1e68dbd172214ec6a3813b074a0a241f483870836169414c8b9d054e38542de84cf090e19d47708e2105ba06ac0488dd10b0a1984799846b0d1211fc1fc813500220e847f78fcf0e9d029e0758f6901ce0be47dc8b9d08aa0e241538b91051206ac323842500fe05247e7850f041e3fdc05340b78b6e3cac5cd8ed902f62db472783cd001636f45c8853b1a8e04ec1d28b99059e0a8c1c3841b0b4a0a645ce8075051606ac28682ab066e0be416e8fb908aa01241c482a7051215c413e8e0b049a093c0a580b70e563b8477684871dea1a94799846b01a606940ea847f022604242348f690cca3f0c2448fef0a9a3fac7e78fd682272e4414481ab00fe3f3c28780de82132e443688bab0a2e07c2076c4cd147e009c0c18b490c4a132c1e980ed0c09037e3a78ff70949035e09385bf09721bfa06acef50d4a3ccc235845d01a70ec4710844306061a5c39d40d18b9208e205dc2f5029d02de5cc81ab022e06a417e80e5029d02be5c88b9d07122e640d5828900fe145c024828b0a1a0b3c155870d010a0bbc0e68390815b28a43478304814f146c1ee8f3e814b27142e44097944a16aa048c67116920512039cf3f0a3501364288406803b2d2420e400b80160a0c00582db05ca19ea005cb6d00162e64122854905462e64122849c80172d94005400d8a6a035a005cb9d16da2e64006804d14aa0e24580801d014a16dc005862f05560a74053849f09420bd413e828d17361b5c048809700e60c1c2bb843d05de02ba053cb6d17320034580804d14aa007405285b7001618bc154885915ce28a45b083ab16ba1dc405386a304721bcc06380d9122e1ad43368644814f3cac0268a55173a2db45cc800d003a2c0405285b7001618bc1548b9b1db205ec72783cd1a8e374420983a5070e106c2d2829903623da47fb82dd1f720ec471082a702a6382c6dd8e150b0a16f42678ee1090e19d47e7805f092e0fe409a801107423fbc3a786890a9e11ac79f8f330dde150c5568735085101ce1e2824a80172db45cc800d009a0934127800b093e1b5c5cd400b96da0f3470580e3070e0ec4710800b1c9e106c0e2800d003a16dc026855b15ce0b747dc8b0100e20eac3b88dd11fee2e641268b9d049e0cac7b485c707120a9c79583cd17363b6436b81c70b4a000427881911f9e0a6435a85ad02b612bc319803f899e3cfc1fd8394803b2db45cc800d009a126c24c81e117350036038804d14aa)) (q (ReplayFast.packedGroup 6 0x13d436040bb8ada053205cc3991c5502de5d08b23046902ce32c86f70a5d02be05c8608814f029c5cc40a58cbe3f8c7f28137053e069c55c88110b32199c05283f28157290459187b516820b32054ce0b0661029e33b82a904fd026e79f82a702b9025e32980c281232aac169407f8d0e02b203eca250a3101de5528aa70b9213ba02ec301156e0172039c0cd045a0bdc074405d8e0e0c0202dc6f9017d01260d5831b00d203f42c940438b62010a022c3e307e210b2021c4930b4500fe07b838e80770204799402d870a16e425a402b9db21d8a003c00716ca2e82007cb651741001e46e80071735002e25b84b103d9001e5b68b9900162e4414480070b6e0fa2003c5b7007e2db45cc82fd007601140058b910356003c0158007093e1284016400796da393c0058b910ae236f429d8d470276001c6e885850bbe16f4580821b043e10545b282dd1ed23ee41e683a5070e106c1d881671fee010c3518fcf00be3b640248a2916ba2c045b0876f00b62a9c55289f301a1012679f85a51dc216ec36e851b06ea150c7108d470b0a382c21440439602002c5c8822307ce2db429d8b99051206ac34f805f015900ae01f804500763da45b68e4f079a002c6de8b910a76351c09d8167074a0e1c20d80070092003c52a8b31173206ac14480b31db216940fb802b05de00f40f8852306ca2a0c43f88890a2e148426b8ff716c23ee4710857114522d746e885850bbe16f477085bb0dba010c351823910b20634017817e80873b845148fcf154a2d840038b6505ba0ec40078a5516da2e640058b91051206ac29d85711c9e0b3c34f82ab1c1608e40fc84290b5a150c116837500e500fe2db800b1722010c111821b16da2e645148e4f079a36f429d8d4702760e941c3841b02ce1234776803b1ed201147dc800f000e15c416e8b6516020f9c20b8ed90e4a0d4c01f80e701ca1a8c179805d1fee3f3c02f811d1ba216142ef85bd003a107a01fc00b1722010c10d8223008a0f9c20b8b6d1c9e0f346de853b1a8e04ec1d283870836059c2468eed000e2e640d5803b1db21c941a98b6505ba087c20a8f6916623ee41d88e2100920a242b8869f02a6382c2e3814b1ba203b4770858507f619842148675081a1cec344830308fe3cd401f86651f8612247f7854d1fd63f3c7eb401d929a0072021cb6d00162e445cc81ab145214ec0038045166201240078a55051207c40fb80b30a460d9443f8a8316c22c045538aa516ba05a402186a300ba08e4068801b186e271438186be808728a45cc82890d3e054c11c85c70b5a12543a585e906d500ee003804516da002c5c88b99035601240078a55051216cc075839b0e0217dc224869f0b8e0934127865f08720c8403b8201008600ec1a784cd003612041aa407796622e440f881f70166148c1b282ef08420d54408848108e501165b6800b17222e640d5800f0da612da021cb9905ea16cc1ce8656803f087c10d8221043a007a007c5b711ba2d94007402d81762e62007c043147e2db40058b91173206ac5cd828916c2003c17e80071662012429d8a29005a2e445cc81ab145228fc5b082fd00920a2429d85c7049a093c0a481e5049213dc16c82ef0c0a02cc55484b9024e132c31280450d46170c5ae816c808b2e640d582890a761a7c01a402d8c5e09f442c86a316ba08e430282ef008a256c0f285d1069a2a0c1b2802d0c8501160038b3100162e440248b6d17320a2451f81ab04fa1a8c3178859145214ec5b08b5d0472181444482ef01ca2c0421384f71696185436b8aa1019e17341b18917158a02a42e1868d028d003e003804316622db40058b91173206ac5cd82890a7628a400780e70d4628fc580805d008a256c1cf838903ca0d1c092885906c6189c03180ab1146006c08e86c907ce088c34c404596da002c5c8853b17320a241f481ab1452003c351805d160228fc003828300ee2db40058b910a762e6414483e903562e6c514800f0d460174075800716ba2d84580830f008628fc76c8e4f079a36f46a3813b074a0e1c20d8eed0e4a2cc47dc81670b4a38842e3814b1c163b841ed807f0a46143c00d8ff700fa19746e884210b0a0d94330864306ea086c7e7804480ff2db45cc85c7000e2cc40058b9100920a240d5869903da1d84111836507ce079a03bc62f084e21645a582c50b9a0f4c16886270559017631286cb046d011603e86030502121c2b3400f80862db40058b9117320a241f481ab0a76054c34f85c7147e2c042668045160228fc5b08b9902a6171c144869f14522d2c1bc8625001e08dc3a5893f05622d740b44045808a3da41cd842500162e445b68b990356054c2e3828907d21a7c266824f049a0b3c155850d173628a40038b31009214ec2248439064211a432f84d100ee148c290851700362eac04a855f00ba22bc29e407794520d4434782cb060901165b68b9900162e44144804303562e6c024800716620fa434f81530b8e03b42668a3f05ba393c1e68dbd0a76351c09d8167074a0e1c20d8ed90b4a3bb4392814b07b63ee402285230a1e006c7fb80771f9e107a022cb6d1732002c5c88289008606ac5cd8049000e2cc41f4869f02a6171c07684cd05ba393c1e68dbd0a76351c09d8167074a0e1c20d8ed90b4a3bb4392814b07b6093c12682cf1f721a64111820307ce1cbc01b8ff71f9e) (q (ReplayFast.packedGroup 6 0x14e401d8f03002e0a6a078c3a70eb1037e24c839f07c102be5d080f301de19e4323830701e218ec05783ea803b00745ce85d2817b1a3c13440a596620652041ca3f003500765b78a3f003a3da45b28ba11ba234cc6de81d10316082c1d28b93172215c40a9844b1c9e106c0e28b9903562e744fe865f1e522e6c2ee868f071a3cfc080895b010614740528e21076210bc38b82ff008e097c06f85c71c16034c39d8171017a0ddc0e585830066153c6a3868902ae076429c8f470cca0b7414b816d1f9e06a409a40bd96c21a3c4fe865f160223745148b5d061e11e459880bd0ada10843618731060204f44518062808f2e445cd851d1eaa04a44b78047043e053206fcb9d0cbe2e4c4fe8b99172206ac5b2868f0202256c041872316962e445cd851d01be111c37c86f716020de206fc4b7098a0ee2052cba108e21d42041cb6517422e7400e838d1e7e3da46e88d331b7a07440c5820b074a2e4c5c8857102a6112c727841b038a2e647948b9b0762037c1bb8083048a052c71082ff1c16034c39d81710b0605a47e781dc81072e6c06f837707622d945d08b9d003a0e3479f8f691ba234cc6de81d10316082c1d28b93172215c40a9844b1c9e106c0e28f291c1604143a28e210e2e034c17f873b02e2160c0b48fcf03b9012e5148b9d017a2d8459889550d1e27f432f805b014a012c21085750e620c0423a813d0106170a06fcb61173a2cc408089550d1e2e4c5cc8b91035627f432f8b9b160223745148b5d061e037c2e380bd08420d94398813d00c6228c1808475088e021c32440df9a66082c6e8818b074a112c6de81d117262e442b881531c9e106c0a183b11f722d945d08b9d003a0e3479f8f691e52382c3a287170e5605a433a81051c42034c39d803b1e8e118c3448fcf01bd04165b08b9d16621a3c5cc81ab13fa197c36c83e904221574285858900a218ec37e801b14e206c42f54101803a2e7434789fd020100764f4801c80971b245ce80bd16c22cc434789fd0cbe029423c804b084215b441f8a71045e06c40de40a5901e204c4068811037d00765cd801d17262e445b28b991742029402481490002171c3478b9d13fa197c59880f1017a0c04361836f16ca2e845c88b991452078c29b805b0c0203dc0fa40a597262e445ce865f13fa2cc40788b9903561b34514868f00b614dc58082f100aa04ec0f1855d055a094c31388590dd21fe4014401d93d228a45ce80a5004e00745a486710c4a03342a940a596c22d745808a2911ba0c3c05285c703c502967278dd11a6636f40e8818b04160e945c98b910ae2054c20d8f2916ca04141d88e21085e1c5c395844b02863cfc0b48b9d173206ac4fe865f0d9a039c01d8f4708a207547278dd11a6636f40e8818b04160e945c98b910ae2054c20d8f2916ca04141d88e21085e1c5c3958b9903561b34073803b1e8e1144514868f00b6351c225814302d22e745b08b5d0bba0edc0528e0b1f9e00ac21f85ef03b2125c0b68135002205ec11381c901220b520eac2f11e7e2e6c7dc81a51db207547e780de83c72e7432f836f0d1e27f459880bd081e03c421083010e6229c43618363010e1ac20eaceed1e522e740ea85ef1ea615bc396843e820b2e743478ba1173206ac4fe865f08e21b641f4855d0846142c028856d08662e742388ba113fa0a442c8801b0d421b242cf810483c32e640d582a304c20fa4348855d00b61ab20efc071042e28fc598821306760ab40d6818c83bb3ca47dc867501be1a242288f470a720e9c76c411580e227f42c781150cf5073e0e781e308cd07364fe869304b208aa0e5c24d049e08c2009c0130549071e200803b9dda00ea094c129082a1be40bbc177088d06fe5ce865f147e006c10381bd973a2cc451f811d003622242f589c30629037e7dc82dd01bd06c65ce83ed061218f20d7c13d0cc506b64218256829f3b640a741479db2051a0c6c8430e7206320d4c011044e05ea06fc49701bd063e0b885830a9e1a240ec85470a723d1c3328227094605b40c7813483231be4345412597222b9c34782db16621ce4092418f80220b740bd418d89a60d620abc1ad02fa3b8c0ab418b8416162c5c940e19fde03820c1cfef056505ee7f7863682e33b8c2dd416d9fee0fe20b4c29908b505961a9848482c3120c242415d873208920a9c5df0449053e21a84ec828f10d479a40bf817e2e4204cc0991741040e0818b94817b02f45ca403f8b6600fa0a2c35d1729045e08b8b9a80eb01d45d04141822637441cb846102822e4a040ceed1a66082c6a385dd02260e946e8839708c20894727841b0c621cac1ba8f2b0102174c0734143838a12320a0c2c10b8a0c6201bc477027500561068b9b002a00dc0ad83ae81f703ec59888dd0d9e197c0914055973a2cc44aa8054827f1394233855d027727f45ca865f0c760f64028818e826f0b9c18b41259722210c0e5864d09b2077208fc58f0229045e19384b282132e444218108822b181c289411382862e4a032c0f300c904263b885c0820719642f240d39726374406940ed89c6111a075cfb905ba09da074c85110ae0992073cb91172615c46e885dd1a8e36f47278d331c1605f2059c6670165039679f82a70a9d03566998d470bba0e8a069c5710be1034679f8392819f2c0406340c38df2170a05fc3490ada0a7c1968659043e) (ReplayFast.packedGroup 6 0x642be8b6502f20e2439185c7147e002c4218b610d1e2d740818b011452057402f805b1676047438883e70f42245c2d040b990862d7439c8ae7147e2d8434789fd16620b6c08a86c709c2176a005ca3f1732007400a801917222e4c5b2857d02f2002c2c3858d16962e6c0d5828b00f5002e5cd8b9101be0e2413587230936093c0e5866f008209b4005408193fa2d843478a2900b62d740d380be80f72e443478b9b160202440ae819d00be157422684ad06021acc3ad8348805f125c0824019803a0e245b2807b005e006203dcfcf16c228fc5c88ae716ba018c00e81251e5634cc1058d470bba044c1d280a90896393c20d81c50762039c7b48e0b1f720a9c79f85dd1a8e34cc0a0871705fe097c33a81290d1203942678ed880c71ce4421868f00f201ec30686f904e21b144fb84ad02b60cbc5528aa704ea17242a882c907a900be57388430d1e2c04514805b0756017c3c1877d07ce0474011c3010a01006651f80150d1e00745cc8b9b160228a402d8b93035602046de8015172615c45cc81ab14522c0451f801d07121a3c5cd8b4b00c6049c05983bf0cce1bdc20588590fea1ffc378860f020618a448b855d0b2a031c017824100462ab4126801901821762031cf3f173600541bb801d1a66082c6a385dd02260e945b280a90896393c20d81c51ba2129c17f82a71732382c0be817102ca31147e7868f1452016c5808a3f1f722d841d884cb0bc61c4439b89170b861bec37e837d00362a0c79583070b0605e40728e21034a055c0318128810300a41bc8859186e1bdc378891715422a5c3998aad0fe6006406b40638a72026a00ac01d00c62e640408b650afa05e406d8b9110860e247768f691a66082c6a385dd02260e9422580a91c9e106c0a18e211b7600545a5815c802b393c00e8d330416351c2ee8113074a02a420d83b101721c5c31888431f9e0a9c79f87231c16171c06a873b0a8e05842e981031e5600540c740db803a018c5cc8b650afa05e406d8117108605763478a2900b62c0451f837908be067208bcdbd01b6018c5cd851d172615c45cc81ab1a66082c6a385dd02260e94225801d071202045b280a91c9e106c0a18fcf1ed21a3c514805b16023bb41538f3f076228fc02f809106f2382c29b83010cb202cc18c85c31ba2102c38b862702fa18c407e85471e561c540b0818f095a05dc20b40db803a0e240318b650d1e28a402d88dd1696311451f87230b8e045c4218b01068a040c3be80da822f2e6c0318b9316ca00741c48b4b0e462e641358499029201042e38a3f188a06ac3478a2900b62c045cd851d096e002c0f9855d0446040c06dc3e70bc5018e0408f690d1e28a402d8b01172600741538f3f1a66082c6a385dd02260e942258b611c9e3ee451f8063172236ec092884316ca2b9c0ae8f2b16ba374420d814304be19d40d48d330416351c2ee8113074a112c0ae8e4f0836050c46e8b6116022d746e8834516ca1a3c59d80db1bca0b1c3bd811683533f3c1bc81290a161a244fb80e50352129c39541178dfa27dc1a440639f7202047b48a2911ba2c045c98eed003a0a9c79f8d330416351c2ee8113074a112c5b083b11c9e15c45b280a90836050c5ae830f1ba2382c0a087170c62018c6de82e503be3cac12f872b0cea03943448fcf0251018e2ee8d471a66393c2538a3f05ba3ee47b4868f1452016c46e8b011dda00741538f3f1c1605f42a3814f02c2039433a868908fe05b4080801102f611943328f4700763cac598866301fa25c44bb806301660c2413d40db9c163ee4776801d054e3cfc2ee8d470762393c69983190e2e18c40be8547029e058407286750d123f3c09440818d1e28a402d80e7003a2e6c2208b9916ca02041488117033901765b28b99003a15f45cd82ed05ca210c46e8b0107122d843478b4b188a0edc51f826b049a093c24c867903820c845ae89e90d02015c33d88a90682031c22980db00ba0f942b6843081cf2e4446e868f13b627a402b80e6833b1a3c514805b16020e245cd8a3f00be14dc0488379060202cc33385c30816067431383630e29045e5a583b704d6093c33c8116810334cc1058d470bba044c1d2844b003a2e4c3478a2900b62d940548e4f0836050c2b88b990356237477682a71e7e0ec47dc89db13d202041578e0b1c4214a438b8631037e36f406a873b0a8e053c0b080e5034a3744015814701363f3c09441bf80ae28fc5808843068a0554285877d09be1d7207ec65f05062cc41b182ad095502064f4805711ba28a45b08b0116ba0c3c4ed8a3f17261a3c02d8b99035603f402f81bf0d1e2374514805b13b627a402b80e7010106fe048837900520c04333850b10b2170c2ae862707d209040ce852481cf28fc5808843068a055428588a90e21020600e8b9314522d9472783b11a8e382c69985dd02821c5c04080e50416044c1d280a908363bb43188dd11602017c7e78fb90896050c2b882a71e7e36f4073854702c20694094809b0076051c795802b0cbe2cc471087fb03c106f618480b3023901ce4568b0102222d24161807283632e6c1c180b308161c520d6c689025106a639c85cb058e142439f40a5835a02920a9cb65174105365ae8b6105c62374580884306921b144e986590ca6132c394815482533ee416e847f0e9e04160b6817b002204065b78134802f)))) (q (q (ReplayFast.packedGroup 6 0x13427e4067810e197c4fe8843039a025c06e80f90ada019c315408785860d0408a407993fa255408f813c80df166c1b6809080db2d2c5ca8b9d0cbe27f402a8b310b9e18ec45187310b1e04ec18a8a5d14d20aea026c70b05d500be172867a8017002c5ca40279602031a00ecf3f054e01341bb816480172db400540139732093c077825480172c04009863f003a2e44038869b021218d433d806f147e17f4455884316ba1ce4573800b17322e4c1548b49068a0ea45b087091542184c5528a6b05c629943a680270d72017408e8537031a196433587f307e608ec1324027972218fc084867b11562d24309874d147e01c431a869b0bfa2a84532884316ba0b8c5358aa50e121ce45738b930552009c511808d005e08640c686170fe608ea02ecb91013e023430682b6807f2e6c28e81750366135419f401d802628fc0058b99001e2e6c02e803300da00044b088e5115617f40a480cf14ca29a45b7801d0016004c007805d17362e6401f8b9303561a3c2338b5d04f215745808a3f00162e645c982a900262d240678aa7154a06ac3098b610e9a0b8c5d685510d720d2c11187f3080d01b65808b9300ba002c5cd8b99003a004c00782a911ba01ac0d5828b147e18fc5a48a23115a11b4377822d02d61d345568aa5154e163c35c815116ba0874110853506ce04dc25c81270996188c494893b014619c42eb405d97262e640d58a3f0026003c31f8b490016009c58088dd144622b404a86ef045a017c1bc85370cb201b404583f514ca29a42db805c80db1c745308a5f16de017631d82630841016639c8ae71602210c0108a830cb2194c2658155013e0234208404d9dda058476c857e803f3bb42a3814e80272e6c005801f003a01340098b6517422e6442188dd05ca01c401f81af00da00745b28ba10afa0e2446e8b0110861a3c1a2805f005e01e430686f9032e09c2026c01310862b9c5b0801d02a60e2451f8b5d00c61a3c58082e50756017c29b802f0cb21bdc28586c513aa1dec02b804d0cf614240cd402f9602017c29b8a3f10861c44454802381be055200fcd330416004c6e8818b074a112c00e8b6517422dbc0548e4f0836050c5cc801f0afa05e47108b5d004636ec0e88fcf1602210c5b082a71e7e0ec416e80b900be3cac12f805916022d9400e805f017228fc5b78ba10afa2e4c5cd805d0bda276c048802e80b33da403680591db101b61c4868f173602cc285840b095a1c5202ccf2b1dda0a9c79f8229085e1c5c395857f01ca1a240ec849702da0404008817b044e19947a380171c1610a2017c15b0179008e00988dd05ca1a3c5808b6114522d7418788dd1602210c51f834501be1e0c33d814d0e79007e00e801316ca2e841c482e514522374580884316c21a3c1538f3f0762393c699820b1f72077c51f8ae716ba0d147958dd100c60c3c0c583a5089602a420d814304be007c5738a3f1602210c3c1814d01be1bcc06c867a803f36ec07381d11ed219d47e7805f02521a24072872b0e2e035c6f2857304521dec0114013801600745cc8b9b1722004c5b28b6f17420e245c982a9083200bc019801e805f393c5b7801d1a66082c6de8199074a2d945d080a908362e64009857d02f2059c1d88e2100162e445c98e0b0a521c5c17f8b9b035603a47b48fcf054e3cfc776863101a61cec2a38161029e039434481d9005e00745cc8b6517422dbc009800b17222e4c1548389173606ac0748b0118c22d845ae8a29061e10643318971016627f432f8a2916021a3c51f80fd0242189c1e789211696169c1bc402f9e5600ec7a38665044e0b74017401f83960262009c01d016e0e24699820b1b7a06641d28b6516de02a42258e4f083607146308b9b17322e441458a3f1f720a9c79f800b07622c040438377007e11f47b48fcf00be2e4c154806b02b2382c6e881d101b61c5c17f8059158a004c347865f13fa2cc4331897700da29f429b87d100a1004e795825f0cea04a434480e50b0605c439d80d31c420914009801f031101667b48a3f1f721a3c00e82a71e7e016476c858102ca19d4094868901ca160c7958b310cc606bc4bb8971081206f2043ca291602393c00e80b71a66082c6de8199074a2d94054841b16ba318451f8fb908962e445b082a71e7e002c1d88b9917360c3c0a18fcf00be2e4c0d580e91ed237440e880db0e2e03d40368f2b010d03d677686311736007400580b7173206ac0748f69160228a45b0830f147e3ee434782a71e7e192476c857f02c219d4094868901ca1cac3548f2b1e023c0c0c3865f13fa2cc433180fd12ee1a74313831f092229fa043c25f0e5619d407281ac80db197c4fe8b310506198c07e897700da021c184847481d32e6415485b301ee0eb438f8419049a0c8206fc7b30c21036e2b88e0b0e89033631f82e5058618fc038869b144a003c5a4868f17362c0445682e500b6033406387270c6a03d437281b10239035e7058744817f2d7431f869b00fb289431f8b490d1e04442a08073115a0b0c28f807d01d202ca005c00b16ba28943478019947e2d24580805b017e00641bc40c19b7a17746a38e4f1a66382c0be40bf947e2d2458088ad00b61bbc1bc8669137601da00cc99f0165002e0058b65174100560cb834880172dbc5cc801d003215f45b28179002a2d2c005884302b9005600a8b99003a) (ReplayFast.packedGroup 6 0x2e445a5849316022e744fe865f0d1e187c0058b9b0a1e28fc02f84c70122031200bc00b0a562e6c15c867e800b00342c88b4b00162e6c5c88b9517262db45cc85b1002e00d409c8a3f01221a1c0e1806500360c8c0a484670aba001414585870b1a018419b868f1f9e0b747dc80e91ed2393c699820b1c16038c6de8199033e0cc420d83b11c4214a438b82ff1dda18c400e8675092e0a9c79f830107b23b6479584cf0afe14e40728f47013619943a785691fd60e2c0c1813501d603440698554803700345cd8b911726002c5b68b990386001400b85b1006a04e42878b0111ba0a2c60a858d0b0e13f400d800b17362e445ca8b9316da2e642d88017006a04e4002800d0b220ec47278e0b1a6636f40cc8e210a521c5c2e3824d00dd006e005852b1732070c5cd80610a9619fc042812f026604ac22683ff025a22bc1bf810e802f2db40068b99003628fc00b401b800a2e54006859107622e4c5b68e4f1c4236f47058d33033214a438b8fb91f9e2d2c5c8857100162e642d88a3f16020244162804e802f002c3478b4b14522c04343809100520c0442c85c3122e196c3554005801a2d2c0058b9b17222e4c5ca8b6d1732070c2d88b9d0cbe2cc400b82a900ca00d420c8b01000a0c8c0fd814908ce157431d806d06ca1d3426d4005972a002c5cd8b91173216c401a81390386143c58088dd05522e74598865f13fa015451f84fd0d0e0244091800505de0fb409f813b0b8e21240058b9b0a1e2e545148b6106020c3c0764017973a2e4c5b6800d1722002c5cd8b99038616c400b8139147e158400f4017973a1a3c5ca8b31147e2c0400d400d80162e6c5c8850f17262db45cc81c30b62005c0218139093e12840068245049e0524337806904e609b42a284e702e606040c981630c3100365c9800b16da2e642d88b9b002e010c5c8813914aa00d401884a1093e10ac287800d07120a2c0e18061007200f47e782dd1f723da47278d330416382c0718dbd0332067c198841b0ae206843a2868505fe3cfc1538f2b04be19d424b8ed9099e0394344874f01c204d4008838b1fd615a43328f4701e23744060403d96da002c5cc81c316821a3c5808a29007900e65cd800b063a2d941868577077a0eec1b88356806b002c250849f173216c45cd8065097500c60058b9b17222e4c5b68b990b62005c09c84a1093e010c299850f038600d4122824f029219bc034827304da1864018817f09cd00d65c98b6d17222e6c00b8b99001616c40e18043173a04e452a801f96c21a3c5ca8b310cbe2c0402f803500a60f6200bc00b17362db45cc85b1002e124c00f8329064605241748b9d0e16021a00fc00b172a2e4c5b68b99002e124c00f8b6504d5007e0058b9b1722143c0e186b70b62124c46e8b9d13fa197c5b28005003e00e418384250b5e256c331403997222e6c17081490082171c5ce800b0926143c0e185b105d617e44ad8205084a06ec260826d03d9007e5ce81eb0099005e005801709f200e40058b6d173216c45cd801706460ca40a48b650529005e01c82a705ba3ee45ca8b9316da393c699820b1c16038c6de81990662106c0cf848d1dda0ec45c8857100162e6c5cc85b11e7e28fc5808fcf04b6005c2e382450296093c1268e210c620074037856505e604840328d4701aa17743478a290e76016c00f853701ca03f40d28f2b092e00ec7a3809b0e9e038409a801107163fac2b481c9087e3744015401780162e545b68b990b6200e41c486830096127c250800b17222e6c5ca8b9316da2e642d88fcf05ba393c699820b1c16038c6de81990662106c0cf848d014e17746a383190ae21a147768631003a3ee451f81c316021a3c00d8f2b0e5603940d284971452016c15383b11e7e2d8401a8b5d01563b642bf8dd10db6005c7a3809b0e9e038409a801107163fac2b4866503923da421f86411c4200aa037cb9b172a2e4c5b68e4f1b7a002c5c8850f173216c451f81c31602096c7e783891f7215c446e84fd00de013c03284bb098622bc0058a290a0a02543738242809f0e045cd8d330416382c07181990662106c0cf848d1dda18c400e8e21054e0b745ca83b11e7e351c06a80ad0d1e28a4180873b186e016c378801f0a8e374429b862701ca00ac07e81a5028e3cac24b8f47013610fc3a781c90ad23fac1c58183026a2d9400840359452096c5ca855d1092090442c84ef015a00d4014873707ce1fe459d8a83021a013a00dc25b172a28a402d85370cbe006a025cb6d00162e642d88b65052900f65ca87b5076a01fc02d88590af202aa01ccb6d00162e642d88b9b173a00e419483230292021c27c870a80732e545ce8b310cbe002c5cd8b910a1e2e4c5b68b99147e2c0412d80970b8e0914127824d00720bcc0328041006a11e43478a2900b61aea01cc00b17262db45cc81c317362e4428785b1173a13f401e8b95173a2cc44fe865f05de0c540058b9316da2e642d88b9b1722143c0e184fd05d6256c2cd8b01147e096c347804b060204ec154806509760d242ae859505b200e42b6830b0bea04cc058409780162e640e18b9b1722143c2d88b01147e096c5ca8b9d1662197c4fe868f009a127c25080a71452016c29b801a810f2e744fe800b17360fda00dc0fd11be189c2e189210dfa1bdc180801b06f21cdc0858b47167609bc189404d973a)) (q (ReplayFast.packedGroup 6 0x2b9c0008a23115a2374580809500062db451f863f0dde0ccc3888b9314ca1d3408182a907ea17ec2e3824103b6042200ac001017e2e52009cb951722004c0008b9311ba2d745b6803500f9004e0008a2300162e4458088ad00262e4c46e891d0c520aa400a84f302a21d342364015800222b4511800b172206e45cd8b0100262e4c46e8927012a28fc388812705522474236859d04360c440498005002a002c5cd8b9100262e4c0dc8001144622b458088dd012a001451f80930e22049c154891d08da167425c80650aba119c0db8148802b040c15085c703ae119a009cb95000223745ae807c8023000445680cb01161752006c08d0185002600580090b62003a004c00f0ba62e440008009000a2e540058b9b16da00b407d4009801e002c00481c3172500265ca800d0d1e27f43638001129a2e6c00583f7000a0024052400d800a00044a68b9b001627f41fb8b91037200243478a25172a0034000867107060644041400d958e002a004c00b17360bb43ab4005972a00240008b9d129a27f45ca800b1726070c5cd85b1000a14545988209057e197c178868f071a02945c881390092127c25081490d0200da004c001173a158a002c001173a25340008b9d172a28b41c1805700e500060008b65174100060058b9316da2e642d881c3000a000400482a900260044005849303862e6c02188dd049a07ec0068b010b8e0bb45b2826b169615f41c48b950e72210c0818ae7147e0de4306801500162e6c0fd80a30142023c49183df115e019422b4015802a1a3a008cb9316da2e64004800b0b620004002854b0022002c24983890afa12a2008c00b0b621a3c5ca8843173a27f432f805107b201c45b28079015d00365ca80710b8e002c2d8849317362c044218b9d13fa197c30f814500f20bbc17083ef029204840334009800a28a4347805b147e0072000c00b172a2db45cc85b1000a007c00d8b9b06ee003401688430012171c1228103041a3cac7108d33000236ec0cc84af1f72393c7058f3f054e34cc10580e31b7606640cf833108360bfc12f8f690cea0b747e7849716ca0ec4580805f045237440e884290e7605c42c180e50d121d3c070813500220e2c7f585690cca3d1c0788ed8803f0b747dc8005172a210c00485c7041a3cac79f800d054e2db47278d330416382c07180011b7606640cf8331083612bc17f825f1736002c5cc801b005a3da433a872b01ca1a2423f824502060ec471085b116022d947e7805f0e9e08a40708dd1026a0744008842900460e2a00dc005172a210c00485c7041a3cac79f800d054e2db47278d330416382c07180011b7606640cf8331083612bc17f825f1f722e6412283b11c42035439d81711736006c1bb858301ca069400585b115ce040c12683890e720b7451f8b5d16c22d9403184cb15020bbc07f8fcf0856125c7b486890e9e038409a801107163fac2b486651e8e03c476c401b800a28a45ca8843147e2d745b088dd16020c3c00d4009800200145ca87391086002c5c98b6d1732070c2d880090552004c2a580f305e6041c0108659003e2b9c51f8024803f2e540058b9316da2e642d880090552070c009854b01e60bcc08380050002007a012c00309fe017413340239fd61cec0e38568803f2e5439c884315ce28fc00188dd00b20272004cb95000a2b9c0068389147e2d745b080630039000e51f8b950e7200842698a830cb21322000c00d07122e54002884300162e4c5b68b990b622e6c00f82a900ca00d420c88dd02722c0400185c7049a05240fd80010986040c5738a3f16ba22bc0af8711154e2a9430680951436289c164855100461bb2001cb9517262db400f803500162e642d88107000a00345cd850f05160aa420c81c300c2008432c815b0ba6119c0ed81cf07121ce45738a3f087a2a0c1778aad0996000c01281fb09e6136c0c286e3047e15dc2d48339089a04c40d18009175500965ca8b9316da007c01a800b173216c40838005001a2e6c287828b03860184010838909fa012c29585310346021422685a8803f001451f868f1452016c00e401b81be006a00ecb9510862c0412d801b0a6e037a00dc68f1452016c4218b5d005e22a4063871100ee27dc285400d800a2e5439c8843173a27f432f8b3106261a3c3278051016a0652002c00b17262e545b68b990b622e6c5c8800d1696161c2c68c15000a124c580801b003a0aa40328419003e0c8c0fd8293007e290200fc00b17322e6c5c8806505160bb42be84930a1e070c2d886b70c3e005c10e8061050a052418584bf036e009408d401d97322e6c005859117220a2c0e1858d0b0e2d2c51f807a8037002c5ca8b9316da2e642d881c317362e440028b01001a2e7400d82a900ca106400e8323029206d4233874d0aba01b200ecb9100162e642d882a908322e6c032865f13fa124c28781c30d6e187c5b282e1029206d434784670c8e07fc21183070175006e79f8b9517262db47278e0b001a16447108b9b00162e640028043173a197c4fe85b111ba070c347801b064a0fdc04480471f9e0ec46998dbd033214a438b8f2901aa1cec01d820b01c60cc420d872b1e8e118c0cf82ff02d23da434481d90cca089c25185dd1a8e2e745c885710102038409a8dd1002200ac1c5843f03a63faa00dcb9517262db40068b9b00162e6400285b10386) (q (ReplayFast.packedGroup 4 0x2c00085b1001d0006007800b00062e6c000804317250006000800311ba00145a480111736002c001800500120ca41918b6502920032004c003172600145b2800d049e09340044011972a002c5c887391086000451188ad1602025431f8b65001a171c0098ac300220b0a009c001115a031c0b787430192299a004c00b1736141c0e186b70a620014145849305da15f40048b9500020e2403a8045002e115c142821d00ca010406684e8801b002c249853e80072e54000800b0026000c24f84a10c7e003433b80191722210c39c8b93038614cc154806b15ce18e4133801b00022d2452a800b0cfa2e545c888430212007403881190bce22ac00a40198016000c24f84a1001a19dc5cd8013006605245c98b6d0a9500363478001144a2d745ca80190001000e5cd8013001a00045ca863f00160c7451f8b93038614cc09c82a909fa099c5c881090a22210c39c80710cf618d400d869b115610140018a65004d00360008b950c7e2e6c0058013063a00240028a250d1e2e4c0e18533027213f451f8b9102121444421873900e219ec00686350d3622ac00186e507ea19a41c4830705de102c1e5401d8c5a0474567823c80372e443068526802b2e4c0058a550a96171c0818b010e21004e005801303862e4a009cb950026210c0058071002a) (ReplayFast.packedGroup 0 0x172a000c0008b6d1731000e0038b928003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a00800900000804000a000000000000040008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a00800900000804000a000000000000040008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a00800900000804000a000000000000040008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 102, 157, 159, 174, 183, 204, 207, 219, 229, 231, 235, 251] 0x80008a00800900000804000a000000000000040008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

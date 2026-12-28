import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6a054)) (.fork (leaf 0x1622b45282d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3a472865)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1141f7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c63857)) (.fork (leaf 0x12622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e88d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xce595242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f636c5d89b)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10114b) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc6d8623e)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c437831) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb6565234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x19623c45883) (leaf 0x132834))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4246)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x102169) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc5588f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ea1b)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15226444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140850))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1722dc5a8b3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1422744d895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xca58d240)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x10d197) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xba56d236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd95ab248)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c6584b)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x1da2f45682d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1da39452865)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc157b2f4)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1d239c728e3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18628c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744681d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x122894)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1de39c578a7)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea35462855)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc8589310)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea35469895)) (.fork (leaf 0xee1cc33857) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc4d82302)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c668c9)) (.fork (leaf 0x10116f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e195) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb4561234)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee35c63857)) (.fork (leaf 0x13623445883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457831) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x123896)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2744d88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x121812)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1131ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea39471865)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xdb5af24a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x73066)) (.fork (leaf 0x1da2b45282d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc05792f0)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3646b857)) (.fork (leaf 0x18622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xcf597242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21b435865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1662ac51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a228448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3945a8a5)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc758730c)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1d439833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac2582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5582f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x110a1f)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb355f2bc)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1922a444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e22c457891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a473869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd2d9e33a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3446788f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1da394668c5)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43a86d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x85)) (.fork (leaf 0x1762bc5582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x1422644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbc5712e0)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12581a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x114a27)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c69853)) (.fork (leaf 0x10a175) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc558a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11e88c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb155b2b4)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae34c63857)) (.fork (leaf 0x15224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd159b244)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13625449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1622bc568ab)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x120890)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023f478881)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d2394718a5)) (.fork (leaf 0x16e27c4b817) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb956b236)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227448821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c45782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11f88e)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023846f8d9)) (.fork (leaf 0x16e2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb5563234)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd4da2246)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1111f7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xcd593242)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45582d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d89b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdbdb035e)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1b235c6a8d3)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xced96242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d4568a5)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xee19c2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x15222414809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc758723e)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb6d66234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x15626c45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x20230440841)) (.fork (leaf 0x16e2d459833) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x13e25c4781f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4346)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844e899) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f636c6589b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21dc39837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc357f2fc)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10f1fb)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16a2744a815) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb2d5e2ba)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c63897)) (.fork (leaf 0x19226444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c457831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd259d338)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13625c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba354668c5)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x104a07) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2844e89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xcad8e240)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5)) (.fork (leaf 0x1762bc5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbbd702de)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x1722d452895) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd9dac248)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x102175) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11e80c)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae34c63897)) (.fork (leaf 0x13224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd0d9a244)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x12e25449883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x120810)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc59893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45788f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11f80e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x10416f) (leaf 0x12a824))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13e2644b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb4d62234)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15623445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4568a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd45a1246)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1942682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101f7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a62cc49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3783f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x121892)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x4e01c)) (.fork (leaf 0x17a2b45588d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xbdd742e6)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdbdb024a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d432855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7506a)) (.fork (leaf 0x17a2b44682d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239452865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10c15d) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1be36c6b8d3)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56891) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x122814)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17e2dc578a7)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b869) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc7d8830e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb7d68236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c64859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1942a845)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141852))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x124818)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc39857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc4581300)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1121fb)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11a804)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c4b857)) (.fork (leaf 0x11e23445883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x123816)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b42682d) (leaf 0x128820))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbcd722e2)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x133836))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12589a)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a23346284d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2c4578ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x10d1fb)) (.fork (leaf 0x16e2bc53827) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0x19224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1da1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625449883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x17e2ec578ab)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc9d8c240)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e478881)) (.fork (leaf 0x1762b45588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239471865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a844))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd8daa248)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be36c4f89b)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee1cc2b837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x12222408809)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc658523e)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd55a3246)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x112a23)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xcdd94242)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5a034)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63746d85b)) (.fork (leaf 0x10f18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdc5b124a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174453d43d7893611a21e9c8df07a50f560f688b307a7238412943d18baa29ea1e7c289048d0f3635f8b290d710f2e24d849d0e250f262aa855114f603641e3c10d021e093a1e2ca2708e10f0e24f8468878311a41dfc2f105de091a0f6ca81115e07b445942e989061bda173c2e905ce091a1decf0d1e390be617c8d6c87770be46b543b985f235a21dbc2f91acd0ed617c8d6485230a4464243b38522320a1d8c29119010ebe1488c7e875b0a4463e42ad855a31da1d4c2ad18e90e9e1568c72874b0ab463843a1855a31ba157c2af18b10e7e1578c5687330abc62a4387855e314a1c2c2af18a10dee0058c4886db0b545f8436985aa2fba1b0c2d517d90d7e16a8bea86b70aac5e742b985722efa1a7c2b917790afe15f8bb085b30afc5d7429797420b6414b8b9286970b645c7433194f21f82197ca7509f9054e53b8152827f29cc09f408394ee020a026ca7700990cae48d8b41123d0ca61428420864b1afc58786bc863318243058a94862f2a0c3e189cd13210c4e3e189cd0ff10c0e12c8549110a14f217fcd7f0fbe360217ccd610002358a17bc71b0e3a1c7c390825310ea21dc54a406980d2019217acbc717920b162a98a7e855f313412d8c4e855b31ac3278c6c8553316c5658c5c852331e41308c7a84ff30e461b8c0b158a303213dcc2101c1002e0058c33184209f400582d305aa30cc13d8be117e2300c00582d5055630cc13d8c351832306c6058c0d17fe2fbc17a8bde84fb2fd45618bf684f730845eb8ab717b1002e17b827f05aa2fcc1698be5058a2f5415c8bc5055e09f414882a9055a09ec0058f1b1e322d52005c00b16c509ee13d8b70855b0ab45bd42a985522e22148c291173109f613e8ba8855f0abc5db427f85aa0b4c15582b9057e301c6048bf717e22f845f18bd917a22efc5d882f9052e09fc5c88b93171a2e040758b7e85f32e845ce85dc85ef0b5416982ab183a307c6058c0d05d6300c5f88be305eb2f3c5e38ab117910bae6068c0b17ea2afc5fb42d985b22df412a8b7e85b309fc5c042d597ce09745f442d385560b145e942ab85a60b54155829704fe2e8c5d28b9d17222e4c5c68b8101c62dfa16ac2bf17650b4e15c8bc0858b0b1415f82af17690b1615c8bc2857f2eac0018bac85732ee412c8bba855f09f41558ba684fb0a4413e8b9685230aa41488b8685530ab41548b78855b0ab41578f191e2e2d4a157c00b16c10ab613d8b6e855709f414b8b9484fb0a4413e8b8485230aa41488b7685530aa41558f171e2a2d42155c00b16bd0aa613d8b6c852f09f413f8b8284fb0a4413e8b7485230a4414b8f151e262d3a14bc00b16b90a4613d8b6a84ff09f45b9827f05223c447878b4a8523002c5ac427f84f62d9a13ec27d04fe3c4c7888b4c84ff002c5ad427d96d209ee53b8b64801729cc5ab400980122c0c005427980122c04005427780122bfc005427580122bf4005426780122bec005400780122b8c0054005800a2a940034261800a2a8c003425d800a2a840034003800a2a7c003400180022a74001425b80022a6c001425980022a64001425580022a5c001425394f229d4548424f94ee29cc547424b94ea29e4546424794e629dc5454245801629ac004424394c6002a120ca61001508fe52d800a847b2964005423b948a002a119ca43001508c64b0800a845f1fdc00342238fea001a110c7f3000d086e3f8800683db1fbc00341e98fda001a0f3c7eb000d07963f4800683a71f9c00341d18fca001a0e7c7b30005072e3d78002838f1eb400141c18cc6001a0dec661000d06ee32f80068367197400341b18cb6001a0d7c659000d06ae32b8006834f195400341a38ca6001a0cfc651000d066e31480028327189c001418b8c4a000a0c4c6210005061630f80028307161400341778b06001a0b1c581000d05762bf800682b715f400341598af6001a0abc579000d05462bb8006829715d400341458ae6001a0a0c539000504f629b8002827714d400141398a62000a099c52d000504c62958002825f149c00341218a4a001a08fc523000d047629080068237147c00341198a3a001a08bc51b000d042e28c80068213145c00341078a2a001a082c4e50005040e27180028203138400140fd89be000a079c4db000503ae26c800281c7135c00140df800e135400240dd800e134c00240cd800e134400240cb800e133c00240c9800e133400240c7800e132c00240c58006132400040c38006131c00040c18006131400040bf8006130c00040bd8006130400040bb801212fc00540b189760022056c4b5001102a62568008811f12ac004408d89520022045c463001102261d48008810f0e9c004408184fe001203cc27b000901d613a800480e7091c0004071848a0002037c2430001019e120800080c708f400440618476002202fc1590009016e0ab800480b304cc00040578262000202ac12f0001014e0468004809f022c002404581120012021c087000901060318000807f016c002403980ae0012017c055000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x194e13c8a5e8013002453344bd8dee29fa235c98b15050ffe2358a8887f3096429e4399801212f21b0c3f907fe2a4a15fca8313e214d42904099873202646208c43187230dc13f82bf0132310461b8c390c010afe53d81151842309c60882bf04fb2fd42d58bf68133194c1b08c2104fa0d84610867f0ca6026415f8c1317f20d7c2ea82f5069e0b64309834b17162aac5c6467f86c230843298a7b181a304404c82be84fb302c608827d057d02665fa809917ed19f671184dd1c4919ee497859b0655198e1498299048d198653d87670aa20f6232fc41f150d197665c86cb1975196e4aa87fd10a5196600484bc89cf09543ff850f09cd195e20f8a868c27184c5cf436186c230aa2f3c5e71dc119562f38ede8ca70d8461642f585ea2f2a2eac5d517b5194654087c7128222ba319ca7f0a9e18a653f871f0df50b366e882cd1ba5189e68587231a19189671188e31c49188e40f84fb007a29ea310c6d7039a094c002824e8c3f351c3cd8d448c3b34646858ae11a19186e6e888611ba5033e53d80d11576033a30cc00105ba16ea225ca0508962a1230bc27107d5185622484168b6b0f6c2da8252882f107c57684168aab15442aa8a7b01b22aa406a45d988a2059421145b1841e08021f2c20f06f708041b4c1dd03b6091a1adc56b0bd50d6632686b485d70464090881685ab0d644718a8085a70f9454242d184aa139a157ca7f0dfe2c9437d42ad8c6a1bda155c6450e3a1c42154c8851106092a148c34506822a4a13dcdd105a2374a05cc91d168a2462005c2a90c2a0a4415682b918d20abc1b4835b00160aac16982d5189230dc6258bf505d609ec5fb8bf5187230dc5e38bc9017216c453d427b979e2f8c13d8bf718722f642ec427b97e22f7c5f78c05183209ec617435b86b62ffc1bd827f18290da61bd827f06d23064618800b189518560b98c928553329465186150552325230ac2b918ca0ea41d9839f82e6324215cc39f0c2a0d8461882b906d2306a30acc4706c230ac6108c4518722b1c61b43618572305c60a82eb057f0a5c5fd42b9852e0d6c600429786c2185430b82b9057e184c14b461785ea2f3230ac5d517b9184e5cd85131739001e6a980071aa9182e6c680051b1d18266cd88091b3917fe729895b1ca917f65418eb513e63aca2f3cedd0a9a3b6a2eecefd04f23bfa1b6cf0500123c1a1b4c35b180a0db42ea82d317c10d6e1b485dd05ea0d6a2eec5d517bd0bd65e38a7f17920bd40368a7a82e7321c6448173150d0bfe6c082ff150a09cc6bf45db8c761bda2ebc64d0f0e1c522eacbd70ada2f622e9cdcb1bbe37846e88dd31b8a2bc46de45d189da17322e5c803126613bc40c45c189f224cc22e45bd926613e440088188b7709b414982488b6f2a0c0f381d1131516d63e088208b67206c41084f703a2094a2c4c54d08e5161638f871d07b5160e4358a948b03212c42a85070af6094c4328a948af7218c2bd457f8dfa29fa2bec63b0df915ee43482528af3162c27684e687fb3a5c1fe8e988aef1ae40d18575825e094a2b9c15702ee17b22b8c5570e6610a22b7c8ad1501156637a8a7e83471ad40d186b88aaf1cd439c83da8aa71e4c32386b486532a1c22383288a9b14d4541446f88de2a222a3c5a70f1a17aa29dc27107c514e60b68435032d14de0cf81af0d6d14d65128a7e8a6717bc29285318bf6094a297ca87086a05a420c452d8ba629ea295c09b013e091a294c42708662a4a293c87310f2094a292c5ef029617aa291c8af150114864c68a828a3f186430d8a948a3b273c4e589c9139a094c30986151529146e74b89d11d31146647788f304a5145e4908b2112451456543841f15de1062281c22909fb058410144f387d62b341f244e99292254c54a44e584d60d4419a44e3800a0f1a270c8010495137e3268a8489bb23a4473825289b71cb454a44d985e60bb42c784ae89af0f6c40d44d58c8e0fd2269ccbf19a913462af8712899f2a1c266c447097d132e45b8a8089931f745018408898f2a1c262c449097d130e4df8b3b13851306319862a897f105c54344bb828a05642f844b99d8e09d476444b5828a05642fb44b395ba0802205c157081512be3fe8920895b388c1a48e2489573a5c74c89d913b6094a254c2530f8222da253c2df08dd10be2178a86894337d4705449d9cbe099c730448f9dce123a24ac7c71505124e57a847084ef09dc778448f84ee3bba243c9cb13922a52242c9c11509120e24185f08437086c111881689072c2c2f944818f8e2a020efc1df14fe11fe38e871688f7151453f44778f962a0a236c95b0a221152233c5890a79118e372862a88b328cc22c44619416105a22fc855161e214a22ec819167e205a13bceeb04ee3bb222dc933087110ee288843a88b3193438644578c962a1222ac5eb163617b221dc78d0b1a17aa212c42514f510e62c7843792aa2472217c9f7083110b60b181b104a510ae35a8b2d0d6d10a642d885d152910962e68b1b0b9510463ef8a84881f05dc129440d8fae212a205c22f04a510264268b3f1095101e53d876d080d0f561ea8a80880f29ec499859b0b990fde12983db0fa2214a036c06d0aaa2a021e7c28f079d0fd6224844b0d690fce32486b487e30d1c1a1824e87df1cc41ed43e1909e2cec42943db90be216412941cf839e092c4b38a8287b3) (ReplayFast.packedGroup 6 0x20ce1ca809706c920c629285ef02421f92261c4c3150915de425884f03a615da417c66f0cda092a415c4f105a120a62b685ea82bf057c344482584c20fc2411ca810a92288c3fb480d8b4e29ec3b385f90a9624cc1ec47f99506288c3e386c480fb19b403e47f795021f1c391447f8c8a11fa3fac25307b61f4c42a47f3950619fc34087c30c72094a3f8c58507b61fbe31c86d28fdb25944b3824a8fd71ef436447e98abe1c7c3f3c71716561c4a3f1c9650fc51f964e689cf04a5156e2ad853c8b771ef42dd42c5858a29ea3f1c7bf0b751f8620c8ad70841094612882488fbf09bc124405780ae1bda3daca89093e1bdc3d9c1d903ae091a3d8c0af072a0d923d7c225041e058410444f389e62a123d6c53515051eae2cf83f887070e0c4a08a808f530a6c14e82468f4f10a439283da8f4b38bc71884ad1c2e37e47014723950224b4291470b94f6036455780d28e0f29ec092867980d60352324cdff1c3118f66ff8e128c43375c6f6461f9b5a3702304cdad1b8d0ed61da86088c2f344469246139a2234aa1d6c3ad19f5182e6738cfa8bfb339c68043a1874233520b9c1731961179e64c8cb0874b05cc655434f993232aa17fc0070c3e3762003c0070c16370a003c2ff069e0e940038d7685ff0bfc6d7434f8bba0d3c3858d3c8bbb17743838d268bbb177431e8d128bbb0eb430b8cfc875b0eb43098ce8875b0e842fe8cd6874309641d68cc084b305cc1d08cac80d3096400982e700d105ce1c281731935175636881c50c41118e338896704b6192431a84628963283433c43a394aa28ea11cca550fc5050e11c8142810b0e8c042405187460142245c4b10915098e2588262852f0a5c39142f5852e309c17a85dd187d0e1614b83850baa30a225cc4b90bcd1e8e74a8ea48f433a4c752479f9d2a3a8a3cece931d451e5e7398e848f1739cc741477f9c860ee23bece211c691dde70f8e348edf3884719476b9c3e38ca3b1cdf51c191d766fb8e0a8eab37346f1474d9b9e378a3a5cdcf1bc91d1e1d88db885f334c417c47419a660be239ccd091a391cd66838d1c8e67342468f473199ba33ca005c00b19991cb60058cca8e47309c1c242978e460a5c5fe472397f2304a1b6cef506d90ece779836c87533bd477c439f9de63be204cc09919690d2e04c8cb2801702640058cb685730d2c64e40998e460e7c1d983a901320ae463347238696328232ac34b193d0db677b836c84ef3ba413b45e79dae179a2ffced30ca912e675784b887773aac1dd43b99ca20ee21dbce4f076d1276726849d0bfe396224ec49d1cc9187e6df860b85fe36aa1d8cd7d07610ebe6bd83ae874f35e41d346099aea0e9217fc0070c12182c6b982ff1b05182e3058d908c1318246cf42f99a860be21c3cd41070d0d7e69f835e876b34ec1a740078e160ed40038d390c3e3522003c0071aad1c2e69187079a1e18f667c861799ca184e66985fd997a0eb665483a182e6325a1c2cc3d05e905ce2ee8173075a0e8462f8c3b070905ce0b98c8a8bbb30942eacbf9181d0b665c682d8877b2e2c16c436d877a0db42ee8f0286db0db478543bd877a17542ee8f008bab0db478444b989723b142fe8eba897312e476743bb87763b0c2fe8eb8877712e476643b9877217fc72e43b9893a39a21dbc3b70bfe396a1dbc49d1ccd0ec61d883b705fe362a1dbc60b1b310ec63048da6875f0ebc1d882ff1b110ec63058d96875f18246d243a7874e0ebc17f8d86875f182c6ca43a78c12368a1d2c3a5074e0bfc6c243a78c16364a1d2c6091b410be617c83a50c3e35421d2c0071abd0e1e1dd83870c3e353a1c3c0071ab90d7e1dc835f0c3e35321afc0071ab50d3e1db834f0c3e352a1a7c0071ab10d2e1a583b10132318c1d3434b82e6323a17ac2f5075e0e941c38c6085eb05cc64642d986be175417a834f05b20d2c30945838c7a29fa2c0cebd08963afa2bdc71b0e3e1c8438e85810fa6094c283884f0af6160a1e0ca8909320f022ddc001100a1f643da454382da16c229ec2590a8614f22bcca850932185a28fc0010b75130612a857880fb096c260406584b201f4032451d9392272c28f851c826b096c0ba814d0269119e12c846683bf07540ef42358f3608d2179ca8905e60f0a189c00506250f5e1eb8a888e0b1b440e28c39186e181c3008621024a29ea20bc417150d1c0e19c8aeb0675014e2d686e70605010e0218053066d1bfe19e8ab5066d1bf648d8b1f12451bee1008ad504091be653f86ff162a1bf2239c473151111c62388a888def11a454446f588e62a221f1c3e315091bce37d8a7e8da71be453f46cb8dfe29fa364c0010f6909d613a8a148d8b263c54146b3937a2a12358c9c515091abe4df8a848d3b00143fc469593762a1225bc9c3150909e613c84b681ab035453d45cd8b9a29ea2e7c5cf14f5161e12e85868d2322d4540468f91622a020a9c64f02a5020e2b6808284930004124468984b604d218dc31b15010c7618e8a8086430c8454043ab84ce0eaa18fc31f1501199613086648d0b096403240d981b229ea068c0d114f5034e0698a7a81af035c53d402d84aa00b21f5c3eb15090fa61f48a8487cf0f9c542405d8006017220fc41f150d106620c8a86883b1074543441b88362a1a315c25b0c5510862108a868d072644541468193262a0a33fc9951505))) (q (ReplayFast.packedGroup 6 0x250c3a342d989f60d2a15cc4fb057105ce16c84fb02e5026627d8098800f13ec4a182d9000d0eb627d82d907590bfe16c84fb12860bfc6f643a585b213ec1d245dd89f60b642ee43a189f60b641d0425989f60b6412c438589f60b641c2427f89f60b6413f473180161cc225cc3bd09710eee1de83ba8f2f39ac3cb478b9cd61e2a1dbc941076d0ee64a08e4507712a5e7358e6e952339ac73845938b26165c1254a8f94f6043c01b80d8951b09bc1994a8b82da2a1a53ec17d02fe091a39dc0cb0a0a14ca39bc73b0e6e094a53cca7f0dba29de38f82ae94eb2a1412987e50fa61212538c2c907562a4a502c20f02da0652208ca05097d09ce139841081af035c55380d482f72a1c228817b097d28364978a0c851b1444501884a80db01b453f4287850e0a34123416782ce16c2537cc390c0230da4ccca811bf612b44cc4a6d82f20896112820694d73a7c750851b1d123a32534ce9713ce3a62165c43502da1062164c2c905962a4a166c2cd1b8a36a46d84a678e1e2cc43864a658f121bac14b4a638ff61ffc12546e38dc629fa530c71f0abe1c424cac9d1080a2a12396c5ab0b1e1c2a2c0c76514fd002e27d872d0016070c653400b8696002a27dcc5b1506160c62e43bd8b022a1a16cc2d9132a29ec27d83bc928339247238941128f251c53d4a5f8b4215941fc4a5d812a08a44b04a5b82da2966223842294af1694285882a94ab29ec04f820f00620342528c65d1929293e5428271088e0f8a523c16b14292916540854f11e615ba4f3c9e713ca094a51fca7f0e3e28fc2684a4394fe1c7c3148a3f828a1c4a51ec37907022a4a1c4c38906c9233e04a88ce947715b42b58336908f211c5414a3784d60d0c37f4a279872045461b41e783ce12da512ca830f862084111846a943b0dbc1b24133950618e43de852081d704cc075824a943716842d2824a942f012450a4309861e0c2406a4a15806200b2509c5f1021217aa3f9ca8304a61fcc3e182231041284653d85fb09ea226c507cb110b9d226e44d8a7a8beb17e42af85f48f932a043e48a0d8aa2148a4fbc22103d21a3a4fac9d516221fba4f9c2530a0e14ca4f5c5f90abe17c24edc4490845276640f882109f6274c0ca44678aca119a4ebca7b0eea13e421247ef94fe1c743f749d594fe1c7431c857e93a727cc54149c78ee61de421449c5903607a440c41b1897a06c43794035806a00b2302c1a70d6d079e0f386948c0718143018a94927b24f473b49c3841e05b410149c18d861904192493987b624e2471cdf11c12386c47149bf87b6094c3e18820937b112c42742cf859e093a4ddc49b08e9058e4cf816309a123ae11288ea82c705440b185ec936f1b0c12947b78f6e1b224cfc159028a17b2395cd0b0e5634324cdca7f0e3e153c26849999c06265e70b8e2a89a329fc3698b230de50bd61ed858509a10a5e2b2870c84ff0a5c13f82f4932b0ef401e82d8808736c46e2403981aa03440218039049d264e74b89e71d31264606a803901a1070e65c81c31975263e71183551c49263632184b7037a1af24c5ce7b1d19042e1ac864d0215262665c86d71975261e6718cea930708a4101472f9a161cbc68645199c46146471249818abe17b24bfc6410e2e06ec35b497d89960574291497984de0f8a4bac21f040525c64bd84bc92df213c59c885092c7141c4274961841e0584101495f961e0fda4aec6cd0851251665c86d11975250e6b784771ae1250672383831c9124f63e389968427084c1068a9292770f1c069410b82161af2471c77d0f4a1dfc71f878b076e238a483c71b120d247e48f8a849273094c2da87c11612207a495c7c7124f18e44e7846a908b1c74422412980da15440684125987230dc0928129049d247e13784f2921306cc2bf49078e422a5247fce1b1c5d23de09781170d7d23c65438295110123b611488eb82f207fa474c4470841239e08c81070bd923961ed82530fa22152471c79d1ce2234c46bce7f11ab3a3c74f42d585aa093a469c4b9077609dc2ff839f091e0eca467c20f0a0521fe0ea88a9163221fa463c71f04a523161158a928ccf199c335824a918333ac67f47e18fc22a1a45dc85f0a12213c543816d08c122de40d8b33103922d65438449111d22ce2a788b891631c7c2b18712915f25642b585110bd522b653d84f5103621cc0908b110a5922ae29081b30cfd08160ff8ad1040913ae27582d09153190438e8714914b07040d58714913f1f1c254c819023a20821eaca8107aa0f4c2a784a8913713d42fd852c8ac317e42b085f091332a043e38a230a4522064408a86912f13e44f88818912b159c1fc48938882108a448ca7b127e13e453d85510eea1732447ca8702f212fa446c20d043a080a440c17908a212fa43fc64103bd21f6326856b14661c3243cca810a9e1fda439c121023a173a0adc4bd02b615fa435ca7b0bf2152c1ec486995061f943f946519502288c328409d813a02841234867925624dc2434865889611444254863849620dc168485383b2075c3d448498e2a1c4c320855f07b5211e31c89e708d521163228714907f1d94334875e8f4f29ec01b812901a513160b284c48e53112c223884a825b0f6c39487a6825704b40958a92907b157c2fc85f6907313bc16848378ce619c412548358cea10623e6c169048d1ee63dc87cd0d91) (q (ReplayFast.packedGroup 6 0x383a4c3cd190c3a189c4c34b9994fe161437c44578932115a554c20309662aa25cbc3db0b6a13dc45b48a182ba228444e8aa2972b100c4ca824e957b142c5b847378e6e29fa536ca87086a05b420c48eb94da2af44754b8b91462d245c54b938c8e1c5a0d1c5110f1a068a436cdd110da374a5c8cd1719c2182a5c7ce751cf52ad64ca8ab4915f22bc3c948a3914622842354b8d900e143c4254b8b914622842904695950a1a545a486b2971324b43fe8516859f1e4c326871884f737446e9827b059d23a654388e915a6133a5c3ca1b0496200c4904b85925a2dda363c5090d8e1ae25c1c06d0da52e064f38582956b100c55a4b7f80b60faa5beca8b0a292dee285879696f32a1c21a816d0a292dde4a684ae8a4f37442938dd28c6f18dc38e86c30cc92dd603f83950665250e69b82191a6902664a1809915b632ba04cc099198d2b6e65c8cbb15b6329a5b9cde91bce0b8c4438a8096e3165c41c4b6f950618ec3e38b6d88d62d242904b6b8c0e1834129477b8ef612fa0a0c1410316092a5b4c44b088e12da5b3c50d04952d9640184ea96c705c450b4069812201a2362ca830d8a2cd434045a38ada09cc46d839b0665167e2cf85a304952d860bc820896b732542f38cc3198a070c653834e96a7028c10784b38966080a56ac2df164e2b545404b518f2a254c570ca2f00112b060d8825295231eec15486c8904b0b7c148833a8fe314443cb463d9c5638b43128e0f0c791f2e3de88968f2f1e4c1ac473984022b0410347338e721ccc6858d0d1a062b8467b41598b9e05642e64535984209f413f43218fd20f841ed812d0c8a1c544d689a908110c5e4348a830fca14d45928a230d060c5c3e58253104a0c823c5c7f114fd0ee61dc8796874f0ee43c5435f86be0e9a16cc2d9198d250e04c8cc88f2f2a443cb43b195223a021d7c3af12860ec46dd4b09875e36da56ec3af1b690ede72083b694d702cc5a9477b88962a1a10cca7f0ef6086453d4a5781922d424c6c98d150921fe371887e8e7724fc5ad462d8c5a29fa0a3c2ed161104de09b81468cd719ac52b40f781921cea012c0f7004a03a43854a178126285a165c2cb150d27d64fa8a7e898b131454347ab8dce15243d545bb92ca16ea034c00d00d112263d68488912b0a2453544c18a161302445c88b112913c62788adc948f027c5234a738dc215042ae83f88fc7220c3f1454d8a9a11ba0b7c6e302de1d4c0ff425f88ee29cc12f45e789f6179a5afc79b0f12080a33cc67914f52d2e3708b4a8ee7121c28e877307b12d763cd822714cd2d6e2a8859c96b313d440f459d8f8e288c45c40a59242145c101859d014a29ea5abce3f076d2d465a88a8296ab1e1c2bb4b53816a091a5a8c7e50c721b125a7c6350c552d360f382528d7f047c08486be8c5b18b438e86ca961729fc58584bc9697152457a4b41872e0d9259fc0a70156091a32ac6550f150e8612c83a109a6070c6534b3b925a2a0259cc92f15012a5e715849d952e38ec24e49df93be3a624dbc6c7136d2cde37586e904952cce010801f024a29ec5374b31832a17da597cb27065624b45914b2d9ba221846e94af19ba22bc46e94b27910e2c9a594c0b9164f0b7c5404b2385be2a02270c80309c12c7e54483ff15ee11c258ec955163714444274b1392aa17aa389c713164e1c42513ca270b3a2fdc13f8c2114de02546058384944f29ec60685ab17ee289a588c5950a8a1b8457a40d781ae29ea585cb310ab12c2616f8a81110e19ea575ccf70c4e33fc68a43e7950a11241f38aeb07d12c1653d8c0d144d2c0e1dd88d79522235a580ce9f077528365068a808cef2a1c0b6867695ff190c50186b7165e1aea35ec6c30c821af257eca7f0e3a134257dc8891116092a57ac88b0ad20fe2574ca7b012a03bc385403382fe0034147803315c5044e088811306c20f1a30ecd1b0c3a33dc67f48f79036271447b825295cf081c55e81fe95cb02ac0164ae3848e14ac016472f8a1e19ac276c4ed05a11cae395872f04a52b7633584e695ab24bc48d44c18cd61302342c0a70d092b4610781968d0b01ec34240918122024c1234acf952239fa329c76913da194a566c56d158d0c76572831c95972a1422483e287d32a1422483e88807100c4e88a848b5f16bc2d6824a8b072a0c2c1846a959309cc37f4ac786722ba419b4ac5900a238a557ca8106422abc18d4ac38f121c32357ca850d622ca43574abf80fe0ce255dc76714fd2ade3b382c58aa21732036c06d05892ad64f38003049d2ace0018351049d2ac60a683e2955b23bc12947db8fb61b22555c94d09912aa63cd8714880f29ec27c840683332a9c0cc4147828e05a43444aa78b062a0a552c61b1bb52a8e41084a90442094a44ac5a11129013e068804f01a52a8605189c2953f2a240ea83c28a630b6c05183911439073665c8cbb038a073412741958bf214c202fc19500be065a2f9c5ef162e17ca54ec7fd12662472169c64f0c9a0b4a54dc5110bdd2a660888113152529ae16e826f04a105ae0b58194944f09fc1c28a271841250654187bd057d238e4aa85a71231234e13082528f4727f442e896e877b2a0c1de8e910f4629ac469477f877a25047358de11be6376c4714747877a234a32ac9410efd12764a0849c89f713ec32a43b592860ed21d3c943074d0ebe4a183ae8697) (ReplayFast.packedGroup 6 0x2daa63fc19d154e148263ecae70406027c1b44a75843208021b8cc0b14f632546108a6f04f9032e06f80cb01ba29d2141c39105060dc263dc20b041131e610c8b0a98ab058401d820f18aa2b9a2abc6df0aad31de3ec828c98eb03cc2e64c7394fe1b842ca8629184b30942e64c718a6a0e144678c0a8b6314ac2d84aa5954a2ffa637c0a30b6131b66e28c60869b388c712834d06a70d4c5494c419b7a186c6204a178a6a0e1450b8c0a98d706d46534c6989a609f43828cb888db15b42364c679c5e380c5ab8e1707722a5c1d04b959a5a0e1a1aace97172a3a621a8c35506a12a3624c8247077e2a32632ccc317f502ce0598a6b050e1f7a631c5d51975297e2a48a5e98c3376c5ff4c5f80762b4262ec26116d514f62ae853c98b724b42d7832a98b30c643f243bd869e134a1afcadd06be0ef262bc03d0076206262ac1a5032d297e3708a5e98a71b841814c11927e3042628c645139e18e438e8664989f134c6764c4d89a6182a625cceb188527666d98dc486a323cc1a847c1927e0f6c12987c113b131263058616988f376c5ff8e02931b042c4c64c45997232ec0e6825d1829310e7078d03130e34b41c38add19fe34543a68dc91a52377c1af8bf91b621d8c620cdc50efd2fc66768cf715d633fc5f84b4d9a520d7a2eec4d319da33fa1d6cc0b14f6308453783ac876b17741da498d931a2d3261fc79d159e235646a874698230f6c6084c3d89ea206a61dc7871381066e74b819b1d312dce17787de969f381470b863d16e638aa2abc64b169d0fbe2ab83ee8bff17fc123437185da0dc4051836496cb14045b245678ace1eaa61ac61f0c4130ce0f281d109951e3e36f86e10495176e53f8a230bb500263c780088f9f25642b585f08f6f1f3c3db4c3185da0dc44194c2f8c8e18aa0f4c1e90add30b605788ec87870bb41e14c2b8f8e15ba614c79b15cd2b561768ad4983718ec58549439506288c3e28c1b1285304e5958c129833329c60c4c2792aa2482612c11907b1308e2a882ad94460ab260fca8909321f7c60ec3690ded30661d28c1897ef15445fb4c1b845e19fa60cc4d314a209f22b0c56104a5304e06580dd18252bfe4f589f29567388c712898f15661462368c6d115fd305e3df8522982b1b4436b825298272a143f286b109861f4c32282528d73042408f86b8982322dc27a85b48c0b06ec3024bf597ea094a607c95509b130262cc84ef0b99235e1ed88d6980f159423f4b0d90a22c3442a4c05944627d2601c20b043a081a5eec50d1071119e3708466941b1efc5064bd38216094a5c7c87b129a24824bac20b12e92dce2568df88ebb046c35b45ff877e147a247c5ff091d0ef65b98bdd0eb90e865ee83b1077a2e3a13ecbd304fa0e82600cbdd07791dfe5b98bdd0efd1d1e5ee87468c432dcc310476396e61d8a250cb73094105ce13e8172875b09f45e983ac874b09f41d245dd84fa2f4c2ee425984fa096213fc27d04fd134e5e984d28e632f4c398400b97a6002c66e8cf484ef2f7413b448f97ba123a5ffcb731be12ff65e98cda97f72f4c66c4bf996e637ca5fbc93f11312fd63e987f5161a21425f9c9590a1a212a2b8c2af15050fbe2b883ef0851231e54486f515be0ffa216c1ed08590bfe38e88c6800f2f4c5b9827d000e18845ef82fe83372e5412e89e6831306240cd852097e3345c671860a93a3274455386c497d707ec0518955151212645f586f715020b8c5c44bef8c16184e309835e97db25545c44beb9512126416f86f697d31eb43e3867e97cf09bc19b4be592aa2a6a5f1c56517992e8e2928ba297c31f1c5dd4bdf95e236f25eecbdd150a3b8c51a8ee497bb3b8c2528ee48c3b341430e4bdb94fe216442f83db17b3152c5ebc42d17ab0f6458383d092130704484442d897a10b43794bd3999e1b8c6684bd1950e10d43f04baf9d1a38ac5d74bcf959e3a3a5e6c805100e092a3e6c1710f99185e30b83b48e5f1664403872e9797280c3e988070a1e21425e4c7d310a12ae619d8ab906791abe0e982230d5d089e113816d041e02541044b0583ca08bc357438584fa0e145824b9199da33fc5c84bc78a22256442b44a7893e129a5e2c92d05521bf25e1c95510ad2f0656e8dc8977f2a0449f85510add1b9e37286e704952ef6540856f168a1a3a1c2c38514dd2eee540892d099519ae401866a977315ac46e4b3d886a106a39fc2190e7e1ce2558ca8504e22ac2469c485167a12da43ec79310f905ae018816a86a30d4447788d2976f00f401d881e976b143c5da410f94f6043c5cf4bb58b3220e25d9c35f1a2a34a25d8c2dd048d1c963928664975f127473d4af386662bcc19a4bad93321272560c3f1146e0ce403b824e928724bc4a146298c522b024a1c55111710d7e4a1835e876b250c1da438792860e1a3a0c9430e810be64a182f8800f250c00342ff92860bfa5d5c27108bd24ee53d805f1275234e469824e937b111c4de426985ba09a41244ba986720cdc4ad827310a92e9e05180af14f616444574ba5950a09c42bc805b07c52e8e4aa857684f311f413c4ba18f2619342af8a66973f29ec01b870a85c70b8c4438a80808b0cf4022833291af0f8428487f48ebb36c46e585d30e9637cc3ae8e070ed6386c32a8e2f0f3a2d5c46b8746973b16343b3875e973725542d3892d1239189671787a50c4a)))) (q (q (ReplayFast.packedGroup 6 0x7740ed836915c6009467d46ed8f0e19cc28583588d93292c4ab8ae08b33036406b803d06ba125420c423196321c5a117ca7b125a08c42cd8a7f156e13d439d866102ee333c3b3855114461664543844b0dba18a43f78b0b0de6079411780b3150a193424286b30fda1c2402940b38e76237c11081e50e7e0b943b38af90b36112c22384990ffa117c4288ac7120a144c2b68ca302da014c41b87b9016625cc60845cd874e32722dcc7e50fda12da2ccca7b125a1ff4613459593a620822b8c9d3086a172a2adc6410a6e1adc0de86c488172a141e988bf118633a2143ca7b09ea0bac2964231950e29ec225816d0d921ff453f873b046229ec143829b053a0da4662428794fe1cfc172873b02da24b43e382cb0832274c24a84a9104208841438a7f0aa2288c2dc86290dc63312143c28714fe1cfc17284990f620c34239428792aa14443948273115e12643c9846c84632a14118829b053a0d8c1b485bb0f7e080410c857084632a1453d8a7f0e762a1c3fe892d0f8e08c45428a7b14fe154439d8a23150e1ff449687c7015e19342ad8a8514f629fc39d87fd125a1f1c2cc85950fda29fc2a88a2302da29b420c89d314ae206425489430cfe102c143455b82da29ec536841913a6172c4938aa302ee060c53983d90fda33f410c86e90cfe17343f5423194f6163c2a88a2302da29b420c89d30b9620844938aa3046205dc0ab886b09061de44ab877308d619fc376855b0fd929d612a8be906d229d22e6c9a1155115c653d8a7f0aa224b45f485cd04d213d40bb8a8514fe288c3268b0b0c7218d4129824b0fa6314c37086950e1215c255fc49f157d06a62d581a89a031544511892d0f8e16642ca824b0c6a1b7c15686d30b72161440f46c994f633ea143c5ab0b2a16e43f68cfd0c52193433f86c90dc626841434cfd84961fb431a852099f724b43fe8c278b1e309a67cc7ad163d33d62d581a992aa24820cbc1a9041e065a679c369041e0822673c6dd05fe1be2645c7dd129a118c67345fd8bfa322a672c83719ca092a674c6430d29339e5c6824a99cb143c3c383588fbf017c127452f886a10642978171077e1f7c12347018dba0bfc380462b8c5e18aa207c639081d1efe4978551144605b42d585990b2a080410c8b0b0c6a092c3df87e30a462a1416f84990ded0ece1458a6c873f0e7c1d94cdf950a19346564c13950a304c0654cdd93ea2bfa4b0c385144e25846054cdb8496086436f82ac993b0edc64e4be397c62c4a469c95111a5336631c83ef87de15fa35cc6b904a5335e38b8b19115133565758b4c99a730e45b58c3699a31b343678a94999f29ec49f84ef156d33361ee86f6984729fc37287671845321e1078161190d32ae23e8caa999709fc1a74cc99b92331e6ef8bfc998b0bb465b4c8d991a380a112c1610449319e6e48ddf0ec61dac6334cc396d60bfc28385ec998330e40958c36997f29fc37282ac997b1b745ce4cb789321bda633cdc517fa318470d8c66989329fc6708627189132d66d48c6299670b7c14883389953118c654465181b2034c385806d0ca132c64a68b88995b2a1451987dd0d2932ae53d830d062a11e454c80d699531f8c2d74c739c3a38ba0e4ccb9039232ea631c6090c36318258ac92d17761a4658a869097f3318c65c4ab59d2e2ad474c4bdd89a62a4665c8c15197501a60ed81348027004c00a80688e8320040628a908b171ffc2c58bdc806700440078032875f1d041d742f985f20eba1a5c74106950ea617c834a84ef09dc1d4439f84ee0e7a3b1cbf90ec5303e5fc8e0897fb2fe470342d985b22ff204cc09917f90e1e697838697f733145fd4c09894a28d45424bf798e629ea5ebcbd714f52f6e5ed8a7a975324cc6074ac7958e2ea25f4cc0914f5089e0ea8226976b200c5da4bd593a62fa2253c4a715112e2e5c58a82957b19cc55e4495886a274c24a845c94af033452b4b5194122d4214fc809053d297e4428a5e8aaf259c2ab44678a8a119a39fcbf715011ba6371873e84d32f5453d424d849a09a203ec6e912ce192c03e404d8a26013209fcaa7027d2d3e5a789988283040c0a04ca58a4a0f6a280c87110de241a22cc6eb0ad21e1c22c435f9a5a34a41c3835e89d714042754c81987230dc6408124958715ac56142ad855a29fa651c787145b1b743af4009945a0022309cd150c25325e1e987e5192e094a55bcab714f5284e32586df0e21234e2b58a85146627ac2f88a130fca234c35886450faa0652650c5950b32092a64fc76b1c3619547178b57193b3a1c5428a831cea146c61f48d58f3a235264dc94d17191dce3b98a7a9933142c35a4c978faa1f1434e4c93946615ac3c9864d14cd265e4cb83b69923043c1f84b5b96b62fea5ffcddd17fd323e53f863908d607043694c8d9b6231b2645c6271a290d4e0ab88b8811302241a9433184e60cc229ac535070a29746054c4b9986312a236caf9067a11b419b4c7987b62c7222ac6ff067a28ec4ad845495f32fdc57c873a98d3134c6348cba98bb30e461b8c5d02490a1e5ae820481670bb424c86f703b607740598287006a307a0ccc197033231e2644c9b91909312e5fd8c4a990f08a410447ab8aca1eaa642c7e9108a094a641c61b1885047e2b683388213047c08486b684f7098413d4c69992a31a263fcc5718fe288c5414c81800a) (q (ReplayFast.packedGroup 6 0xf6a117c50707c1072e3fe8165154231bc0ed81dd0f361b8c3d487e912aa106446b89d3124d06c6543802500ca05943fe892d041e25540da80a481d338ac1db409d812a321a032ca7b14fe1544511809d150e00942248a850b761ff4496844b01d2340403287670dba2adc53c81b1161613d4129822f182101962dd87fd14f603a46808a2302ca1f1c0e581db03ba1ea420c816914e60192117c9731825072e53d85511446059449687c714be05a414d836314ea336c10041698832274c2b88cfc81d30a2c5e840a1969e0eda04eca7b0ffa24b461340659446274c21a8927182100be0b2841917a21652012c92d150e112c1178025005e2a1453f8a23039608d41918a87045e00940e58aef00ca0b941c88a1d014218643da4065950e29fc0178a85045e00940e58a23125a1f1c58a8823113221e4176806d01d2147c0b88169013a091c0ec806486471ff46548323068a2a142dd8a23125a1f1c645894d0a92014c26488b90a12102a1a2c23b0f1a2c744aa851110be14943fa892504f618e430287430ea215fa191c5bb08c6208c43c883704962d9408881a28477127c172836f072a20cc55f8853047509ee3c68955174508ee1838474846f1e3464c423582da2d4a0e5ca87004a08bc49687fd0112145c4aa411187b62f2c12940e9944624b43e381cb01d218d427040e98a2a274c5c540e796123722067c27b0a4d00be012822f125a2a1c22584470ffa29fc511802f0112039c36e80cf01d20dbc176839510662afc4298307137503a62d3878d163a14444aa892510b2217c292857714962924129874319b1033e49687fd01121b74511844b10f2033c31c85a70f1a14444aa81a3124a18143a1857e81cf2a1c012822f125a1ff40448b8912a9033e3fe83db12aa03a2059c4190a5e1652058c50910a102260b6820f09662d4c0d4402f94fe288c54384470ffa0094117892d0f8e112c4a6802f0ef21dcc2b3851103461ca43eb883680a315443b381b0805f05b410784b316a616ac5c24025950e112c53f802f046e29fc01786dd0f0e288c4968a870896111c3fe823b150e112c3e38a7f144600bc3c386dd088e014424c802505da1ff4222843f045e24b404b839501120dbc51b8a1d051610542098217046a229c1a487ef159202c453f86dd144618cc3b38cab0de902c63c58aa3176e117c42889e913da25244a98509041e241c129893b01661b4a044ca8b125a29fc44c806d14461f1c58a873f004a2a1c225802f0f0e1b742238051072a08bc04b849905da1ff4222843f041e2a3c2cc808905360a741ae8369019e08245db80e510be02c2044c92d113201b404b873f041e166408887c7162a0e54176883306e6022438180e68477169c2888955163a14945aa892507b61d0c4ea4237950a118c3d586ed0fc6092a11aca230f8e22e439d806d1956035c19183451531085e10b827881d3111c4de845f0a1230cc12940b186a20ce2028c7fd125a25343dc804d8c821c7466b402f804a29fc1178a87009a05b463781dd03b61ea455080b10f36028c1078a230f8e112c22387bf05da12645b983e5006200b4289802f072a03a450e873e805f2554204827308da00ba026ca850c9a05b463781dd03b61ea4550892d0ffa08ea017c65100c600bc11a804d00a208da0e5c51513a610d44938aa2804b0094542864d150e29fc511822f125a1f1c225816d041e1ff42dd87930fe214444aa8a5f170e062c35b89670fd2304c60a8c7f13a6072c46b855a84771e6c371816d14461f1c20c8a6d13a6249c25488210b6a16142a783530e2d072e0b6851481d300c401680e90ca10096543844b14fe111c0b680250b761ff44968793163a1fc44aa8a5f170e0a3442c885f03163222099c42908bd00960128b8912a900967448a87088e1ff430d8dbd1c6e29fc3138cf7192a0ae404c8ce119de340c68c800b0e6a288c1178ca7195e24b43e3844b1a42083c5ca83af0eaa00942098ea70266072c10787fd14fe288c49687c70e7202540ee81db13860f3c3cd87bf05be172457480ff01f61faa0e5cc210f262c74613895504fe217c2c28c0d12420d3c2d58bfb18d2150c5f8860b0dc61efc5a686171092383c5848db3094a0b7c6e485d31b8a3b4437a87631cea0c54186877f1322066a099c20f0ffa29fc511892d0f8e2c5443c87930dfa2c7428889550b0a0f6c49085ab0a8618e432086e317321adc11d8aa8804b29fc117820f150e1ff4511892d0f8e18f4384800118fa1e6c20c89d3086a009462b882110b214444aa87291242072c396813316d626041ed463d950e111c6de861b14fe189c67b8c95057202646708cef1a06346400587351a422e541d787550ffa288c6538caf125a1f1c6fc873f162a21e42508c0d070a0d3c5fd8ceb15d62d345848dc91bbe2ff4690861b1c6e1f1c75382cb083236a44e98e751b622a8c6e2894518c2134c701860b1c3a185c3be861f0caa18843248e310c7a2d5c24e8ed107411fae0188a8c8b931264371820f14fe288c3e38af90aa21bfc137836902d62a9c3698b0b0b0a172440f47bf8ffa24b44a6887f0f731dcc3bcc8e111651dce1ed877311c908ee11d8241047a25723b9c50912dd1c2653f8a87144624b43e3844b0832274c288895514be2e1c2a9863503261482012c22f041e1f1c5b98c7d13a61ff44968c570e72) (ReplayFast.packedGroup 6 0x340c4c38b9517222d34584800b0e660ebc6de8dc90e96383c75385671b66174c3b18e75188104be3718be50e721ba410785ce81132a1450380fd01e60414543816d0f8e207c40c89d30a2a2a1c4e98a850c9a1adc097851b1da205b475386e31d0e325415c8ca7195e21643958e7508321bdc51a8695104e02221a8c16d14fe1b8c39c86e9041e0b161628a7a811336a46908cf7192a0ae404c800b0e6a0ea430d8dbd14fe33841978cef0e7208042928363011238dc625404586a601445428a07008a29fc5428885110633942318a82865f0864107835117d10b0604a89c2808b01145434089928a2624044423f8ffa20b44104045808a1e4a0b4c1dd014e0812046cbe90551021e6de861b186901161a9888700a221ec5a280451216240c488852f14fe2a14503808d15162a14503864d072a02bc4ba84ff089a0a545a08a83010e30243e38a7f05820ccc2b687170b0a20844e98514811b02341c881691812156a0b4ca8314fe2a1432686950c9a2f943e98109190901161a9887b1da229fc3138cf7192a0ae404c8ce119de340c68c800b0e6a34845ca83af110e01445428a07194e32bc71b804506a62214441887b110e2a2c028816916f229fc0288a85140e1ff411f8a8314461f1c3f48955065d08fe53f87fd150a193438a858516390116610827f069e011421a8b7d092a2a12022cd2117f63a9c5428a071d0e36a411f8a831cea0b0c022423f9b5233846758a7f0fd2189c3268cf71b7a255428887fd0c3610241f086b7045e217c4548537037a1b342558a29145e26b45cc84291886288411f893c8ab70b042888829066502363f484d5051a08bc28889a1135a14dc3fc408795061c3434a856d04e6168c19d808d010e14a428a44ff94fe2a145418a230f8e13543f4832e89ab19343868715108a05442c28594892b193428886b712aa1fa43fe8409045e22a429b81bd135a1fe2198c54303b60774302432f851a08bc4d68a5682d338dc7538ed114fe189c67b8c95057202646708cef1a06346400587351a422e541d78a85140e329c6578da9065e2bbc1cd8a831cea288c3e38045069e0e140b48c0c865f29fc542864d0ffa2c744aa87e90a22217c42c885b10ba16141ed86b7190a1c5c29b86cd145228bc2ef86f9152a08f405c4045950a146c53f862719ee340c68c8b9515ba3384503864d1d0e2fec6758aeb169a36c42e98dcb0e961d8c1988c091c1e29fc57882c10efe0ccc02286090ada159c38b832f09a50cc653f862719ee340c68c8b9515ba33846758aeb169a36c42e98dcb0e961d8c542851b1c1e1934743870d0e2a211434a81510a4e1dfc30487d317ba159a197c71f17f108e63c385a70a22154c5f1827a80a32a24028863d06a502ce1458c3080a301442238a8680a32a1c0b683531512221c05987871416126437b84730dc607740ed81ef0f5a220c44288370472220c44288370ffa29fc3c38bb500a21d9c2a882a90c6612f43238aa70b320fd211cca7b04721ea4443849908e61ff43d686e31736220c44288370ffa1e1c3a489010c6615dc2884239983e095426a8a46838b24fc277845c81670d4c0598a89110e1b8c24c86f681670d4c544863d0be207141a98a89110e21ec481890b125a220c442849908e61eb453f8cc503b6077453d8a0b150e111c0b687a91506106460f88bb0f8e274c24a8255148e00c4059832f19fa144c42c84ff109608e419841c58be236a4544835310f612647688e0f1c6e221c2398c950572329c6578c0d070a0d3c5fd8cf7013233c4681898700161ccc6908b95075e2b7430d874d14fe33846758aeb169a36c42e9876314162a1c7538447087e11146de8dc518c2303c70d877d0f4a2d5c1dc86211b7a338464a82b9194e32bc6068385069e2fec67b809919e2340c4c3800b0e6634845ca83af0c361d3453d85670ab6134c04a8cab197232ec4a28df9038a2acc63346218c3e18845a7849d0762300473d8e7489ab0aa428984d48c7b221c5438a6d05120a3c1b48cb68c33146471545f195120d4c24c8883110e2a1c22384730dee1ff40ee81db1506181450587ad14fe154468087930a2225542f88b1c8c0b2a1c1e78a6c8be320f43c545c98b0a1b4a2ddcceb15d516762978a868b3314243e0435386a62a220f3c4b703ce229412945958fea14241f0456799ee31222adc7fd19ee0db458e860b10b2217c39586168a931444589452f851629b2265c55f0e2d0db66108c6884ef09dc1b644c98b5622ba23ac7bb0e4511b60128a82882b0da404e4235853608d2205c29b06c60da45b043b7925e309a1a9c02515050d462a88a7a80a3014453f43458dae1ada058c3db016101363c386dd00990c8e1ed8c96846b0da463741cb8aca17aa0d8c50f16e1060e3e6841881130f6c5fa406592fa2a8c265402f8c6a298a012c065150e00943fe8449150a24b43e38a7f144606c404481cb05da1b740c1802f05360a743da41cb925a1ff40448b8912a906c653f8a2300ca2a1c01284510ffa1124542892d0f8e112c0d881cb0dba169c4aa8789124a1fa43648a49005e0d741b1822f0fde275442282190ec228a411a8128847725543c487e9045d060e51187fd125a1f1c43c854f0ef208ec2ce817702ae060c2d389550be21bcc39e8924846b10a45db422f87b608bc3fa402f82ca106401789d3124e))) (q (q (ReplayFast.packedGroup 6 0x25be2cd8a4b12a62a720bdca87053205ea330ca870892107a216ca8114f6166c49787670aa210b433043f38a22280c1f940d794f60f1c06b824e914f15141254557914e20820ecc4910aad075e0eb81d90cc525860b289da92bb03740668cd292af26844ce84088587256c1618408928f08643b3820085b30b6465c80990572325456c8cba894b2a142528a38836712a40d9473d89c21cf22ccc59915011ee667e8a8288170a74205432f925a0cba168c0bd05a102c606480b08477037c11d479199ce29fa391cc8f1505139e54482e50ded09161228722838325943dc41ab835607020d8c673036112562738a8687030a1424a42178702085a364c7910d91249e4938a829287331454441a9814606a2004ca01001124f63c48cbc924b2f8454044939512124c37b423184621c5228fc2ef0a3d242614c8b628e8303043a042d585aa388a481c01d00320732011c023003e073246fc2190ece2642465c26b078d231e21484e907c1173670d8c610b9910b6612842c918b2a1c25f8ad3084118be31786c4918721a42c4cc090b1109d64fd82748b9b39d42e648bf8dc6302437b45cd9c1e1e944cc85cc917729f425f42d59c4a263c16a45ed96d617b245cc71d198522ce2c28712914f2c1c40e48a58b4e02e64aa80b88b9f2a1c3e687ea87b31d9c2e783d909ea152c3f248718bd604542fb486f886a317a429c249048d20ce3c489ff0d9120a60f282211099209e4048c269047241c36e87e690333a7c7478acf16ae12b47174815802e00441df849f06651fae4e984188fc31eb446347db92b60e5448e47d798ca19745ad47c18ffa31e23dfc663099d1eee5bf83e28f731ef43ed47b594f624cc50847ab94062f1a352ca8514061a5219cc95b129a0ce2206c94d0819160603685810979035e03580d680f7198c352401380f6004a380c78914cd1bce0ad890904a517ce0958a990be518a63fe8b968a032a2424c847285ef1c0443782f689fb29fc37985010c510c7610784fc86372a0418e831a8f1733ac68289868eff007c00c807707e20ce23bcca851406337a3a8ca7f0eea306a3a1ca7b0aa224bc1ec473d8496286c415421394f6084c385472d85ba09bc37f472b8f26163c2888b128a4313e44f8868a89ff1f9427f85070bdd106e213841a8367148433f81b30b691c9e42f8b588297052c3f347238e4e04b2043cda9010d1c26540888510450dd61ba89468e0710d452d45fd8bfa2a0a380c90710e20bda37cc92d09c21bf2374c87b196100b6049802c8dbf1e2451646b189421daa353c12b07551a965b182468383070411888a48d47087446246918a9e1c0231ec9b70d8117f651185fc8c4315442ed45fd950627c45b745f1927e13e422e45df82f2108a1afc34b06bd176643d87788ba725545e680b88b5b16b45a545a389c22a8a2ccc3d507a61a422cbca8509322e922cacea70775162e4ef8e968acf288c3e4455b89c2225a2abc497152514be5428499149d13fe4e489cb18b1139e0b28b3c89ab288c67e42fb86220bec1ff44b7925a13844904495886a1762242ca8509322ac2225c39106c90eb66708ceb0bfa29fa1a9cd15070d0d463588b2b09090b4641b81b0808b011454342c595ba332211dc0c90c721c02102ca7b0b2e333a0cbc78915fd040e54289670c9612da022ca7f032e2a0c0228449150a1f1c4e98a23124e046408184510469065e08c8103008a2a242368196811b29ec49f808c832f2a0c53f8b45047622144418a7f150611245428463195220dc0cb8205055108ee53d87670aa2308c04642358ffa1b7411d419795ae065a102c03d09cd04662258a86820701140818449150d040e5428a7f02062a0c2ab8ed1008a2a242368e8710f6220c4428b4505522f3408c8a7b0b1506d65a18bbe823329fc54185571446146c73a8a8708a23a9c0e18c9518e2179c6328ce119d6189c67b82b9013233c4681898700161ccc6908b95075e297450d89550a1a17cc42782d1023206d402887c7102a38dc49389bf15421e6c29241b5950e058421a8c5503b607741e7841883170a7411a416f9bbe1d8a097c3ad0c2e189c53f4103950601140da8161025e040c371818b02de081c573821914f629fc2a8859106a5040e543804508922a140da812f08a21a9435186a714fe189c67b8c95057202646708cef1a06346400587351a422e541d78cad1d0e3a9c0e189610bce319473a8351150e01142248a85036a04bc5a2888502c21a943518a8914fe10d410287ed0fc2095408180f305120da41038ae7058908165438045089204bc5a28a7f1446221c10243518ffa33846758ed114fe189c28d8d2100a238dc481890f154213544278b5114f628a42c289c706a10d4e5a28c7505510b1610c82c4840b2a1c21a816114fe2a143f0828f05120da41038ae7040a1bdc10c8a7b0b5628d45218551184a079a1a8c551055d04be2368a8881fb232c53340519b7a33dc6d48c82808b011402886dd14fd02263e3881880a31e4c1a98089008a01445428a0706b2142c15486df14fd02263c9804500a20d4c5418a87168a220c0a0818b055203cc07e810510f6221c0b68a85140e022421a8515150e2a1428d8c95194e2d141a88c2104fe0d3c768887b02da3a1c0978b1312aa052c42587d3152216742698e371a42325415c8ca7195e2fec67b809919e2) (ReplayFast.packedGroup 6 0x21ec5c240a9969a36c41d48b9515ba36f46e4874b1d1238dc2d5835f18ce14944368a68810b2a245428a8701062a0404281db02e20b8c5448b1f0f5a16ac4048a81125a06a40548a7e810b16ac01588090892046454483c103aa0da453f800100de0114496889109e206a444282a90a220212054ca7b15021f24448846c810b199c2a94083950a2a1c25f8417083e27b40548a81125a16ac54389d310122a245428b8f0106076c0a6813502e22c7c1f38a8305c61eb43e3889f12fa2e02041ca85151212644e9802b10122a041e083bf03aa01041b48a7f0a0201c448f87ad015a023c54184890f8e227c2468847010a26fc12e8a45066e1bfc04140a9950a2a1c54484bf13da289c27d8a81082e24b42d58e371b5200ac404841f1bf23a9c55b800b1da234846538caf0fae33c439983a9027607540ed804106d216ec670867d00e601c45a6878b1b7a36c45ca861b171e1d5456e8e0f18ce126440285011c461eec0a980ad015204f40aa413b95122a1425f8a81125a20240b882e3035229ec09d413d8916122209dc63f150501565438a89150607ec2d48b4b150a015405180af160a0bb453d86f70f1a19344f58c0901ee29943f284c312ce25944bc413995061c243dc405596962a1459a81fd03f607d42d481f10fb2280c3e9813b108620ec09c80950136151c3c6813d0a4a2f940d38881158e114415e825b0c9a159431e86c110c6305401e819d00aa06e209cc51513a620b441d8a850fa6280c3ec8b1f0f5a29ec2998b790f0e193454e82d1126612043ab8749014a206c09c815109ea073c0f3413b966a2d2c54287d903f62a0c0fe81f50b5207c43fe881314f604ec0cb853f0a661e1c32686eb0aba05441fc8c0905c61bda0cbca7b12f2118c53f413b8ffa204c53d8b3516962a143e987d903f62c7c3d68a83027602ac0cb847b0b5207ec5418b4b150a2cd43ec87d314f602ac0cb82530a120f84090811d087514ce1798b191672029223dc0bd14fe1d9c37385450c7212f221dca7b157611ec1e84197832e273c5838978832f094c28483db07c104ee3fe881314f62cd45a58a850fa6280c3ec81fb163e1eb454181fd0b5210ec3c68511163614cc4188643027a1b040d781bb032e04ec09886d2832f2b640cb897890272cd45a58a850fa6280c3ec8a8303fa07ec0fa85a903e2027c04a878d0a222c6c2a488771062190c583813d163614443c686c103762c5444e8c0914ca212443187571026247209ec75b106e04f448c463d8cd218f25a5c1fb151207f40fa81f117d605c4592894314f62a04443892f0ffa02923c0c7810ebd227658f87ad05e62c6405287f7124a22745404481950630244d089ad0926120433f413982722fda5a3c08114750a36404828505192d166048c84892b125454345cd9bf6383c6d4861b1b62377c6e28bfd0b992d0e0ca8268892b1144142849496831f941a84b3d82e22a2259ac1fb15122cd40fd8a891506280c59582ed15ee2c5259aca851286126458a4b2b95121bdc3268972964b2a2424c849296332a2454f8af7092509461368250962b124c37b8a81110e2e22589c2df0e11065e58389cd139e065a583ca8904b6259c1df84570ded2c161e18a8893ff141c4ff4af98ece24cc334863b09f2101c29081590a8a26dc3e1855a8d5f2a143ea8b050d5e0c4a134c76704d12bae5758a810dd202bc2d488ae95d72bac0fd8a890932124a578c93316ed2bae3bc8a8295d3045c42a4ae3950e0a542674ae18ece282a38cc25305fe158c38c4ad99506095401587ed0fd61a0256bca890936124a31fc73f14fd18ae31f862a94eb092c2708a74958b1f0c1294a998cfe2c94341499f923a2d1c48d468b8c761a2a35cc9d310d10ad615a83aa84f7144413d42698a9609a221bc119083d10063fe843687f70464462411382260fec2008a98834f068c35c419f833e069a4bcc24b14c606c2471cb351035069e0d3857e917f1f0432d8119140609cc3dd48778a4a17bc0908252900b25e4542470f8cce30ba0e3c8090516238a06bc1c71589008601080d6881b111c08c83f5106e201420645738ae6267c2b74579950a111c2bc44698552316a0b8c49908d100d60b8828f0069054638a81510e1915d638b88bf0e1d086e0de8817043615d2415ca5703291b5605e84e1105509d643b86d504e92b4e3808c2914cd2b1e543866311012afe2b188e111b92ade04c82d909f631c46534ab18fd2211417a8bf4955308d43c488448cfb2a1c33184be86a30d4454245bb83aa29fc67085ba85ab19f400182d4868709ac1a1833695471e6c3c382029543274c08c841e89bf302424c84df14cd296621a8a58951f274c28a497192ee25c253acafb0381297617f8a7e94b30a1452c4a5b99ee189c5f74a3789320b7c51b4a47941626fa51cc7ad0de928d640484c693db27b454446598c9e1c5a1cec39d0cb1258621a83cf12c128b659a881e9443110c2278a92941729fc2a58a78940f1fb454149ff90be0f824f6c29b053a0da44a149df84520b7c1ca840b1439258e42f896293b714443dd89cb84e610224ddc92d011120661398baa8efb2a1c14a88e88e8f380c70e877d0caa1e7440c874693231e6c2b585ea930f12742568e2a93030b6c50e482b8cde20aa22bcc090932115c26142a7854e105a4b9cc0909321a52153c2a70089)) (q (ReplayFast.packedGroup 6 0xd5c1bc80f9075504b6543829305320da2038c95516b62a1c22480f1098a20240a4821503aa1e1c0f0800d0dc60b3c5258a49083e105c4e982451492292c22488090f0e1b8c039807105262c7442d885d04d630240968848848b0da414c8b1d0a22212c1398245109230241358b2717da2c8a167c8090b4e2ca448c8a7b041e2a1c22487870dc607740fd860514fe107c3df89d3163a14442c28409109209cc60489b911921bd427989db01b1091642e885b025b091426d812c84d714444258b1d1506169c3c386e30dea29fc3d68585109226e40f781fb0e92276c27982af13aa036425a877283c3003c00b8368829313145ad8a87089207544048149051e107c4e98a8303c22c9c16f873f14fd05264048b5b150e11240ea836900e60a24499814883c324cc10a87870dc629fc3b38a0b039b0d7c454858913a905261b48001042a1e1c371841f13a62a0c53f87671416044c157854512f2191c31a87150b1215fa089c71d0b0a0d6a078ca87118a0a6c14e836881df0bb45ba402d93720b3a014c3db1266107c4e9881b150613d44df400d992a0ae4371800d005208540ed81d503ba2d6c1248a7f070a14d46058ca70f2602541078caf0406319407f80fb1976251454686990d3e15ac118871f070a302c6068119037225542fb85c30b8a18144628aa1101223da014c00d00522a1c1b48289023200340148a87005a280c1b48071012601cc404849914fe046455081fb03de280c3c386e30f760f8c1f5864f08e603644a682310b0a117c32788d9158503663d68a8314fe1bfc06c87ad14fe0bf418283f11922237c001893313ea291a06cca81125a1f1c44f8847148a16d2049c49b03c20f8a016c29306d100a608c84be801b04640068029097d00361d68c0d192a29ec1c28b5b03ce00c4016821514062024049800f04aa003408c8a870f5207bc0f9841f150610cc24c839d01b204340778113194e0fac1a7826b01e1036653f870b01b21944540806d055222943a48cbe81e3073426940ef81e203bc1cc811307ce13cc0a488ca87eb1c2c54043bd8d521a4c6538cbb07790eb6008800f001a325415c843b07ea1e1c24c86e3012628544048b0f150e00d42cd893314fe1d9c5d48955154220f451c83ad15050fd608c8a87083a2a1c404828f07e9107620e84350ffa0fd221dc215167e2d6c1c285351816329c3c98a15195e20246328cbb128a262434f860515062a842c7893312aa20f44df43f59266166c3718a7f0ece2a8454188ad141626fc4ea87ad14460f660538a80875b27541af438794fe1d9c4a289891542291c541435f87b60d6e61e89be860f2a04154873e85c72a0c3e189cd03e10b466038234857b1c9c42f84f511c5097657d8af084931aa43498ca7197607f2112c51d07b1085669085bb169907f66578c648397167c0e5824a83ef0aa45c441f58b760e1a0f8ca991505079e53f8ce1075a075452d41cf95020a4455741b9870a163c6064197851209220b8c1d5044904ee5b68a82809f013c2ea412785220fc410a8127173d04d65428453090902de4978b8e816b1e4c2b58a668153340c68c40a79512126416f847280a327744f08a948083190431b402b950a2a2455b800b1da234845438ea700a2020c67b80a71c1e126459284ad05be1bd40ed804103ee29fc6708a831cea1efc3138cef0e6a340c68c80b50b56289c27d80a9150a2a1c0288a89164a076c2d582df09321bd43d68a830dc627d401580950a561cac44a87fd0f2625542af893317ca27cc1ed85c30f86207a015c05115122a1c54280a7164a1b8c16f84990dea1eb454189f503ee076c02087bf016a289c2d58e371b7a00ac5448ab700162a14543808319ee29fc313873519c233bc6818d191a422e541d78e7515062c9416f84990dea12b4707889504de1ff46d489330c362b743aa80b71bf60c1c3968135066d00ae1238b3f00561cac230855f0f8102a653d8c0d012a14ac6108001112a09bc3c9851112aa36a42a4856d0aca28ec1a183071bf602a42dd8b5b0fae199c39e81730c8e04941fa87ba826b15b439540b595122c940ed82df09321bd405189ed0f2629ac53d8b7304de14441808454814f029c544805103ee2a1424c8492814f2e9c544805105be2a145448a8700a216ac54188af012a029c53d8af1016a1efc0ed8b24816b2a1404187fd129a2c9453d8a7f15121b8c05a8a2b119228c42c4845f138e27d45ed40b58dc629fc46688d1016902de6e48ddf17fa12843b7865514f636a45448ea71d123b446908c671c3636c47178b4d16ae16ec5678b5b11aa27c43ba84f91d2e3a64456815913cd02d6459845e810b36f430d8c6c81072a240ea8ad680a32a14543805102fa05fc0fb83c080cf1e4c1ad4051950a2a1c04287eb0106111c2248a8100a22a2424c8a81016a028c05b80af05da250c53d8c1f0a0229fc3718369127e144423b80670f5a15445088ba70f2617d45df8723155a1152028ce37015a04d45138a81125a1ff454384190fd62a0c0288435113d01466fc861b1b7a2a2455b800b194e13ec65787d719e21ccc670878b1a422e541d787550b762d345848a7f0c4e07547078a81150e3a9c7448ed1150639d402889930a32319c6d88a6d1b51014665384fb195e1f5c6708ceb086a014209aca81125a2a143fe8a8902e20b8c67a40ad8b56) (ReplayFast.packedGroup 6 0x2a1a00ac90700e22a52006c00d184209fc5ad81e7042a1e341b881e1192a0054653834f06da134c6068cb9197625142c686d900362a44288801d077a1a3433886730f1a00a43ad81dd03aa19c433986750f1a1b8c33187bf0fd624cc5418a8505c6281c4b28565039601cc364871709be28e44a58653120d00a64aa83db03961fec58d401d8a2208542c6878d005208540fc81dd0b1a32ec288878d003607842b2801d12aa17bc2e28037101209ac1c3802c806f1e3423085770aa6298a014c5eb12a900763df867d150a04643cb401b8dc61c7c2fa855f0d2e075438b401582ca00540068c2104fe2d6c10a85a703ce22bc3c68be50a92006c1b88c95003a08542d3878d0a92157c4aa851117ca1ff43b385c50b7e2af426c80290232112443287c1150a1f6401e81ca803b303413e8c370c2218343078051006e2cec599855f0ada144416f801d14062a1424c8343049e31741308859117d00de2af89550ffa08542d3805d0ffa059410a81190d5a282455086a101e22a0c48e89bf149200da02ec01d164e0bb4490405184d62f4201bc71d0c720144332401d92aa14443fe8b1d081221641398c5d003a075407f401d950a112424c8b4707d5006e0068c2104fe2d6c0f382150f1a0dc464a801b003a240c01b812509a609f41a78c0d194e16340b281bf0ffa00545f289551266180426c8029023206dc58e886100b901de670878a80e72c9c16f873e805308543c38a8702ca2a0c20b87fd0ece1b8c5058073005101c651485d6809709cc4b9400d825a01dc0388c0d070a07840ee8a7b150e01ec03f866303c62b7c0068a850736147c177826d067e01e40a48ca70096114416387fd10c2061a0a4c95116b6079c64a834f146615ac2698903004625144c48c4507e213743ea81491501061e3ee87aa829321ec46e4077825a29fc0388c0d070a2d6c0ee81e1042a0034542839b03f22a1c56385150cfa329c4e984270866046422686ed00ed04b60068a8500e230341c28b5b03aa03fe10a88330b4e19342888a0314fe1e3437187fd155208d41688b1d1452025c42d86c119a229243b4875e812f14445018671012e20da00ac1e102f6036400a836880e307740ed8070812f25543ec8bcd109501c653f86e3001a2a140ea8793192a0ae43f480710dc6003454281d50f2619342c68767012e1b7c07f86e3012e07e43c9800d150a075443e864d07362a1c33e851501b22bbc22681190882274c2198ca706b21bb403b85e3142e1c3426f8247077e17fc239800104da162423b833d060204e207fca030a221b0450187930fd219345258a4912aa1ff42bd8b1b0e2a217442d83db14521b3454a4071842a2d6c6388ca7195e319454880ef15160924302807081df280c3f840978dc6003454281d5012e1e4c33a8a870ce61b8c0068a8503aa21f433e851515de113406c839b0882274c2198a83194e01dc50b8247077e17fc000826d106e159438484df0dea0c0437f409792aa14442c68793012e1f643e988370aca11fc59840779506003454286e30f261fa443e8c9516b60d3c0f384d3197232ec0e48a910baa0b8c03b87ed0e12159426f8cb281b32a1c228867c80ff0e6c03f826d1029025e2888a0308110036006816d150d024e1c2834e807b1b8c316402d8a221e4c41e8576801b003453f40278ad625642fb400d804e0e146058c0d001a325415c802d012e024c10c87670a062d7c6538caf12aa00f2049c793004e0e14605802d181a003464a82b90dc6024c0168027070a303400686e318e228d43be8a831416255458d83db05da01ca049cca70a2232bc4aa803d0b1a20f41ca80d90a2215ac2fb85bf01261f445718408812717ec371819505fe024a06cc49905da1ff45718409109e09cc1ed80ef066615b44bf40938a6e1b2a01ec21518ca025c107820301f603fc5a986e315c61ff44a285111636212c1ed88590b0a0bd42af85f90a96161c62283cb117a1392016c02712aa06e41c28c0d001a325415c87930a2220f4016821518e2329c6578c65152201c40138793037225541c28c0d0a2220f40168215192a0ae46388ca7195e3194548800d0079024654384350cc102063b38551144608ea016c027001a2a1c040826b005902061c28c0d0ece1e4c0dc89550a2220f437187fd1266309c5938081150e1b8c474851503ae274c0e68a8281031f04541807393aa1f842c488a880e31ff428880df10b21f045e1851503a2274c2ab403d950e29640168809163a074c425402d950e10d420c402796b608540f38c9500e2329c1a784d3131229fc3c381c9001a1b8c2d38027025a133a013c51112aa2a1c06c8809163a212c13981d3188a2a4417f88610abe20f425a802d079617dc53d860702ee024c2228413004e0004039829b0122191c169820f01021bfc445818710c6085c01e814906c1061e5408a8314460912048c7870dc61ad438b86730ce220dc0f181f715ea0d0c540402794f6255428882150f0e078437183690122095414e8027030e29ec32381f7041e0fd20c3c6b50ce207dc5408a371116103206cccb9128a008c4aa85110b4e1e1c37181d503de07ec3fe82cb0fd6106458e884b1506061c1ed8585109209cc406855f107a1c5c1e588710ca20b4c59388c901b211ca135c289051e0da2049c6e307960f8c0498658848b1f1c5de41498e16))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4671878a8a6b2a1c22888c488af36c422b453395c229fa19ac33515ee0cea298c06d0b8e03521ecc7ad14460f62296c6691875135e5a18a7a82b3056426b45239b66182228fc8870ded0b861708bb08a3b02544c1450f84fa31345998bf889bb313c65d8cb918421c1426e45039d2e278c74c450182de13cc2424117870a045c64a448d994e123227dccc7091613ce5ef8dc489e3184c02144e589c21edc12544df84321d9410041ff8f361e340ff44dd989e294421d44db86022cf226cca830c76287c4f7813a89a718ec54144b7950e1ea426344718b722a121c2c38518ca2fec56d809286af02bc11481fe85ab265416a43438f5a11ba16ac49d05aa38aa19ecc2114de0e92181c1c318c908de0e18c4c840f2a04511868e820b12641a141018ce608da012c96512ce0c0c50d8025150e2a244d989af13562d240808565004904063f68255040e0cf44048105020222d43cb433d89320cf45448a8705e20c0416f82ef077e2a041b48a7d19f2105c20f89d3124a1fdc3e384b70b06228445185e10bca01a429b433d8dee2a7c1ad89550dc629fc58b855f108a2314149822e86072a1c4f689b31512009418188c507ba0f7c462856d0ad20bb4161833286072a1c54480250ada26cc4d587ed118a111c1ee83df19362e344ad82ed0665081e22389551719063e2c9876d0ba106063a787570e1903ae543816d118a145414c8293031e0da4103802d0411009601288c5030225944b3833d1436255440480eb060224b449040eb935e26cc0c0896512ce286c4aa8025136a26ac59e86e314fe0c0c07587ec830325540128a87151226cc4da89af13562a0459286e314fe020c0ee81db0e2229841558181097e104c404835706c316145fa433d804a2a1c4f68181097d03ae4038255017a2a2424c8a8701d62a2437181d50e2229fc38f871d07b6143c42b40eb8dee124c4a18b1f07820c0454087ad02fa107c20b89d3137612dc07587f6835f0aa433d41118f8e24b44104025950e111c22483dd151226cc4da89ab1692134c0888ccd092611c454087ad0f8e221c4a1801105e21ff449687f7177602c44be8025137e06bc3f6870914fd00961ee8493151233345408887150e111c2e789f1004a097c13182a1053e09543f6870914fd06be287845d01e61aec0d788a28587144416141118dc62a1c22383df07ba2a244d989b5135e26ac5a481d514fe1c4415585850e3e0d3c3fe83610162256c129811104921fb4589833c869f25341a744d392aa2a1c4d982cb0519060e54384350305131653f855114461d4225ac809050a25341ab44b3939e1b6c39244af89f224cc40d449b99fe0d4a13dc5a704f50c1e231830684ff09fc6328bfb15b6332a246c10d195e2fec08b8c95199506d654087c7144606d439f40ff8e6203fa16ec43d08821ccc05482dc832b030c0ca4127824e29ea089c71f022505ce0868172891737845fe44899bc2303a242cde10ec512066ef8c0e80372c2400d447b9612372a23acadd0035115e56e8dca85b30b64677445585b233c2005c2d90015026604c8cee88830264678443d8132002a13ec27d0c1510ee13e8cec870b0e142f3442d870a13ea13fc27f0bcd10864e98119084110a657c8a7a883b2634542412d957204b2169c78f05a5106e2168a7e88271efc543440d8c4229fa1bcc37915010db61b68a84824b163c09243f5852a14c20fdc96703f506de0db8a86859f0b3c54243c387862a22134c26914f50fce50f865287d70bb454443e7845226421e6c0bf0da90ece24f84de8163031c058437d87662a1a1a4c5630691074e0e98a7a803b0df400e43cb92ce18aa161c119058506c63ff81b0837f03240df43bd92aa01521d6ca810cd60aa423a824a873b19a44db868a8383200444481c081ff1ccc07f4149841e052216ecb9505f103fe07f82f8821b09fc27d40a999ee189c05440db821a01ac06d425185ba09421ccc6710f1a0fca1c1c9330b36267a06aca7b070603521cbc429152a27e442a4107820e0f321c3ca0319c906060bc818101dd0de65118c2a86e3383c4cc425784ae10d43ef436d893214ea1b0c119088e21521adcc1d15110d6636e87610f010d5e574884a869f1ff43b943498a9e1c7c470858682b329ec27c8158867f1b743c487e8860b32e465d89030dae066a180cb2715110b4e12586310e1d0b4645d8a86859f193435242c798c22ffc5ef861e82ff2a1c0bf84ce84f316842b2854884db2544033426b94662ee2124c7c30d3a23bc1a48a80848b1ef4125421b87b60f8450185090fe9059654381650cc107ee4e7862e83ef39d473d8c0083cf255425741e3805a112a0f0ca7b0a96101a0ebc64f0c9a14ba0e9ca0f0a59074654186350ff107361cb80af05ca0d920e5ca8705160b2a0dfc0df0e6d06e653f87750af906de220841a830f2a040c3846c832b1f943f68456830f11dc29141258f2604920a4c16d096504b619d86ff0ada302438641258a22255441e4117994e19740fe40ff8f162e52078cb41150901fe10f8c7a80e710fc2228a9280e30a2c413405d818e13d410d8817022e1ada028c7ad163d00f65418a810e7e33e43e388830b9604e201bc7c7125a249c032402d80aa255200bcc190c15004600b8011078100a63ee8a0317190076108843d04f1006e3a5874d17be3722006ca7f001a) (q (ReplayFast.packedGroup 6 0x2a2428887fd0b4e0f340238c95057210f43138cf70e6a36a40e88c2104fe1104054834b1da22a245438179019e24cc4968c0d150237ec10b82df0a7e0fd46708e3719d633fc1a9847509420c5c5438a8902f2076c0ee80d8862f2c9424984971d4e1454300842709f6330418b43cd92aa20cc1f5832107c213fc1ed8639108a0cce2c486c4862f08dc30940cf950e05e45418a8f067e2a243fe80cf00a20c5c54380470b4e0fd4200431795021f1c088892707b5033e0bc81db03ba0362023cc95057210f43138cf70e6a36a40e88c2104fe1104054834b0f121b7419f8a8702f22a0c54485111da21ff42d38e0f14f6302c3da876714de24cc21d84070fca33fc25682df06a6338423a82370c2636c423d85010ed60c5c54780cf06661d6c75388f1008e20e471b8b3d0b7e1fb43008a5f0b0d0cce53d87fd11e2116a18bca8914f61d9c3da840705be2a1c0bc8ea7079907463c486dd067e2a0c11a8a8702f22a2428887fd0b4e0ccc04e81db03ba255441981d10e920364190862507c2255c1ed840d13aa15742c441d1950e05e45418095013a076c0ee883312aa083c3c486dd067e08d428887fd0b4e0fac0e88935126624b4540810f01b20c844ff83e110220c5a0e8c955012a08a45418235150e05e448e89df08162a0420880d903a10cce64a82b9087a189c67b87350dba0cfc54182351b522a1c0bc8a890a223b443fe85a714f6302c3da876712660e142038441095a02a4670834b19d633fc1a9847506661d6c5258839008e014424989f51812094c2ff87c3083e274c35c882109fa1fb2199cc95057210f43138cf70e6a36a46058385088202a41a58a870b4e29ec3b387b5080e33846758cff06a611d454482df095a24cc3c486dd067e2a0c11a81790a223b443fe87db066629ec64a82b9087a189c67b87351b52302c1c2844101520d2c54385a70ece1ed42038ce119d633fc1a98475151212b449986dd067e2a0c2888ed10ffa164c023891d092630242f44333866625544198aa10642011c2df44fd8a8a13f21f5c3eb165d173654486f709260c0430f40479b523a9c0bc8e0f03b6077400680d91b6236f423d8501008e1dac51183d90b99101e54084070e85011e15e89f506be03643104035808e00d2315c1230cf118a662b80d08c4b1b744aa878913fe321442c83e0811b154404644ed8cde13b22f4c64d0bd21c02310caa10c31187e53d841b0b361d5c56a4313834a33ca162c7d310b20c4a127cda91b7a186c16241058f4e1c1c082824e8bff04642288aa88bc70bb44438bec8b7724b431444b3950627c431d86dd0f120cfc4aa88330ffa08d428883e10642217c42e83db10d212cc50c88c68ab736c4042447f9d2e3a644c9840519011036405881103e10dc623b85fe846b29241b842178866085a0e8c8330ffa25543c486dd15061f1c511823512c6295c0e8832086671e2436e823512aa2aa423f8c090ada178c4e58332818329ec3b3892f0fc6103406086e689671914259440794f62a042a889331506187c1bc81770fc90f3653d8a830ffa24cc15e8ed11b7a166c3b386dd079a1b7453d8a830ffa24cc15e859b0a221d9c102855101021f8c2e1824b011a14f439d83db04a626fc0f289d3086e21421e6c5cd004a154c2e887ad0b75091653d859b080e24cc1e68545048a156a30fca8314f62a0439f85510b860232305c3010e7d182650f8a948b1b252c494891c89af29ec2c680cd09ad13ce70784f2819f182c3048527019e321423f834718122b32279c7a50912386a12cce0f0eee1dac70d84ad1bf213ea11bc259046d122624084f30911162e2c58503152918661ed8bc904a5181e6de80e70c0d185619f85268bdf33fc21d85ef189d18466d98dc51549183e16d8395158106fe68681bf1a15182e06380c90a4d182606e80df0a4d181e30d8cc68c0339d470784ad193d137626e8a868bf7297c3f1824a893b36a465a860909110fce3dc8a8486e324c41f941f79da20dc424e83b103ed12ee25d86d280ef110403b81f487433a2470186251c2e0e82265c71f099517e65ab85f59da230fa25ac7dd096917be0118c808bcf2fac3d741d18fc60cfc2868a5f0fca092c3f681d08bcb01543d745e18f5a04ec4ea815b158909a657d82688b7f0cfc36e87890b7d17464e98660861f00944344039861e00e21d0cb57159e0e8446a849d132618622e7c9f506bd015e02b806889cb0aa427245c7801a36c22e1ca8312ce07420a5c6dd029509a6539824a82971c7c0a582688b7f21a41718b4506850c0e65783028b770b8c5eb854b10d1135e06e84d68b73241c11845a9954223922d0c1d515d61eba290c7670f9620bc290419f833e056c12940f1950a1d9c60980f105fe1f6445386ca8b3f185c0438e048b270a5429a45879bf6331a2c1cc610911135654187c709a90b3607382cc89f736c427d457d99d6126a078c53301e113ee23d84fa89e331342784577950237ec3a3436b85160dac3d845698c2a2a1a2aec30112420bb454445218c761482257c9f1095d154e54484990de915261328143027d151e31c86c489bb0f3c5e8407983ba076c331407580ea01e419a418f8f1a2a6a060c0bf0182063a245c48d074b329c6108a7b181629bc1d284dc859b331c166848a87ab21ec1ea435d901224d41ae891a8a7f124423c84728a77) (ReplayFast.packedGroup 6 0x1954045899313ea1e746068237073e07ec1dd8e9f179e2d5c47f8c731c1e380c0c883f70429022e010802b00422a1c0bc8e891d4e2a141e581db03ba104c3fe866113a612dc71b8dfb150212b469081d519c2120404c80a9172a093c5418e75014e1eb46d48dbd1782189c67b8251075e11d430d816f0ede1954107851d184211f406289550dc622345af8203045606b40458cc10d4628f40b180d1181a05cc10a81911c0631cc5ab8bcf0f4208dc1cf81fb07763a7c3158ab4835b00845438179150a083c1018499035a0fa20b1c1630d56132a247c92d10f61662240c10d087b233c610443b8e3e12ea20aca6906310aae32282ab0dc62b4a206c1db03ba2b1a205c7850f322a52203c1dd03b613721fcc1d511d50fde01088cf184225640b98c39186e257430687930a2221fc1fb43eb8f5a2e0a1e6c9590b4a14341f34027979e146c013417582ea076c57343cb950e05e42b4431981ce36c412c8dc50caa31843ce84f306310ec63ee894d157d0e8630d8480873b09541ad4351874e03a42fa40278f3a0d42010c0271505007e00f80208387070c0fe4321846e0c820b9c1c302e50e5e3b588ff0caa17e21a8c2371d3e0c86190839e863308dc5ab8319073d0cce58081fa86430eec0fd4319960607ea174ce7b05d10c5e6de861b0ea90c561d88e9086272b3c3cf42e9959e3a42166ce1d1c610ad670d87768503386c718426d887a1cd2005c00b0e6909463988734848b10f439942379da212e20fdced1091d065603683f881e303c454140bf817e0652075c0c701d5015e02b8a88818b0b7c29f40c38186031438741f782da105a0f9c1fb150507be140825083d30b3430341e1870a10ea0e9c99b127105ce0b98c6483a322ac3f941bb89421dba0c8cda90ab501f642f807c823b286450f839681e318e40d5846a81d703743484027804e2a1a05ac6dd0b71009e01380371512169c28880eb04d9009e2d38037046a2a2401385a1006d009e02686dd0f0e02d42888a310f1a1ff401b87a3129a013436e8027016a28ac18c860307ed02d605a88b10d5a0d3a042ced115122a047448a850aee2c942e3808481d7242420a829311010346499835e819f33dc313849a8123213441481e880fb2a0c3f2854707b5011e17182fe806f024454180370c761d9454381790dba011c54085690ffa27c45cc8110808f024454381790ad21ff4541803713e2024459281ef0c761b741ec876502b615fc4ea807d0b022fac5438179008e2a240488b2503ba126416f8057150e05e420940478b0a011c288865b0cc216cc0c8893501a103064d28850812300dc5428091150217f2048ca8905be2a7c5428037012201440f984b3150e00dc22880ea812300dc5428a8313e21b7431d87650afe056c09d87c305fe13dc1ce407d950e05e404880cf14f601f45408551006e030454140cf8ad22a1203ec091150e05e42b4803715122a0c542807d0dba024453d85110b3618ec3b28a8702f20e0421a87fd086e13b420b8bd105120a3c1b48b1f00a20ba42bf85450e36092c3f687d901e221941a8885110e6254c433409194f614442cd8037150609144f884f903c21ff449980c30dca19b44e288ad0a42094c1e581bb150a0f640dc405593a6107a01bca87006e2a140bc8091151200dc5428055019e07542f340cf9512033c64a82b9087a33dc31387351b522a0c01b8a8507b22a2454381790ba21ff40238c0d070a1104054834b0c36047401b8a8515122a1c0bc813503a20bc406c41d1951205e459e81dd01b104766de875500aa2fac1078ed11cea383c2a98b3d001a01dc6d880e70a02021412c84f309120e9c70d811d15122a1459e81dd0932015c0bc84b6823b38dc5ab811d013a3a9c0fb411d950237e4496889f1d4e0e82067c5e31645027618a830d125a1f1c31440558ffa00dc53d8a85150e05e454185d107b2011e36e89330a66173a01bc7fd1512255401b8a9f03aa0b7c18080510bca187a01bca87006e255402a843515121ff45418179008e0b7c177830105e22bdc54081830cbe11b426e8a23051e0a940ed85cd06262b42023ca87006e0e0441987890dba1ff44aa81790a2210d421b884b0fa6015442785a7008e027401b8a8903b6077426e409d80a21bdc6048845190a21dc090811d045202741048a7b043224dc1e8857b00da1c542bf86850c9e2a9c34484dc808f1e2436e8a8707021ff44aa81791512144421a843710961f4c42785a7008e076c0ee84dc808f1bdc6048845190a21dc090811d013a074a01bca89006e2a7c16f85e3150100de5418235151214443fe85a7067e1b743c481d1019e292c18b80cf008e07443c48a8702f22a0c54485110ffa169c0168a8f0a6a14540bd82930866109c679836904560874028803706b608dc24881d9126a23d4496838d0bd617cc540856d05220ad44124237950e05e40678515086600b4544804702f614d41498cf30456109c1b488f11c6e2a0c5478ea7149632540e88c210f121b7419f82350ffa0d6c59e8c0909222cb46608321108a0ae421e862719ee1cd46d4827f088202a41a58ed119c233ac67f835308ea0d7c60682370c2636c423d85010c02331c6fd82f502210c86540811105ee175a18bc95509fe0c841f083db081a18e4422855d066500de16f8301006e2a02067c1d10f121b7419f8a83046a))) (q (q (ReplayFast.packedGroup 6 0x18d45b340d5979e021204dc9550b1e3372042c76f152e195473d87a11d1a3a8419040578ffa015a035c40710de2b9c0d2841680d313ec1cb4057950201ac16f80d51bf600846908481011632544678c2104fe1104107817101522e5416e8a8119c233ac66a801b0942015c0428a830a3639d406280a31c6e01ac2d5809b00d23a1c2568161092e2a1c753853501b2103424a8515042e05d46018da9084e14a43cd84fb052228f41c683971c1e0adc35387ce81ab103437b4085804201ac107840d0df501ae034806b0042028c71b8dfb1a4212040458c95119e308413f8441041e05c40548b9505ba0c5c2508e8700ae2a042568ce119d633543038a831cea146c75383971926383a035c021041e05c40348e8700ae058437d8b5f12aa1b8c3f489ff1bf600846908481011632544678c2104fe1104107817101522e5416e831709422a04256800d0c0e1dbc02b84ab1cea3a9c20381911c0631cc06a835080d3015c24c806b08a609c40428a8307b201a404d8161082501a65418025029a01a44e883ec81ab385c6498e0e810b0084035820f081a1bea035c05712aa27fc0b08a83004a0f642e888690042083c0b8805709322a0416f86f70dc61e4c3f44057950a058402b8809098d015e5428a8105be2cf42068793150a00845408a8302c22a1c16f849900ae2cf40ee89610ba21b8c224820f02e2233c4aa806b05be0084542849900ae083c0b888cf019a03742af84cb023a193c402835b0a5600c438586ab0bd901ae0428e971d32264c5348ab513ca03441ed8507068e01ac32d8273159628ec32785eb0e2e239c2d588b901a90216010802b1bf600846908481011632544678c2104fe1104107817101522e5416e8a81150a12646708ceb19aa006c25082df00ae2cf40ee89611b5213ec73a80c502c2223418e822b010a11244f6836f0bbe0e2429440859c6e3a9c04240d581aa206a08ec9550b1e2bfa045c08b0bfa1ff45438021023a25540bc815d15020b7c54189f10c76022c28d8b3d1d0e39d4573879b07ea38dc2568dfb09020fe467b862704da34840958da907523a9c249805119c2302409d80990f7a1f0c0548b9508ea1284335878f0fd206b4422850719a6034460683bb19d6335427d83971c1e15ac1f38ad30c96286a0aec11d03ba076c563411d823a022c2fe411d80422a1c0bc811d15ce1e6c54081970ffa022c4aa89ff085e0fe4541863b039d04760cb8a87111e113c541863b00421b8c54082df150e065c3fe808b12aa27fc0bc842f07f2223c20880c5088604743cd821d07d22ac437a858908fa057409d411d832e0084543808b02f21044541851b1cea04ac6fd8d2107f21204670809901522e541278a810ffa25542638e870c3633dc313826d1b520ea46de8755094212b475381e900422a040628197150e022c0bc84111506146c73a812b1bf634841fc848119c202640548b95049e04740108a8707f21c7c2af812b1502065c3fe8179098e3a1c30d848119ee189c1368d211b520ea46de87551bf612842568ea7011608344468c7d014616ac0008e37072e383c3ee8a3317e6284c134411d842e008454383f901161b8c3f487990f0a065c4478443150618ec54082df0ffa25544ff8179085e28840ae826709b204ec2438589023a1a0c4d88a6083d308bc1558e0f072e083c71b80a30405065e0108a8702f2065c573879b10122a041fc808b150618ec4f8895513fe073e0d68a8313e218ec045805102761ef4335878e835b2a0c2498051181204ec3e18c84832f2a0c54381db03ba1ea471b880912aa1b8c73a812b13e2022c28d8dfb0042348454383f90902338404c80a9172a093c4ff861b19ee189c1368da9075236f43aa84a1150212b475381970f261fa20cbcc931c1e0e5c74383d9061d057623b87c305fe073c1f581ac82572a1c0958285110104ae04585fd14da2a1c1458e3715da20240458a81032e008416f8a830a3639d4269837f095a37ec4aa8dbd02f22b9c10e822b04521e6c1e58e8707f23a9c2408d21163e1bdc20b8051018a10dc23e8443034a31ac6708a21165a0a4465c81fd01320b743c58ceb0eaa2e5466a84a103d20e5c70787dd096a0aac1e68cad065a215432582d715f60eac135812b04421f3c12982ff0b56057426f8558832f2a1c0ed81dd079e22040108a8712aa05e40ee81db079e1b8c1fc808b0bfa1ff454089ff05be065c3cd822b043a1fa41f486f5082e106420880c50f5a11f422182b104a20d820cbc02101162a1c0bc81dd03b617f41938a8105be25543fe89ff079e10bc541863b0dc62a0c54386f5083210443d685e1056204ec10c880f18fa065c58643e98dc630242088ab0832f09cc0cb432795020b7c0ee8a8703b60f3c0bc849708ca105c20c844308620ac40e78aaf041a0c9c0cb8c7c855715ac51982aa876328cc1d8436189a22bf41b041638fd2083c5af408b950a2a1c010808b02c624b445a880909b606a42a143bb887a05ca128c06d035b2a041488a3d063d058e54082df01162a1424c86f681172a0c5428a8702f219841e587fd0116274c371863b137604443438b988117008469081d519c2120404c80a9172a2a141e58da903b607745438179082636f45e0862719ee09441d784750c3605bc25b8e370ffa3a9c3718e89150237ec25680a7049e2a0c73a87ad0ede) (ReplayFast.packedGroup 6 0x36a4605842d150237e439f85fd110e32541c281e108821874122834b172a11d4250803d153e335201eca83150237e473a803d01a9073e59e8b250c1506b61e18ea71a4236a4605842d150e29fc53d8a83000e243c39f8ce102ce0ea404c81cf0c3a2e5423a84ad05da2cf47078a6f184233dc66a86271b6211ec280876b045e06b40038d211c1e2a1c1768b3d14fe29ec541890f0e7e12b46708ea719ee073c66a8627181610b404c861d172a36a46d8847b02ce0ea423a85010ed623c411741ad802e06b430b8dfb196a1274118ce03046108be6d48db1150629ec5378c210322122411782319c2e03a2117cc0b14f6380c7028dfb010e045c30b8c9504f908ae2b1871f0e250886519864d0f0e1c62074ce7501d22a0a003c7fd14f6001c0a38a7f15062cf449982bd163e1eb4106421d99c21e2a106ca8514061b744fa853304a60b140f28b2a800f001c3fe8a7b126610e20dbc21915021cfc2a8832f11060aa43c782ac800f06dc1068a87036e2a0467081cf181610b404c8ea71bf639d45418d21000e186c6de8a7f1b5233dc313826d07521d54250821d036e2a041728b3c843b02a45ca824f034233540c88e03034a0e9c013877903d1083654082e5153d07a670784ad132d073e6058ceb030230b404541b7800e061653d8a83150e05b43e38a7f05da2cf454281850432251c3c98739036e07141b187ea830b2a0c1768b3d150a29ec0b68a7f144624fc2a8842509de1e4c0db835701de2c2c0c285fa836f280c2888a8314f6163c3fe89550bf62c7441885c2800f06dc53d8007127e29fc543816d0b1e0f0c0f48a85163200f20dbca83000e06dc0e78a7b127e10020f4c4db0655073e53d858e836f2a1c00381ad94fe29ec0d682ed167a2a143e3893f0aa2073c14381b6839f05b454741b794be1f1c51185cb0fda135443481f10e8226845d0403d951e00f20d6c2ed052a0e443e3893f0aa2164448b891106ca225c44c830b008a05b425f40a1814229ea003ca7b000e24cc2c78400800f0f0c003412f94f628442b040a189ea22b44398a2c800f29fc53d8c0b1bf62a1c54082e5052a3a9c0d6858f0f6a022c653816d036e001c53d82e5167a2a140eb8a83127a135c33987e5039e1bdc60484c2800f34840f484ad14fe0b9459e8a851926383c6d48627181610b467b826d088214ec1a58b9508ea12843b5879303ae0e4473a8a83052a29ec5a4896707fe1bdc1fd8ce108fa302424b83b30d6633ac2b6856504e6335427087ed066a20946d884fb09820bf40e488ff192a07340978007074e32d405041e9967a2a1437b8051151e30245d0886883b32da425f41cf8fda1bdc6048a64835b114414a888e835719244c341a5895a31ca0d0c4ad0edd05f650086c881d323fc074817c80ff2a1c0b6807f036e07620cec9e904e9065e3f18386830329ec5378c21181633ac0b9848a82fb0e9c01341758f0e06c40ba417b901222d20b1c38b02c505d61258b370c8e08c20b8c64f0301059e04c824482c70d9c1b2415d9816057453d4007981629ec610800682c3302c19e8a7a815b39ec18a80ad010a08dc744839f0a360cca050c0a1004f2a14743802681ab093c6d48dbd1782383c30d81911b620c642798e031d2e3a644c98b571c2e265455980d4812f08e413c809682bb30845378016816f166c05b414d87320e1a09ac6111c0504ae09280d0823b05f425f41178f8e27c42f840f185b60daa003ca6f000d03666268a5104f901ce2948073083d02b618987a10a363a22052c64d140614443c9842a813b04943e0409b8a120d12045c42d022d01ae39782d280af091c1708be680430b6405440018ffa00840458a8700ae083c0b0800100d614d4206851505262b9c37d8b1f1506274c496852b0f5a1f1c62b813b154e1a240d0819c80d700040108d210902022c64a88cf184209fc107817105ba11040548b9500d636a423a8ea700ae05846de861b178205bc496809b00020084045806b12aa27fc02b892d0c3634842408c95119e308413f820f02e20b7422080a9172a36a423a8dbd178205bc75381610dc600345418e7514461f1c28d809d150600942e8867f03a2268c4d38a60813b3a1c04e805700422a0c3e38a230dc62a1c107817102c2028c0c581630fd6104449388d6813b38dc18c887b05560ec4191409b98de1bec71b80ad0352136c7438a831cea146c18c8cd519c233aa000ca85000210340bd812a8003015c0108a85125a00040ed811d02cd0006010808b00d6186c6908481192a233c610827f041e05c416e844101522e546d484751b7a2f040b78a8702c22a14263818b12aa015c4968a830f8e288c71b8e750cc2274c7448ea70002221c17782df0fee019405289250b62264c31c879b11461b8c00681ab06310006010808b00d6186c6908481192a233c610827f041e05c416e844101522e546d484751b7a2f040b7805702c22a1433089d3150e131c0c58a830222216c42e885912aa24b43e384a914be288c71b8e75084e10cc24c8e891d4e1bdc2a986e3001a06441d0809b0b5602b42958401063200042818a690c66036411e840a8137015c54187c7144639d4010820f02e20584467888d063a2d7c115809b069a02746fc8e0318e62d5c5e780851c2e383c078848e825704d41e0411d89b606a2035ca8702c201aa06cc43b0a4a)) (q (ReplayFast.packedGroup 6 0x280c04e407f85da1f1c08b8a230aa224fc543816d150a00ac2a988c50fd601140e283110f920de40db890b055202bc0ab8aa302262e4a02ec05d1c1e012430d8dbd1a4236a4605842d000e2a24670816707521d5453f81d5013202a45ca8bc102de2a04256876b1bf6093c16f8ea70dc629ec54189f50f5a154c54280e9139e385c70181910082003202ec0490c3636f46908da9181610b40038a8919c2059c1d4875514fe075404c80a9172a2f040b78dfb049e2a1c0b68ea703b6077453d805d1c1e012430d8dbd1a4236a4605842d000e2a24670816707521d5453f81d5013202a45ca8bc102de2a04256876b1bf6093c47f8e75074e2a0c543816d1d4e076c0ee86e314f604e407480271c2e2d5c7018e3703221ea449987fd001a13e43ba842f0b8218ec0a7807f02b225dc0618ca080bb022c10a819100ba38dc3d48461013904e675381db03ba1b8c25b85d102f638dc1ec8933015e0174089854b032213440064103928a0272042cda91b7a2f040c88db109e62d5c2448e0f0c360c645e78305010a31342cf8e16819f0f7c1ee86fe815f1ff406840ad8ffa12ba03fc9f10dc624cc3fe811303710126003804903aa2a22034c5cb0f7101260348a7b14fe01242a8893f00fd01a653f8a7b009215445448a831446001c37187ef0f8e01a454285fd03b60774543866302da1934056896712ca0fec25f85150fd63284022857102720aa426a82df06221cec29e847304a607944b940ad809229fc53d8a891506001c3718069150a076c0ee8a870cc605b40578a7f1512001c3718069150a2a1c0b681db03ba198c16f80ac815f1cfc44380ad950e19343c9815c80ff29ec2c7889a80d3001c54481dd03b6019e543816d082501260248a8680bb2a040b181a11bf6380c0f483b91c1e385c2568bad1cea02b454140499512001c0ea81db03ba198c0348a8314fe29ec588893302da2a043718a8f099e14d433e8419150a04640e08a330c9a1a54115827300ba29fc5428a331506193434a81c100ce29ec588825500922b94055824b031a118c10188db16b90176173885308ee172c3dc824b08e2287c08184f500ba205c3ca878310ea121a033ca7f11d2019a034cdfb1b52302c2168a89000e33840b38a7f03aa0264054834b03b607743318535011607d423a84a102da19f42268a7b15062a3c0c28419150206b43bd80c5019e133c7438ea70a36075c73a82df126612b470786e30b1e1ed43c9815d0fda1514233806902da073405783670a5225d43b382350d9225c4157890b00fd01a64eb8e37001a01a20aeca830fd21f9454788c303b1033e54084ad1c1e37ec6d48c0b085a2a240038ce102ce29fc0ea809901520d2c0c080cf08ea12843b58cf719fe29ec2c78a6f184205b40ed81dd0cc6133c7438ea7150606b428d8e7505be189c06285350cfa1064653815d089a184c6d884fb01d20e5c70b8e371c06318c30b8d2103c6118c1b384290a5232540e483b4835b001c0ed81dd0cc623a4542418584aa0dc42e5405980b2198a0b1ce0f095a23fa096c79b043e0a44096405980b2293a0a6c78704f205320b0cc0b14f63084537827c829f27c43de85bc800f001c544412f8946198c0a78a4e807b0b7c3d6854d094e302436e87871151001e53f803d150629ec00381cf150a04bc499876716421ff405082df163e1eb4106412f94f62a04102830681b329ec06380dd17b103561128a7a817f2454482821a8097012c096408d8952074203fc2f70aad00f653d8a7f150600f458c82f30e7d00f6541803d0ef229fc53d81cf150500f65418a7b14fe2a1c0e78a850a363a1c0b6803d0e7206dc2568e0f1a4236a4605842d19c2059c1d4809901522e5423a8e75043224cc2c787b510d61f94046808b19d633546d8847b0a023a9c05f8a7f150e29ec54181cf02da00f439c81b7011a3a9c2568e0f1a4236a4605842d19c2059c1d4809901522e5423a808b19d633546d8847b0a021dac108807f032206142448dfb046102fe71b839709f637ec511832f0e861f1c52f85c30fda1394415407f815e0b7c14a8163052a01fc273408d94fe2a1c0b6803d0e72086453d89330b1e21ac3da8a83039e2a1428d8e87036e12b416f8e0f1a4236a4605842d19c2059c1d4809901522e5423a8e75041608444768c2d01ea03e471b86f701aa2cb4753808d0a2a14d421382bb104902366de80bf03ce2f040b78397198e02346fd40d5892e2ea437b4067950a254453d858f16220364033850b0fd900f65418a7b14fe00f40da82df153e035206cca8512a229ec2c789330f26019c51988d30d5e1a7c628812e81ab00f45418a7b14fe073c5428c92807b00f406a82df153d035601e84ad150629ec53f81cf150a146c7438ea7035a38dc7078e7514de30846908da9181610b467b862704da0ea406c8d211b5229fc3138c0b085a33dc13683a9007a12b45418a7b039e2a1428d8e871d4e06b471b8e0f1cea29bc6108173088208745ca847501aa33546d8847b0a020e5c53f8d2114f62a0c0e78c21181629bc0b9842d088208745ca862719ee2a146d48db109f611ec6fd849d0bfa185c64a8ce104f90366653808b074a0584220821d19aa2e546d8847508f614041cb849d0c2e338406c40d599c233aa01eca8314f629fc54381cf150a3a1c75381ad1c6e29bc610816d1a42) (ReplayFast.packedGroup 6 0x2a1c70780070c0e04d409c8e17059a02441458e3702e902465e8800680e32a1c038800701220a3c1448369092502460358bd1000d01c6543800715020244147828906d2147c038409180d62f440034071950229ec4978a87000e01c2040c8ff02e901ae541806b150e001c0ed81dd079e0242035c05100d61264604808114f629fc31d8775161615140428a7b0e5e0b3c3f687d905a501ae53f808114f6131454082df0c761dd41a18b0b0a8a18ec0428a7b0e5e1fb4237894100d5024653680068103001c5bc808514f629fc0c180910b361b740408c090bae03dc541408181020b7c00386f703ba076c30240f78f0e29ec3b380851406193423189730fb21f4c1c382ff0a8a1424084819081230204605842d19c20264045878b02ce29fc313818319ee23041a983af062e36f46908bb301ce06b404880f701e22a0a07bca87000e07740ed83cf14d903c664a8d211b7a039c07b8499000e2a1c0788e3702da10d420f818705f601120c3cdfb0c0e058c73a80850a363a1c0ba40f799ee29fc3138a7b19c205842c78793024a255430b80f702f6058c04284ab09323a1c003859d1c6e06c2048c081000e124c0ee81db0c09020604081b7150502060c18085140619345438e0f1a4205b40da80810932024439c821900fe2a0a048ce87181610b4670809901161e2c0b38a7f0c4e33dc4608353075e0c5c6fc8bb30c0e04e453d8a81125e0214501864d192a001c0b0858f0f2604944aa85110c2e03dc35b81350956385c16680911cee167471b817481032a1c0b68a7b14fe2a042a8892f000e10d41e2818680ff12646048a7b14fe2a042a8892f010a0204511897316161f4c31a8ca100fe15bc4bd8985098502462888a8702da29ec5408551010a280c0038435144602440fb8c1514da01141528198836b001c0ee81db0c09061e540841f0a3e061a0c1c1c3093e29ec53f8a81125e06d417882ef110e060a0e1c2df093e075437b41b794fe1b74540808514f6308c5118081083622141c340978f0e280c04b4183950e1f3453d8551000e060c20b828f030e1ecc1e241b5893e075437b416f82de1152086c10d08a906460c886b6836339d40ba41ad9c1e12b40c64009929e00220d0c8ff0502388c712898f1c2e23cc5fc84f1188d064608d83d080532534014418d8c3604ba0bdcdbd13b205ea09acdbd026902463e98090830b1b846034181979e1e840a7827703f605740b28e9913260b544c5402d805a00aa0bdc61b0b05044e256811282eb2d5c1dc879d029e0e7c5e7815d03f505ce16f855282df10b40e1808a821b1234086830282cb3a842ca415d9d3e16520accdb308f5053e7538236829705bc15a413989420ad2097c16f0ed50476242876a822712143b740fd858e3812074cc611c0901ce0398a8681b31b7411040d5825e2a1200fc11d150d006600c801e818b031454440d1875e0c5a061c0ff062d02fe24c82df112a0d6a042ca89010a001c5438a8514da0a3c1448369164902b64a68bcd123102ae3c7822a81432a045118c16810b2a0c53d8a8114fe15445428a89150e001c2628a2314da05b41478289082e24bc1b484db030d02065408a231106283203fca7b125e29fc2a88b0b0e863094207405d82d21812024c173011500d61428702804f02ac01a4007951229ec0038a7f00ba01fc01386e3150606d416f87e113e9009e53d8a7f00ba009c0da8a82804f0214003807f15122b7c53d8049004e0b7c02e8a830dea1eb453f87670dc62024499859b129a020415e80d912bd0216003807f15122b7c16f86f50f5a231408c808180ba29ec53f80270ece012400386e30b3603641a7407f950e0174013804914fe29ec0d8878700fe166c3fe894d16222bc412e88890c8e05d42c2845f119203f203fc7fd1512009c53d804900ba29fc0268007150614cc03f829d05360da203fc0af084225343b9405d800e2a240ea8a7f004e2a24003805d14f62a0c0408a8105be1b8c3c388a90b1227d202eca89000e075453d802700ba25bc03f8a891506012453f80270ffa29ec2cd87870296086c4a483db0c9a24cc50181b10ece0c1c11a80d5014202bc16f825313d21f4c4118973049215b419c405d950629fc013807f00922a1c53d800715121d9c37181dd03b6169c02e87a9017e02bc65189d3106901fe0038a8903aa012430d8dbd1b52302c2168a7f004e00dc0458441048a14ec1a58755000e07d45e0816f14f639d45418e890ece1b8c02e83db00fe29ec00386e314fe2a140138a830ece01740fc89330ffa0d7c4e98a8713da106203fce3712661ff405682bd1d4e003420a4027800e2a2403f802714fe21fc024808515561a6c6288a82810b001c03f8a7f14f61b8c5428a8307b227d203fc7fd010a0124543802714f62a0c0b6807e810b049453d407f9266253406882bd0b5101762a58a76804f001c53f86e314f601740138c051505009e53d805d127e2a1c0b68ea70092186c6de8d211b52302c2168007151233840b383a90eaa29fc0ea809901522e545e0816f0c4e33dc3718a831cea045c64a800d1b62064412c84f3074e009c0248a7b000e1b8c53f8a8903aa017454181dd03b62a1c3d4807f14060272013ce370ffa2d5c15e80270a3202143fe87c71446154449f8a8702ca17442b881130da618d415483b6810b329c04980851d12)))) (q (q (ReplayFast.packedGroup 6 0xea46de87550006083c543816d00560804006804300422f042c1811319c21b8c5518e89192a2a0c73a894d0ffa2a1c28880f900aa1ca44de88d905e903e62b585111c6e19543fe861b0c4e33dc07c8dfb188e06945ab8175179e0c143d0814f073e07ec0b2898b0356021c30b8c4d012604ac60640f9929a1ff4496805901f216d208dc61b0b06044c54180251d121ff41078e371c1e058c256817307b22d5c73a83b9179e02043d08e99029e25b44b4896b073e07ec0b2898b152e385c6238dfb125a0c340888c570252172208bc61b1b520004653862719ee002c1d48dbd0eaa000c64a82b9150638dc5428e870ef2146c5018e0f017212b422a853b19c22e544608bc11766010c0408e7482132a1474380f1192503d66fd801a81e3000c0068da91a4200046538ce105b202a45ca862719ee002c1d48a8703b6077433183fb02da19f43268a830a3639d45478e371c1e12b416f801b1bf624b43e38045062211cc11f897280b72a1c0b6802511d200ac14c829306f50106246805a8007000c5418a8702062a044968a231512127c0ea89f10c761bdc17882ef0ffa03c453e811109be0104524875714960fba020c0f5150d000e00186c3150631445438a89008201340158099841e05b42a18aa310fd010600080030d862a0c6288a85150e2a2474480c9019a01044f38ca7037e33dc005871d132636a471b8e0f0af236f430d852d1a4200ac1d487550212348454483d9194e2c942568e750dc633840dc82d9181a02a40458b95042a0262084ca811bf2045c606808b02de14ec5ca8bc1049e052c73a81750502385c6238043042a150a06aca85150e035426640038006042454481d51506046c54481d51631046e5408a230bfa21e426d8a848213000c54189f1020616ec5404107925a0f52081ca8903aa2c6206eca810e12249449687c70b4500b63c9829680072a0c4f8802d020600b4541800319261e4c4a88a89150e2a1438f856301ba031c31d82df07b22c942ba86e303ae067c11587fd047a1dc41208a2b11b204ca081ca8100b216ea001c02d00022a0c64989510ad6000a07cc92d0f8e227c17589130bed03de0ee81db01f1000e5448a87150a1e4c4f8863b05be03dc1d983d9164a1b8c3fe8103126a23e447e8107000613dc28285f70242206440e89bd0f760f8c23b87bd07e2193c18f86bf032a199a083c2530f8616dc23589e7044615e422f40f983f219f202dc2150a850166511892d0f8e176201cccf706a63384460402d81f22a042568dfb1cea383c5448001194e189c67b800b150627c431d8da91c6e19ac0168001014900b65428e8907b22c943718ce105b202a41a5802d0f2627c431d871f099628fc0ad84d10c8e09043b2823d0a8229341258a530f7a0e8c2358233094900b63fe8103126a24a44988933181a10b4045807708ea1ac401687c1049e090c4fe88ff120e05d42bf87710b1500b65448a87150a2c940ed81dd02e6126416f852f0af200b4223827100b2104c0bf805b05a207ac60f824d0071040e512825309ee217c40d40219a422e54670802081ff11d4358862702ea006c47f8bb3198e185469040f9950603de3fe8a5f13e2288c31d87c70bfa2a144968a89144a227c12982ff0a9e03e432383ad01ee2c9207cc55f0f26132c2ba818905be0eb207bc6e303a503d649681490ffa03c60d48301153d039e0928c0c81c30f6c2da88b70a121d72061c16d041e150c55186e30fd102e6653808b03fa3034081401b88ea006a04ccbc100860202048c1fb1c2e2ebc0b24081823a160c040400180022a22042c5ab017101fe50187c080e3308413f85ee80bb286c2e940079512001a00dc6b109f60202003ca8702da0214003843500362a0c02e87790832105c147828907ba0da4249406b834a05d202eca8900362a0443d8a7b125e2a1c0b68a83150229fc0038a7b0ace131423684168037006c54440499b7a323201bcdbd01ce0632013c11b020d006e53f806b006e001c02482290036076c02e401b950e29fc035803702f2001c21a8049070210dc3fe8027003a0b7c541801b14f6300c02884c50ea201b420f8443089e0a4418d847901c101260358a7f006e006c0388dfb1a42302c2168ce10132308453d8a6f00921e2c5ca8027095a0214541851b1cea2a1c0bc8e0f000e189c03f828b050a38dc06186b10ad23a1c04881c3004d024667b88c11766181c0b1817480ff01ac5e8800680e329ec2628a82804f006c53f80850bfa2a0200dca7f00d600dc6908c0b085a338404c8c95070a03fc3c58b9500e2127c3138cf711822ecc00d8a87000e2a0c03f8091004e0e046de80e7035a03d4144836901e103d60038bd100d50386543844302f2001c60188ed14420a4407a80f901c20ddc19d83ab04e60b5c586409180d6001c24a807f14fe01c424f862700d600dc6908cf7192a33840b08617181610b404c83850f162e544608bb302b205ec0b1800701fe006c0d680851506146c73a84991d0e05d41be8e3680ff2a0c0388a87000e10d40358a7f006e05e453d8a810aa2288c0488229004e05a421b80f705120f3c1b4873904322c2c03f8aa70c9e057a07bcbd1000d024653f806b006e3484605842d19c2026464a838501fe1e2c5ca8071093e189c67b88c11766006c24c800702c2185c24a8a831bf2021428d8e751d0e) (q (ReplayFast.packedGroup 6 0xa402a804504be0994131814305420a7c007803102d6017c09f40ab88c6065a049ca8713a60254540816d041e1ce40ed802900aa0f94022803102d6097c02f854880f32a14743851b02e901be3fe8a810f8e24b451180650952044418089bf0b0a29142a7837902ae0ecc37f83010e2e1f9c3238a85055209bc1ce40698dc61d5c2a140518ffa2a043e3892d0f262554288857304360f6c5428111137a015201ec003150e05b4541802715021f1c4968a231bf236a471b803d011a29243ab875b149601440b68001041e025455181d708c62a3c0494051950a23a42238a8f00f100f6543816d00022a0c013803d14921d5c5258a8f150e075c54087c7125a288c0378a8511d2111c03c403d950e05b46908a8f150e05b4541802715021f1c5118709007a20244008803099e0fca01eca871c1e2a0c0138a810f8e24b45118065060200f40288b3c807b009c5408a830f8e24b42548519144601944418001194e3084086848d0a762e546d4862719ee002c1a58003192a332c73a87091bf238dc5428e870a3601a400d8c0d0079024e38484e115021f1c4968a2300ca04444dd82a905ee038c38a86b5133a26a40f8408d950e02540b68e751c1e0004653862719ee002c1078d210e7225d416080210752076c00681dd045a1454033842708662a14743834d0a36006a03cc80901ee136c032406f8f26132c54087c7125a288c384846309c20374088808d05520bdc08089a90e29014603c88e8807b01c45d94027804e2a22014c0550fd601bc02240278002329c3138cf70016000c64a82b9150636a471b8027132625140fe84550a760d2c01c8e0f005212b46de861b0eaa00f45928093001a01dc0128e7508ae010c7448080807b38dc5418003004e00e40148001150a3a1c028875b01e900e6543804d0132032a014ca87005223a403c8b24805312b47078e751b520004653862719ee002c64a82b9128a07f422a853b069618e44c980df01922a14743803900b61d243ab879113aa37ec014803d1511016e543816d1b520004653862719ee002c64a82b9128a07f422a853b069634842568e0f1cea264c3138cf71b522a3c67088c11766006c6fd8a23125500a6006801a804f2a1c001816d0002329c3138cf70016325415c820f150636a402d802701e236f4057861b08aa14ec1a58755012600a407386e91bf62c844578aeb1d12186c6de8c95057236a471b8499164a39d400680770086115c3038c47022606940ba80e9018e14cc05540e9929a1ff41a783db0232206422f83e311b2236c0b840e781e2016c01380011506000c64a82b9150e05b40578093129a1ff459280f90dc628cc115821a8157043c0cd4029929a1ff40e08029146602ac10d40938c3636f46d48001194e189c67b800b08aa14ec1a587550ffa2a1c001816d192a0ae45418e371c1e12b40b98b2507b239d467086e3001a01dc0218457006e160c32a816316ae024c3a4875b01de3a245e787a1029e0e7c0fd816513162a5c70b8c471bf624b43e383110c66011402a81b2812739d43fe861b00062a1c0b6862719ee32545418e370002329c69080931cea1ff430d8003150e05b45418e370a360c4c0a7839f03f605741748a971c2e311c6fd892d0f8e0c44022841f00aa2f540d989a31741024e7448081179e0c143d0814f073e07ec0b2898b152e385c62380e91bf6021c49687c70622185c0228c4d00aa024c07381b281e32a1c01388e905320a4c1b48b248197324c015402780b62a0c0008a851d0e193406580f114961d6c3ab874f14921d2402d802681971de450180cb00a21d243a787570eb6042c12982ff14f205143f340518002329c0018c950572280c05c84550a7636f43138cf71b5234845ca8bc100a2010c5d98ce11181014630d8dbd1b520004653862719ee002c0018c950572280c05c84550a760d2c3aa84ad1c1e2a0c28d8e37010239d2013ca8702da0004542864d151e0b8c084849300a230242eb8a43083a29744fd877b120e2024494802711ed042600080f702320cfc5e940f1950a324c2568e0f1b520004653862719ee002c69083a900062a1c0b68e7515062a1428d8e8700b6083c64a8e37151e03c41718739092633846108c0905b212346658ba1015223042938a91172a2ecc626847508ae185c291808080b72a1c001816d0002329c3138cf70016325415c8a831b5238dc02d874916421d5c3ad810900b62a1c08b844701ee2c9208bc00100b61d6c0778a84821336f430d87fd01ea02bc22a853b06961d5408b8aeb0dd222bc6fd80251d12186c6de8c950572083c6d48b2507b239d400680770086181c5e08c470226069408e81751d2e3a64201896d12d6042208bc7570006325415c8da917d62c94006807700862f0408d4109880a279425e83c70de614c425440af811602e46068aa1024a02ba07aca8501dd016e543800302da0004653862719ee002c1078a831b5234841d481171b520004653862719ee002c69083a9150e05b41078a831c6e2a3c73a805b150a3a1c090851b0c9a259c0848739092630846048c9315a612340868e0f0aca14ec25687ed09c22e5467080f3118226ec5d980f482432a1400080ee822f36f430d8755022e0094015820100421b8c0068bc1008603e408d411d92d239d474c817481f3186c6d48001194e189c67b800b1a42) (ReplayFast.packedGroup 6 0x2422c8787009a2a0c0e0823508c620dc2708a750b5e328c4cf84eb0de21bbc49480d9016a1f0c4f4813a80332a1454480170f0e1b7400185a7107e00640068b24803336a40008ca70c4e33dc0058003002e00545448a850ffa0e0c606816f011614ec1a585a7133e24b46fd89350dba1e1c41f8c950572083c73a8a831d122bac71b84ad164a076c0ee807700ce11d427d8dbd0376186c4578043021e0064623835500d5005e081801519262a140418a871c6e008c0018015006e37ec0008ca7005605b45448021049e186c6d48dbd0a861ff422d8c0d011608540218c47034a2d5c73a8bc11a42189c67b800b07521d54089865519c2270c542820f1d122a0c06281751d2e11fc0c08649010e185c00b8c2112ea08b40878028806f25343fe892d10f6248a014c3fd06aa28f400c4023950a2a2416f8b3d03b60774033401595120b7c00a81d5093e1bda00dca5500ad0056543816d0002329c3138cf70016000c6d48a8905be006c3c386dd0b4e20fc64a82b9006e0004001801b0dba1e1c2d3883f192a0ae43138cf7194e1934541803d002a00a400086dd0f0e169c41f8c9505722a2416f862719ee329c1cd8ce105b202a41a988c1011607f46068cb91976240c0118b9d0a66175434983f100961dfa014ca030172338422a853b0af9005601e809515061934001801b0dba1e1c54385a7107e2a2410b82df02da083c6d480151782115c6de800d14060e6c10486f7045a25cc28a8273084e04b200aca830a36006c000846300061b743c385a7107e2a2416f8ca70c4e33dc00584ad1c1e36a471b8015167a39d40ed81dd001a338403380ef05b236f433980a90c36010c068812f0b0619540b18b570626053c13b81fb02ba0ba454b8e17188e016c6fd40159d0e2a0c28d801b0002118c11a80030dba1e1c2d38ca70c4e33dc00584ad1c1e36a471b817d002a00a46fd87fd08b63034045816f1cea14ec023834b01fd00de5428e89167a2a0c0ed81dd001a33843fe806705b236f4054861b06961d5401b807703fa251405740379b7a010c30d8e75095a383c71b8457006e160c32a816316ae2f3c3d0814f04ee07ec0b2898b152e385c6238dfb1149016e3f1846880ab280c3fe82350c9a1b743c38c0912e6175c0a888a90fa61c8438d8253043613a44e4819c807b2a0c00d800108c608d400186dd0f0e169c0be833f005200f2023cce1118100f63fe8a03029a255428883db01ae215a014cc51030a21142708a290b1a334200ac17d0dba297c270858d178a19cc376835913f6005200dca871512085c16f816d0002329c3138cf70016000c6d48d2107522a0c01c847500e22a0c5438a89042e0b7c0b6820f00d2025416089750e722a8c11686e303b6077400d8e8702e61264012841308f201cc3fe8a0301760d041c78cb3019e2b242b680550162011c3f3401b950e05b454480391b5200f410780690e72003422b81dd03b6000404a8aa31cea2a0c28d864d194e189c67b800b1a420ea423a84ad1c1e38dc00d8dfb125a186c3fe8a030102010c6de807b00b6030c01480e080e32a14744802b167a05cc24c89c303b6077423c87fd082636f45e0807112ea08b403980bb071e32cc07d40719cea38dc2568e0f0c3604bc32a8dbd150e2a246708d211b52308422d8041181a010c2c1808102c611fc5ab8017179e185c3d08087029e03f4048827680d32a0c54482df150e05b43c98069167a0f6401286e303b607743f484130ffa280c03e8b1c80d30004653803d192a30846658039150634843138cf7000636a471b8e8700d22f0422b8dbd17661ff422d805b181a01c2034ce871cea00f464a8a830a3636a40008ca70c4e33dc0058d2107522a1c544803908ea12b47078e370c360204097807902c6161c02cc0030ffa116c606800101de329c6108ccb0f2634843138cf71b5224b420087e3010a050402085230fd233842878616807b000405240398002329c010400f9512075458c40038006003c01c8003004e2a2201cca81007a24b406f80cd150e05b40008a8903aa089c24f87fd12aa280c01c814903fe2c843ad81a7031d00f65428a89125a2a1c0ea84db03ce2fb42d58148807306a418086f6804f0b7c54f400f950e000c541800f007a009c5418003150e003c01e8038804f2a14543816d1512075459e84db05e2019406a8026807b2a044968a2310f2153c480890d06f22a240ab8177044e120a01cc07f1512127c54481d5150e05b437b8301151e0192007c00f0005009e55087c0801f2a240ea849f05be1bda001ca83004e000c5448a8110f60164543816d007201944e9800f150e05b428a400f95420d3a001ca89000600f4541802715021f1c4968a231bf22a1c0b68e37018e01a454389d304c22a040b6820f083200a402a804504be0994131814305420a7c007813f02d501a63e3845d0c72288c3e3820f150e05b423581bd13c2249c45580c70002190438e8e0f0192025455180690e2a0904252832514821d6c0c980f3096219da064c61b1b52329c3138cf70016325415c894503fa115429d834b1b7a1d544c987c71446308466585dd06a6093c09c89271d1239d40ba8ce10341019654087c7125a288c3fe8064818f2a1c547805f924e211c2bc403d9512000c5438a8302da009c5408a23007a014404a8069041e2a8c03789d30832))) (q (q (ReplayFast.packedGroup 6 0x5b4028400b9506002c54380050b4e2a2400182e506de2a1436e816d0146083c5518261001e089c02688a9146e30242c483c70c1e27d45cf400f84c222bc2888955153617ac1ec856d13ea0412005ca8315122a1c00285a700060b941b78a85039605b4051820f1546002c4f687b080172a1c10b82e5150a22bc2888955153617ac292849907b61ff4006856d137a206455086570f762bcc19b84270726002c093400d8a2225546528b1a801717141af400580062a14543816d0002028c1078aa30292150c3718a89031607740ed87eb118a118420c8a83088a10fc219800504c2026432088a903be18e4604856d07b227d43f7806d0016028c1b781270035002e54087c708d606f428886b6800b000c54380a30a862a245418a8502da062c3f581cb02921b8c1078aa3000a00265408a2302da1ff4088805110be00340374005950e05b4001818b083210cc462843f088a1184051854303b607744e1820f06de0b9450e8389058603142a98a9304e602740318309042600c44294003950e00140048a8900060b2c14780be8013000c5bc8a87150a002c0008a0300120ef4288878d000600141bf833f012e02943268a8b0d6e21bc107803b01b61752005ca89000a0b7c0ea849f0ded0016544800503aa00240018001150e089c21a816d00160ca416582f3082e20240e381190045002e5428a03150a00040048a87000a2a240078227000600ec10785390f1a169c5438b7914da002c28886d0801f000c0078a87050a2a0400280110bfa2a12008ca89150e07541eb844700220bc4168400f80062a1c544800f000a075400883d705e229f420b81190012000433482270471003e54085fd15090016543816d000610d4540800900020084541816d000610d401d820f00122a040008095000a01342d6887b0ef200d420c841f101204644a680b70a2e24d40698129022a0d24007875b0ce21d64056400f96aa14241e982530f8a081a002c09515022a0c511816d000610d4544803b041e002400080150832126420f828f05120d6c08c8369077e04dc00787490eb6005c5408a230f0e1b7431d86bd0d8e03ac12980050792176a00bca05008a2a9c1518018801f000c1478a89077e096c180809502da0a24679811915022a0c51184350076083c0048001028e003c00184350076083c33487590e8a28141ae801c801f005c5408a230f0e1b743b2883f0c761af436385af01d6094c271800e802f011415180d3127603940768074802b2a0454180010012000c54280150e921d6c5bc80168043008454280350832107c4048119114a008e3ad827a80430004004800316f2025a00ecaa7003304a4585401796422a045118787140602ac0858053110a29cc098823b04a61f4c4fb81ed11ea23ec22f401580022a1404a80030076083c0048015000610d401d8009000219a43a28a05154e288c055805302622c2a00ac4630c9a1e1c36e87e301560c942d780bd110a29cc41f832b035e14e449a804e80130024543401383ba004a007ca810aaa034c49a80a0801b041c540400b8a222554404828d163a1f4c43b40098ffa000c006800f00122a04142843502da00ec5688a89003a083c1bf8423112607bc062844d18fa0184164829115260acc1c68a71024600fc12b4009801a2a04544800903aa2c62004c0031512002c00484c90661002e5448003002a0034540800f19c234840008ca70c4e33dc005803905f20c5c6fd8e0f095a1ac40018c95057238dc50180b911822ecc30381631cea2a0c544833100f2027c05f401580560cc2007c00f16f2000a007c003001a2a045448015001e00ac198401580022a14052400f95122a0c4f8800309a6280c01280bf014e0f6401982bf0d02144c40780c0801b2a24496800d03aa052417981a8801b003454485fd000600ac198400d82da000c21a82a70831002604a833080071ff4004800d1502000c452400d9512000c0048a81001a075424f851f125a1ff437e400d95122a1c0048a81125a000c00685ab080100360008ca700122a0400685fd192a38dc6d4800f1bf22a0c00c808d184205b400a8883110a005c73a8d210c4e33dc00583a9007211d47078543018601040ed81dd0a4e13ec209813900f20a0470b8059188d00660b6800d00122a0400a8883110a005c5418a230bfa083c007800300a21ff4042873901262a8c371806e802f00245408a831446000c0f9805c802b00340048a8100062a0c3848a23002a07cc37c401580122a0c5408a23001a17f40b6806513a600540b68514802b024c028400d801e2a1424c8019060228e4000802b0a8607740b681db0826186c0048df91b5236f400b800d0086311c01c824f1c1e385c1668d21194e189c67b800b075211d409c8e891c6e2a0c73a801502ea264c028401980121ff4540892d00061bf200ac0010056150c00b800d001237e40078e0f1b523484653862719ee002c1d4816d007211d40ee8a8503b6104c12781390dc6083c5518e89150238dc5418a230f8e024c00a806e802f0004015854302da2a14371820f15461ff424c8009150224b400c83011106221451c8667133627040e98017172d006600487fd150224b400186fc802f2a8436340159cea2a0c707899300be05d4140861b0092385a007c003001200dc5404009801e000c00a8017003228cc36e85d70c9a) (ReplayFast.packedGroup 4 0x3bc54482ed0146083c5518a030a22193435b81bd0a6e2a0c0058a8315122a1c002800102da000c051820f15460024501851101de003c32686b70d9e1b340de853712aa009c3fe840907c222a44d6885b145228bc30486c480172a043fc8a230f8e259454f813b030a1fac41b818a801300040028a030c9a2a1c0b680030146083c5518a8300121de454482ed001a0e5400582270ffa004c54085fd14461f1c496801705360a740c583690dba00541ed821b01c2188c4e98ad1013618644208b2a802f000454180090ef200340058005150e000c1ca801315022a24113816d0146083c55187090156150c37187eb00dd005638f8151148a1f9c604811e80272a24113800305da05b4051801313021ea40c581db00aa1bda007c6e30ea631ba006c0010a2200140778a03150e05b400180a3041e2a8c4aa87fd0812258c63b821b001a1f4c17f855f0b4e05040a487e680172a1c00180b315110026002864d150e05b400180a3041e2a8c5448a83004a280c288894307b2255437181d50812132c4d289b904361b14016802e800b00240058a811506288c5428a87000a1b740b68003000227b423089d50e8a068a004ca8300162a145438a89000a1b7400181cb02da028c1078aa3001e089c4f687eb0011003e00181cb00162a045418a23150e)) (q (ReplayFast.packedGroup 2 0xc0028a8707ea2a045448a830f8e028c14a82ed08960dd4141800100122a045418a23150e05b41fd87eb0276019431a890b055202240798b7a8013000c002800107222a1c1fa8295150a111c00f80a315120044176849906da165c2bc815306ca1bd4047815506e604f2002c003001200040028a8702da) (ReplayFast.packedGroup 0 0x53f800700062a1c00283f5150205b40008a891506288c3e380c68003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080008000000004000014008000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080008000000004000014008000000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080008000000004000014008000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 87, 98, 100, 122, 159, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080008000000004000014008000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)

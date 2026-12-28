import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa33462845)) (.fork (leaf 0xf21a433849) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17a2744681d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x17e2ec578ab)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1822844f899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc33857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0x117197) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xb8d6a236)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0x18628c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda19416825)) (.fork (leaf 0x1622bc54831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1101a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12681c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2dc53837) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45288d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1762744d81b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2022043e841) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc31833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1a233c668cb)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x116a2b)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5b036)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbdd742e6)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3345686d)) (.fork (leaf 0x1be27c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b23544c859)) (.fork (leaf 0x13623445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19e32c6388f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2ec4e89b)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c4b857)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11f80e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a625c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da374688cd)) (.fork (leaf 0xda1942682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2744680d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ea2d452895) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4e01c)) (.fork (leaf 0x1d62b45588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15226444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x104159) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x16e2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11018f) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ba3544e895)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x1422744d88d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc357f2fc)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3184b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x72064)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xbfd782ee)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbe15c27847)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x103175) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139842))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xb6d66234)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x10616f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac71863)) (.fork (leaf 0x14224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c69857)) (.fork (leaf 0x1021f43a86d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x19222424809)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x1422744681d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc758723e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c437831) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a625449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba354668c5)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646a899)) (.fork (leaf 0x15224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb1d5c2b6)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e434859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2b44682d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc2d7e23c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x20220438841) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1111f7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1de3ac678cb)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x202384688a1)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11d88a)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xb5d64234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de33c6584f)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x102a03) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043f879) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc31833) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1de39c678c7)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3446688d)) (.fork (leaf 0x10616d) (leaf 0x12589a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6785f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd219c32863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5702e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x125643274))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbcd722e2)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3184b) (leaf 0x123816))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a899)) (.fork (leaf 0x1922a444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11a804)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1d639c718a3)) (.fork (leaf 0x11318f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee35c5b897)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744d81d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4581300)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2582b) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x14624c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1de3ac738e3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x10215d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x79072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xc0d7a2f2)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1141d3)) (.fork (leaf 0xf21dc39867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023c460881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x111197) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xb7d68236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10f1e3)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1622bc568ab)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3b47586b)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433829) (leaf 0x120890))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c63897)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a22c448889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722d452895) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x85)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x15a29416825)) (.fork (leaf 0x1822c457891) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1131a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2744a815) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb155b2b4)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x12689c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x134838))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11e88c)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043c841) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x16e2bc53827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1da3ac668cb)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5582b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11d80a)) (leaf 0x1121bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb5563234)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c6588f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2d4568a5)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21c434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c63857)) (.fork (leaf 0x2022043f87d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128820))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da394628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1be35c678c7)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3446688d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12581a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x5602c)) (.fork (leaf 0x1762bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d236464889)) (.fork (leaf 0xd618c2582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235464859)) (.fork (leaf 0x19226444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x1ae2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0xd219431825) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218f) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ea3545a895)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc3d802fe)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x18622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e4748d9)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744c895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1da3ac728e3)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x73066)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc05792f0)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde19c27847)) (.fork (leaf 0x10e1b1) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x105175) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e460881)) (.fork (leaf 0x1762bc568ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11b806)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x10716f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x16224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f43a85d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17a2844e81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xc758730c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021fc3783f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c434851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ca38c52865)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1da394668c5)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2d452895) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x87)) (.fork (leaf 0x1762b45582b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646a859)) (.fork (leaf 0x19224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c457891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744d895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc3686b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x12622c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1b235c6a8d3)) (leaf 0x1f62fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x101147) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e27c4888f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6d05a)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xbf57723a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x132834))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ae35469893)) (.fork (leaf 0x102175) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xb6565234)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de33c6388f)) (.fork (leaf 0x10416f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c69897)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea39462865)) (.fork (leaf 0x13a2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3446684d)) (.fork (leaf 0x10a16d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x114a27)) (.fork (leaf 0x1c22844e899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5a034)) (.fork (leaf 0x1762bc5588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbd5732e4)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x123896))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a859)) (.fork (leaf 0x11e23445883) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e234466851)) (.fork (leaf 0x1ea1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb4561234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c4784f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1d639c71863)) (.fork (leaf 0x11518f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a472869)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4d82302)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0x122894))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d1a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1f63cc758e3)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c629451883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc157b2f4)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x124898))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2e45a895) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1181d3)) (.fork (leaf 0xf21dc39857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238460881)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c63867)) (.fork (leaf 0x114197) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10c16f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1131e3)) (.fork (leaf 0x16228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec568ab)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f42e83d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc8589310)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x91e1c680de848b0dac56b4241818202fc301423f88222b9a11cc68d1389049e78b81271e3108ce1c8849e845b39e418a8e7a84533bb477789e713d20462113c7af15a5089608c87f911b903b658580ec84470ccc56b42218d7a285210fce4b1cc1084635e8a4510620842092ceb3024a3ad210ccf35043108761998ad684370e4424c420384063cfa10cc2031e79037e255849e8197037c06540d195961ebc0684217847e085a068c6c501a1085e4018ad881a32b2c37580d10dd1085619a8ad684232e7c50a420d9dda0fe477742099e5212cc795420591122d9444342039e7204ac79d41af835e2b32100c0c101a604620ffc33315ad07e6447889115d107de56586e916fa1b9a065c0cb022907d656b89430669030e061810d023107ce4408b9110fd07460e88ad483d32b2c3d786c503d107c624d8adc83d71fcc42e41e99596151c51186e883cf0c4c1878116835306a456641e58f0e07620f0c883171a221a0efc97112e604520ecc893111a04620eac83f147a21fa0e9c39b0996125a0e6c9110399074607d88d9039b245408c41cb899e125a0e4c8b3116e045207dcad511aa03ec46c41c59eae3d9a0b2c1651b89070e0b28dc2837f05946e041bd82ca36fa0d8c1651b79048e0918cd8835b048c66b41a7824633520d2c12319a5068e0918cd0827f04fc66541a1827e33220cfc13f198d067609f8cc4833704fc6614143828632b20ccc1431955065e0a18ca8832b050c6534193828632920c8c00b1939063e0aa8c46831b0554622418b82aa310a0c4c1551881061e04f8c24829f053c60a4185829e304a0a8c151180d05760a88c04828b2fdc0ae814517d1060e0ae8be483032b1c2b2417f958a09520bdc35115ad05c640a89c482df01e41ba80e882db2b343878b650e1905ae343870c82d31fec4eb882c807300e408941679bae205c6ec41659b7200046dd4153995e19dc658414d834a2b32013c0e9004e03ba0a5cc1d183e051e2d18ace8287328408f8ca2827f32fc660813d8d2a2b340a18ad0826b32bc5918cb0824733340918cce8267178456940cd991a322c6308b1c8143033463b400b8016321c63b80db001605240aa8c87014230dc6238c590016055404f8c87014232246378c7118c2315462281651869036e6258b1b1899028663b8c2d161e30ba005c1670142055462481491876054c615814f1836036c09a813d027e051c099800b1eca3d8c5d5400b80162ee2099c133178d051e0a58bd0827f051c5ef413d827e2fba09ac13517fd036e0a68c0c814305540a4809f029e054462e8c5f189631346238c37187230b46138c15180e036c0a2813d17ce2fa45f18bd701422f5206dcbf701b62fc20b3c1550292027c6398c7518c2058c62c8c47187205966128c1d1612307a0b1cc6118962c5c626415d82ba2f4c08d8bd482bb04f45eb4155987a048461f4149813e054c614409f82aa05740a48145027a2fe45fd8bf317ce2fa45f18bd7013e2f520aec151181105560a78c1682a7054c0a8814d1815054e0a78c1882a330040018c02829f303c08e8c10829b04d40a48bfc826b04fc09a8bec827f051c09f8bdc828f052c0a38bce8297052c0a68f631ec22ea20a6c00b176d052e0998bc4829304d40a28bea826b04fc09a8bda827f051c09f8bcc828f051c0a48f611ebe2e9a0a4c00b1769051e0998bc2828b04d409e8bd8826b04fc09a8bca827f04fc0a28f5f1eba2e920a2c00b176504fe0998bc0827b04d45e4813d027e3d6c7ac8ba0827f002c5d7413d82662ef209ac135027a3d747ad8ba2827b002c5d84135977e04ce5628bba80172b045d6400980122d6c005412f80122d64005412b80122d5c005412780122d54005412580122d2c005400780122cd40054005800a2be40034123800a2bdc0034121800a2bd40034003800a2bcc003400180022bc4001411f80022bbc001411d80022bb4001411b80022bac0014119958e2b0c5724117958a2b04571411595862b1c570411395822b1456f41119566002a087cab1001504364158006820720a400340fd904a001a07dc823000d03ce410800681cf207c00340e5903a001a071c81b000d038640c800681bf1fac00140dd8fbe002a06cc6b7000d035e359800681ab1ac400340d38d5e001a068c6ad000d033e35580068197197c00140c78cba000a062c5d5000d030e2e980068183174400340bf8b9a001a058c5cb000d02be2c08006815b15fc00340ab8afa001a054c57b000d029e2bc8006814b15cc00340a38ae2001a050c5310005027e29780028133001c2968004811f001c2958004811b001c29480048117001c29380048113001c2928004810f001c2918004810b000c29080008107000c28e80008103000c28d800080ff000c28c800080fb000c28b800080d30024287800a80cf13ec0044065890a0022031c4830011016e1c0800880b30dfc004405784ba0012029c229000101461138000809f089400040418442000201ec14f000900ee093800080730494000403782420002016c11f000100ae04480048053016c0004027809e0012012c02d0001008e01580008043009c000401f804a000200ec0230001006e002801f000d0066002801d000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x60c67b4359830633d2097cf43025d080e79b820284133c9c10443579e4a0822174cf2305d1049e7828126858f3c0c09341c39dfe070a0dfcea5037d06f675181bc824b3a8409282c71d5904960928eb885b3385c165c1671c05069e6ea81a6834b374c0d2419f9ba2067a164cdcd0339059e00382c90596372c0b38dda85970b2c6f442c9859237da0b2cd9b02c906566cc81948313365c0c441b19b260612003c3550362001c6c882d91b41001e0038dae86ab35ec1a9cd6706a335441a6cd3b059f34a4161cd15058334040d1c19319d9066e648815c83270af416081a3033632cc647819285830b0466f42bd98f207166278c6482972f8c0a5418f97c2052a097c1c5031e04bc7a6418f831e3d520e2c1c5057a04bc7a542bd831e3d4a093c1271e2a0b0c7864127824e3c720e1c1c31e260b0c78541c3824e3c6a0dfc1bf058e3ac20dfc1251d7906f60de82c71d5d06f60928eba834f069c0de81671bc506f61658df0834f0b246ff41a5834a069c0b38de0834f0b2c6f741a5859237f20cfc19f034a059c6ef41a5859637b20cfc2c91bf506760ce819f02ce37720cfc2cb1bd506761648df882cb05940ce82d91b5106760038db6832b070c0ca82d91b4d06560038db4831306fc0c482d91b4906260038db2830b06f40c282d91b4506160038db08307060c0d38093196e067a0c1c2c119c505760ae81a5033a065465a415d858233820a5c189057a052c0c2815d03060b3a1a2c679159d0ade73c8e7b053a0ada142c11d0b26163213dc00104f5096e1a7825a84672b74255823280bb047403b805c84e3274c4ea828504e108ae0008235071e08aa030c11d00c20172132c5dd04c905a60a487d0800b00140b441d383a62b721a1c60716d2183219ecacf0eaa2dac3a940ed81da03c219bc70915990cd624b8adc8667127c56e43318ea22b3a197c74f159d0cb63868acc86571bc4565432980021fb2193c99515b104ae0958a9e86470cf456b432186762b5a18ec33915ad0c6e46d8ad48633235c56a4317800208aa18ac8d915a90c461e38ad88253047c094411b823a0172017c11b005d0c3e1e78ad886170f1456c430987962b62183c3c915b105d60ba8aca80ab000c02a417782ee2b2a0bcc17915950bfe08f866283df07bc56842fd93322b6217dc6ef15950be63748aca85ef266c56c42f594ca2b72173c74d159d065e24c8adc831704742c641518f3e2b4a004c0090a11036e56c8a2b05260a1a049c197012632540668c8b191a325c31f8c7718f6319c0a88c4b02663132049c2e7031631dc06d82e7012605446348c4f03120af40a5818502ba0b3c0c18be115fe2f8a06dcc6118ce036c0a840939896024c626417382e62b2a179c09d0136044a178c7a90b421822177cacd026e06cc0d742ed8416011407442eb9a221c6c68942cf859e2fd20c5c18b18fd08261048f2e85d3082479642e7831632020a5c14b18410af615e8c3085cb2b4403c820b03d90b8e7878a411e210ad671482b51c550b8673c89171cf50b7e013811685bb1ca40eb811905b7001408b42d99b3e05246ce42d39ae6355c6a742d19c52225471542b7924e2ba2109cad706662c5419e41918b3e24f40ec82b70231063619c8b3f0665061e489890f15d1058e231815b0861055636086c90229052656982130f9a2b320a1c0a7015e216a09fc6d90db6045209ac11b0a69048e4188a1d10c90326567875516ea1d42050c66d0e99027e01d80530225002e09a82d1024604fc0a78cbd028606340c3800b013e05240aa8c9d1916327c6258163014231346468c1f0bcd02866128c390142312c64580c9185902866238c35188a316c63780a11905061e0c38c5503220334635418d832203340c68c6f190a002c64f42d18582339a09accfb19f20b44674813519d50b460a78cb9034206b40ccc2c119c9053e0cc82d1031632140a7818d18e10b4664d818b18fe31dc64c8c8d163e322a0c5c14f18da31ac0b18151828a31420a7c145030e315a0a2c18b05a20b4c0a78151059e0512169c14b18450b4615e8c32859f2fc40268bf2800f36ac0038dac859737940028de6859337cc41a8df4858f3aa41bc8ea685873c1c5128f088413082479582931e51082656c82091e560a6c794420984122b72097cf47025e3d220c7cf4f00123d420c6c18718b6063c15e8149186d061e0c682c30296061a161c2bd18690b0666d8ad30dba33720f6c1ed15a10afe33a874c857b30b403d8c2e8577322c64686570ca2046215cc121022d09ee125827b04550ade3fc886485670004139823504550ac63a98ace84b70d441a3825b0c110ab6776840b1ddd0aae50f8a14855320c450e8a14854b2b644cb8b8913310a8e14f878903f10a864698ad4853f1e343c881d8853b39e473d822d125e2b5214dc4ad05262b6214cc49d15b90a5e180805706090a563758aca852729e456742918c720462026c563009a2b32146c3f507ee045a145c3a9074e044a144c8d515a90a1e4c98ad8850b194c32a8ae884e327644ea89d313ae0464326864f15d109a677689db1ddd099e4958931023109962cb860484c713c456b42619e62136c79942099e523cac1048a6d15a906ae59281aa84bf27744f08ae884bb25b44b5811484b7167456a42599a2e34aa12acad30d761e7a129c8dd15a9092640a8a4703e5) (ReplayFast.packedGroup 6 0x8fa235cd6308963592098c1310cee2b2a233c07502350f4e209811713ce0f4a232ce851dea3a4c77281bd08c7113c76a445d8b3a046222dc0e9162603aa181c30516720c0a22cc81704a2115e4e78b791391115603c830488871ea42d08604886724c40d5831f80060c7c08b43d380060462194c81306510df6565813102ed0d1603c80ea826304c41a28ad886330b4471942e392860c8a148cd111a26073c0eb811682eb01e418040778c6e0a4201ec173007a05d2030c07700c1086e56e84ab0435094e56a82530631071e1be82e3038d0df656c82e31dce0e2422183d2831f176c0a8415385c610cc0c78e391c9238cc1be414f82a633fc5668acb19d606ec0a78d071a35114e17183d286ff10cc1bf4125886604921acc15306b106c61f381b0833f0f9c0cf41a587ce06921b1c3e706c5060e0a9818282cf054c0a7409382a6024a0a5c15307ce052c0b340078296054c1f38006830b052c0a983e7030a390a0c9c14b02a6064a161c14b02a60b0c6be42c182a6052c16041a382a6052c0d1419b82a6052c0cd40cd82a6052c06642c785c60b1a093c2e3024d0d5e171835683870b8c0e14381831e0e020dec433037906fe2198e99037d11460c78ec4889f063c763444d8bba177c08a42179002085c56a42d385a634dc6a0444b8f261e3c08c43f590220fd218ac319170a0c52223c27304ee044a19ccad706960ce20c6c18d15ad1116646863f1915110e77a826885f31ed417c44418296054c0d1825905820bac67f443d856a38747008e08886f20bc4198114886b13c456e8aa915a510be4188a14835b0de4111400b82a606b421a8cfd07d210bc00544358306002a1f4c1bb19d1063e75f896f1d81054e657818f195e32c41f48153159d0fa60988aca831f2b641a28cb08297052c2a4818e87cf0f9c1f48ad488673a7474d8942885f053c049441f85d633aa20ecadd0992091a02cc05b00b20c12073c0e713990f7e1ef8ad6875b2b6408c83ad0ff6040c432440f96ce181a129cb6904a5103656c8acf0112023433983ad01b20ac2205cacb145619d40fb440990be03cc42e40d385ce034c198406b849a0c5a02fc06b00bd039e07389c4880f2b5c13e840586ce084a201c14d005a0e2a1bece471cbe39c41be44018e2604620e3cee707120f4c0aecef51dee083476e8ee2828b34440e38d12819b0514066815c87ff382470e41bb9a2206ec68943fd9cf20c9473d43fb91260f321fcced11dc50fde03c80e884cf39e41338e7a87eb1fcc19443f384fe09e408943f191062e2c44243ed8aae220a108ca2304210fae68887211a250fa66e382171b910f9e6e388011b910f766b1878f1ac90df61be835506fe3a4c1c081bd07b9048e3ff812287cb0bfc08a40d581aa0ac21f1ce711d09017e02f811a8063012401843e183b20464404888887bf0d2c10a43dd87063b1c1e983d99daa0f5e7728ef487ab205451e888887a70b1c0e1820305d2066410c812e879b0f345c583d18ab2291444243cf90be2e1443043cd8ab2291444143cb8b32062a1e4c56104910f1e0ec81190ff6048a1dcc54310be0ee40578b670c150f162ca818a844b2b540e881cd0b3e08921e1c5430c72182a1dbcad9143a25641db43c18876058a1dfcad50ffe29dc14443bb9276151c1dd43bd8c7208021ddc5a10f6a181206dcad90ffe19d406d414185ca050409e89c482832b4426b814105c90a4e53d829315a90ee605780ab0c0d02fe17380bf05610ede56c81ab0759095656c843f159619d451782fc812f1e9c12a4095812a025c08943b583ba076c1c541358a7a04d21d9c6cf0d9604520afc15f02250cfe1b58091067d0e4e17983928763167431b8608875f04640ec880b11110eb656c82f705fa1fec1d5c67302310a1e17e80fd050d0e964ae895f02290e8e56a859f0662031418a41ab93ae276408c41a9959a06ac0d440318062025c0ac802e848f091c56e43a195ba133c19a839f83ba076c089439d846e0c5a094c13b02510e561d183a102250e4e1b5833e85270a4c2598ad887170a04141811286bb203c19443559d0a3a1c1168e6d1c9e39621a9ce551cdd0d4672a8e68869b38bc7214007800e3862164ce051c3106c60d882c885bb35a46be42d99a7a354a167cd3d1ab10b061608d2a859733bc68441938326340a0ceccef1a0506160b382d91c61059e00382cb1c35001e0b38185033a001c6e7416782ce381a0c2c2cf030a0d546ca42cf85860d4c6bf42c385860d446b542c385860d346aa42c385860b3c69f42c385820b0c69642c183460b0468c41a38326068c68241938336064c67842bd8e42073c16e42098d96257c08f868d0cda198a0e2c9510add068627a835c828b05140d0415d828a31ec0ae82bd1925066e0a2819b038a31f2093c12704110d5e0938356858f0b1c1ab43899dd63bea1c3cee91df50e167758ef887073ba477c43819d923b621bfce97037d0df673b8e8a86f739d474543779cee3a221b9ce751d110dc67258e6286df389471d43699c4e38ea1b2ce271c790d8e0d38e1082cb36240b243619b1605921afcd611aed002e0058d24835b002c69141a198f6066a0a2c1a1028a314a0d0cc4f18d104be7a0812e83333d047a24093812634320c1c0931a15002e049800b1a1d053e0c18cf281270d7c0cc81ad0342024c0a78cba86bf))) (q (q (ReplayFast.packedGroup 6 0x108c56987a9140a283402282e70122140456889430a1a138c16b87fd0542043417b412392760764091431f9cf239ec1fe831f04cd058656c87fd02c105f60be8118869b001c14b433f814a180a192c9df13ca2ba2031c06315a50ba64428b6311110b0e05783d082f30ba40bc4185830a2b5a031caa900c5098613083888347349c26381a2838f09840e341539c7e09840a942a79a4e131c22042a384c2114a14bce3f0699096671f8370843f38fc10f4007898e349c0034193898e064a10cc4c71a4e0b0a066c4c70199080e69382588017349c0058d331a9506ce130820282f3098410c41779c7e391a05dcd271a6102e66938d2e80cb38fc7244063882e109421384230176019456787a90b42018c53b82e7026219d40bb8179017206cc13dc93b0a921812122c93b077d018e0318421082e0c2456787a90b4204c4210841700c60c3c14982e681772b4456e80bb0842108c21284bb0a1a0a4c56b824502660dac0ff4245959e1ea4210842315ae168417384cf082e0114212893b06d601e410984e309c22e5c4958304836704cc12281fe82fb202c1d78b63110902ee05d8ad0808b032402240bd95ba128c25f833281772b742108417084a109c21184cf159e1ea42d082a301760a8c2118421082e10940b18acd0da209ec56b40bb95ae12ec286829301a60b9c0988a1112760c541d180fb03b20464001854306d6120403c8297060a142c40b8325067e0f4408b80bd01762b340d9817c84f7117c56e84cf159e1ea426f849904f614340ed82a7031e0e8425384a3013a01e41c9816f00b2081c57342a3959e16843d482a3127620c425242a3884610842128ad706ce09ec1d0809d0439079615181e503f1129656e8421084a108c51e84bb102a143414980d3074612940ec84e50425129606980fb074614140ec85430949143656e83331662065a252c4a51109142e302813303fd14262ed80770c1d141e1b681fe8a0b034c0e8450381f604b2280c21516320c8a27fc0fb09c513f634389d90951126656e84cf090103ae03680ea808b0cc419e8293093100ce019804489f704c41734101840e040423e44f995ae137c1b581db07df0bcc0ff418586d608720a5cd271c7e131c0a5834d08ea061209cc13907dd11d623a8e1484c3098456844f7959e223444981d909eb166c09684ed8c122d7c30640d995ae04cc1b6822281ab036406a44eb83fa2b420a1c143015e2e4c43144e586f22222271c74305e218140538200825b0b9c1008330825304b409444e195aa1fe425e42d39a9e356c16944df95ba133c258cadd09620cd2073c6f50dee039a26ec4631dc90886511822082c32b644eb82f682bf05840af44d985ba06c2081c55f1109038e071810308ad135e6b181fb1ac90396072810d08ad134e56b832116860c72193c131064d134656b836d099b024419044cb92860c8a0cdc19b098f312c0998c4c8937350c6ab849a893b133c24e44c3890a388225ecad5127612f2260cad5064624f425ec5a1054112ee255839104362cc419944b995ae0d2c25bc091063912d641b8839022912ce56c8a1d05ed12c65a78298888b2b5c277848c8337066c066844518ed12be51f8959142912b642088430c090bfe36c82fe8953272c5c789cc82eb135c0ba41ed831235b46c04037806e07b21f3c12d062106261f3818883630f9c0d8419587ce06521b0c3e706c105961f3816482970f9c0a5400787ce001a0c2c3e70309090e1218316894b0cc41738603014a08021c4cedd034e3b940e383891da2114c76682691de9011604e8045005d0bd656e8a6b116a0bd2250c66906f9127e2398aa906650cb656686870e3a0cb21eec3dd159d126e6b78d3705b10f4e7768eef13d20f4a195c32b16c20bea24cc311026304c4567445d95aa11740e8425395aa244412942858b560a1224bcaa915a5120603c836b06010f9e6c784811b19024e1f380930922341a049c0931a3d12466888d1319fe2cbc67e43d39dda0f4c77741358bbe04d2185c23b06150bf65548ad283732b641938b8705f906d60dc81b515cd123e2cb818a804f0dac013448d95ae0d9c227448b99d60b2c5658d1b1a3a06ec67e819c89132b5c1b683f30445113e56b826d089d0d467408e8305c239941a842538ffa094a227c34706450d7e1af8d5b1a9d02c630380b10c090e062398adc85bf092c1b38300837f0dac14b82de833f06fc1c041898312067a0c1c1831a3d0f9e0498d20834f113c76b41a5834a0f9c0d38e12890f06947074485834a3832241c22d15aa099c3938723056d120656787b880d7004c0354471810611c21d1c3a3159d11ee49d847a831f2b4c3e4818e87eb20bc1fa42558872095204bc09715a5037e4b48add12b225bc06f8ad887a710541e94315862a2b521c7c38f049e0aca23fc6690d7e0bfa14dc4730536296c14c42cb86b20b2a23ec06d01dd1026511840888f716843ff8a7711bd0e5633482e6837b3a4c0de406b872a01aa1bfc3970732044a078c0ef160203c2160c37f0701068e0d182c104b206ec67e44519d0204962288e91024911e63048b5d0c15100638b840088ef32340828c8a88eb38a45a28e2a88e713c456b41d5902a0752149c293159d05c651e817088e307241e5446f9aae35b217ccacb0a8e0be21ecc1c3089e0f62236cef5038508fe7768eef055a) (ReplayFast.packedGroup 6 0x3465658a230a8e03420aacacb02aa288c17c430786920d040da423b84760c1a20bc84d03b22124058430b88460c2c08b42f98cd20be21e3c1d91062105c1e3455396be218209ac839027e04d22a8c55f148a07ca190cad706da0c822a7c96f072228f421744538f52181c30485430b3606aa0a6c13d02990f9e08d8ad68457093411543e588fa2b4a1cec4cf06010d5e1498a690a1908e64b68a3f04710c9640b839c860b0f9c56c41e78d1a0f92037c0bf01aa046200dc01b002e01bc0f3830485cb04cc0ff424f88a62b620bac24f02e906de77a81c3036d054e70a848702a50b2604585430a1108666a7821885230c9477640ff92760992078c37900f6185404880ff01e1070670082c8836f0d5c0bc847d025d05166888d1305222b2c1758acd028a0702074c07b0c5603a209bcad1026e0b920d4c831147a153a021c1b7008606a22a7c815129621fa06ccad704fa03622a6c93b0a8e180a2a5c943028512d60e484b487df0fbc56b42bf857e2b5a06bc0d7159d0afe13e847d080e087409983bb159d042e2d082be81d703ac08541c18382045a190c2f306410b7e025820b05bd15161f78ad68a7f3504237818882c710fc0b142df86ea0ad20b7c04b099e05bc03c82df05e50fbe1b683ee88fb11cc5548adc87eb25c41fa40f781ee11f229ec37f15b1141e242850682a7388473281528a47177c291410b8216045a25ecb970979019671b806482a738041688e091c6e01940a9431784f20c5a164ce1505a20b2229dc3f30a150ca62588329066914e649584e088cb099c74042a3870639641518e7308c914862908ad28a4f149c567452983b214a2011c021004603b229bc29314d6143229ac89307e2028c431405d8716025402e43c992960f22299c55f026914c640b8815090114be1b5819888cf0a04233838a8a5b1e94304452b890e3882294c5591109149e2d087a901a511560ec83e10ab20fc21f2c3b307c90666267845482772b4426781db027504be0cc812e86fb0df417345258e3a1c7c5744523927614f422142f7959e1ea417b42d792c20b5a290c0cd18ee147e3d4818e8a3703340ce45079c4213fe71b818282370d1c0a1407380e6046a10ac091042913ee7398e84879f0fc405183ce85db0bcc176445d811a021c22e436389f6344210ecad706ce08721b0cad50e7a13fa0bdc17b15ad0a7e4b6829e834b0d840d2416582ca069212cc36106c506ce0b28362833306cc0cc406580ca0962281c0651cbd060e0328e5c8177060c05d4093812602ea05ccd1d0171136e26d8ad089c71cf42714501894e2b5a25dc1330a0d12de25b8ad688b7116c56942d791660b5a24ec4bb15b911c624e8adc848b01f4238406b801e01aa094c399025105460a88ad2845f091456a41438a022b5a02ac0a70285007e00f83790042088a01fc22f048500d601a80f9036e00fc02a41b18a0606c2202cad7080a09fc28d44b584ba12d2289c37f0a2514760018104865b2b343de832c8257278c095451b84f2027a28cc1f907a90c961928eee8a2f0fc41ea804d06f203a2019c277006502860508ace8967076c0ee8446843308640d8403382b200ca082c4b31dd903ae08280ea867719cc3a6417b82f60cea28ac4b715ad126e6a7849a879b14341cb82f285870b0c1e680ab0c19144e255850c87af0e0c1eb44b5896a03f408a447b839a11ea288c203059d140e69b8218829f053c05c448b891602e2266cad7068e0c82187cc8d0216322a183cad9061e2c8418344af8f7e0542247c2930956140a22dc7a902a32e0c0a84413891e04521d5caa915b9013e027811285733bb47778229082a104c15c4157943a12ba094c15702510a961d582a487430dac26642dd86d6115204fcadd09be0e840ee809e83fb01e4105845a83f706c416e8d631aca11ac0fe81fb05b512de1b584b689d704cc1b5818c830301340c042b386fe0aca1aec35d0c090c666758acb159a33fc0dd84ea82ef0c640bb450f9c3a03d20a9ce1505a2054a285cad705e606120cacd850329141668d80b889f70af468940f59c6605da059c0b301e905be105816e89d706741014405880a2b5a272cb831429131e50e89591706285209dc13b05c912ce2118eee894f0dac252c2f30319119e17984668947080c6a1417f902e05fa24cc20305b1117e71981771cb1114e3ff84b2888306ac4e541539c3a054a0c4cd810311109e03c82ec862f092c18b4075813601d407443d787ae0a8a211c413082a045a20bc54310bd0f464ac8b83147a0aa2194c96f05522b6217fc559066d0bee1948ad8853f199434182fe8253076c09440d78cde1e9c17d80d70679079614f81e4865329dc1db42b580f2116a14bc68d08fd052e53a8a7115d1001e003814b052e0ad470042c985920a5a07ec7f30651038607e80e11395018e212842300c604cc0c243bf89762b7215fcacf14ee0afa1d1cd6309d63592056c0ad0c05039e0738400844f2aa4569406380c62b2c11383a286130c3c184829309f50e8e56b842508460e8c4a18500874710942118acf0b42018c56b8acb0a8e18141b5821287131ffc150437194fa2ba2031c06315ad0d76053860885ef1684050ca770141018e03184250846061216bc7f706b909162d0824480c7018c5548ad2821b2aa4569406380c62b645678a770b4204cc2108417084a)) (q (ReplayFast.packedGroup 6 0x2b5456e84ab15961b14511854f0a1a2b420e2c425080506061cb831682d30dac568813b05e60fda06ec62f01b9043e3d4837501910376026814915ae1e6c49d85030b421c043d48ad1056a13b429180dd030207143eb810f02d10c66264838d06650bbe230833481d724ec25e403f95ae0dac25c815b00ea2b4409d834505de0e2c28582e3074e00fc07583188a0b2b5c27781848237046c56b4503814a028c25e44e78ca2155a017c549005d0c161cc830484f3028c306406d94ee14f429b402b80da14bc015827889af019c191444187220e6c2208ad8887b13bc1df418389fe10f40c144d19aae062215ac36b056912f63d4855c895f12ac286411395ae13bc08943af95522b4a1a8c351075d124616c849908ee0d8a081ca4702050ef619882e7077a13b2193c43f064d121e2ed87a5095d05ce05c817319d511d667e8486866b13fc0c1819b88ea387205cc19b0a0a02e42488574831334dc0c48d4f09310aae258833515b225bc15544b7886a09cc2804299852629a414c44a788961e2c3ca889715d1126e28283e901990d16105834483a3250c0e8448b87820b4a08bc7b5022d033606685050172124428d4487881e341c05c817319d6146a117cad50ffe29dc25e822e88630b3c1e0835f05a610c20c1ce390305121671c850288df38dc28140f7890e03da230c4871c45114e24280f68853121471141899ade062205dc0bb1a89100605d8d46801702ec0054093812635121e0c0931a8d0b3e049800a854f0a9c16742d9854e0b62165c2a71a85066e0cd82ca86b3066c1ac40cd819a0b2a185c08d0801078e3a1830a810b10a40f14049899e14c200fc049003d01fe042807e8217042c567431186222b520d1c1a315ad072e0e58adc850b021c1e0419d916e0a1207ec19d15b9020641b80fc80fb020403e4135810604d213fc83304fd10ce1a784b68803100433786f283fb0dac0fe4431832a0592154ca450551103e066835886570cac56543dd83f22ba451b8888867f028c19f434995ae139c1a4831c86732b5c1b58338879f13ac56b400988c200221a8c35306a10e264b7896901c90c4653b8388852b0a540988a2506210ebe7288ad506a6129a02ac54300aa180a1cec893079d0da61b4842d05060a042b48ad086eb2a9c55181e486d32aa4569432f95ba13bc19940fb959e0cbc17387ab03c900463d485a10a11003600a800d00222b741458568814f0bc422180fb0f52029c096436583b207845238559075d0c9e13a84ef08610c66207860a85b709ac567427986d603ba125ce79124e39ea0ffc93b081107c656b8add09de072c1d381e3875210b428541b788c606da0d1c36b03fd05ce5668cfd05d615b201ecad9007a05cc2198326833b0a645a981f081ef0d941b484751c4102ce0598c77019a122c24d8319033a33ac0598c77019a122c24d8acb01ee31840d18c8d1916195c1878acf08ee092a0ceccfd033903de56b8091016631dc066848b09360c6413c8a4701ee0dac56b40f790622b442298b31041603dc6b18d6507ba135c567879303c6076428b81be84f32b3c0598c77019a122c24d8ceb15960b6c56b836d012200c42b7827908e607fa16dcc61034632346458477061e195c125cad105b6114a059cacf15a6092c0598ad30bb62b3c3d487c902a102ce568814f06320dd4566819b18c235e40c48d371a8211bc105857100962b5c048836d016613421bacacf15a6176c3d48a3d0ae5092e24d848b029e1b44290420386ea01e4125839c833b2b3c6758acb0916067422982bd040515d60cd819c8ae72b4c0a888310f9218cc317814f07da220c229888d08d515c60ed81dd07e62b5a29fc83108a9114e6a78d371af214fa138c27108a515be1cf8ad08adb341c282456b9af20652237c1e31a9e358c237449b893635e40c441cb89de072a2b4cadd09de159e1cf81ca8acb27245ce89c68813151c20445639ab635c2287ce1505a2143a2b0cacf0f52165433982e68abb1684307455b80ee155a299c27d0a6503960e58adc81c7203407280e30009155e3d4854c88471fd4211455595522b7216dc4d705b611aa2a9c6fb110907ae49d81ea8a9b166c2764317846e0c5a299c36705c50e561ca8ace84870d9c19142318462090a1d1c115086e09fa15ecd131a22358c6b283a30f260af2001c3a3000506de7728385036d102e1dd87b50b422dbc2a641179596151c205400388d62b4400184d7022d03f64b580fc899b2b5c1b584cc8a5b2aa4569447b839211ea294c13315ae0dac111411395ae09f410e406180c2044a1f6c89307d9147e13681d489a70494253c22d1d010b5e41d82d684772b6408b828d0475007e026801f10fd11762ca84ec8847154c43243f582660dac269436195ba13bc24e42a7854e068c56540bb81763444049816719d633a45968d1286b72b5449e835a842b085456b430b8e8a0d820f3c30b15b101fe03f81e681af035c56540eb8c7e03aa164c08905910f06044852882ab129c56b4135810a055203ec07d02690d061c8896f147e0882021c043159909fe367853284d7147c569416384de058a115c11b15ad0516047845c81fb22cc07e40e984d608aa029c14901d100c613f8030807722e41fa401995ae13bc13a811a802f006400b8144807318ec296402580a6009401c4037807600da17cc3910781) (ReplayFast.packedGroup 6 0x3c8456e8e5b1ce63a140de8463038e3b440928351083a393a037c4af15b901862a0806e80b32b5c14081a2800b202c44680048017002c1af8d370175010e7008e1505a2141a004caa9001100fe704850e80732b741da84de80232b5c048833880130044004803915a22b5c01f8ad715ba0ed421681ca807f0dac109403980222b742778ad68063046c56b400995520022015cad914ee05840d582a480132b5c1b5801115ba13bc56880790416133c015801115ba2b4409d803115ae133c240881700120c9427783bb15aa0efc01c8ad880130c9456b801115ba1ea4568813b099e12040048031102e2b6401ccad715ba13bc5048aa7154628440f88885076a0c5c087402b8bb604cc172802b037e0ed409b400995ae0dac56e84ef09be00241da82e480132b742678ad706d613bc105800900f22b2c0ad8391017a10ec1df84df065e2b541da8293007213a426b40398b4209ec0a1837d00b206d2018cad709de09f4101854480232b440188aa915ba0044239840507a22b62018cad115522b740088ad70072133c01886c51446102c56a83d115ba2b64255854f093d00e609d816e806300c41e88ad8806300fc568801115522b7401c8ad5159600c456b403f82a600fc368826a807f00e456a822d1cca39446bc8ceb02ce318405c8153091606542188acb037633fc2ba80a301ee087c1b9817115a200445548add00722b54267806115ae2b2c7908181027200fc0ac839f08e6137a01fcad51ca23bf41e88e8d15ae133c030822d1cca3b341608043037a3a1473881af007e38020b8c3d115b105a62ed808d056104e62ed851d060d010e76681b708d2010c09c415395ae2aa456e8ad10022080c025817081a739940a9403995522b74239801115a200e420283d115b100e65c18aa915ba11cc553816915a21ea42ed85a112760aac276803902a2186449d83b10b420f0c17d84ed0c7a28f441880d30a6e052c50c854e81a70ef406984f71016222a0b4caa915ba2b44008804b0416080c56b816882a70d540a98e7082ab39941bd83731ce208b472781ae82a711bc0cd8484827312ac234825109920e3411d828d0271053e14e824b0605042e6468657191500fe56c844904da0d1c2558181047a0c14190401195522b7456884cf007e1e9c0858831144628f42728ad708e625bc1c4849f01be07741498ad50556151c293893b03fe1684008806c82172aa456e847315522b740858ad5007e1b1456884cf147a2b5c1a381c50285042e5548add08e600fc0a78ad90f4e042a0a7c5a115522b741e78ad1007e1b143d384cf147a2b5c0e2815102a6053c2198ad682a72b445548add099e00fc56b84b10f4e07742d082ab00d9053e0a1861b128611e201fc03f15b20f4201fcceb02ce0b3c5658d7915522b7456884cf1c2a3c8477e812902aa3804168883104c212ac5538aa308e62e0c24f8ad71d1a12c4155803f083a0e5c0598ecd1dba34dc1cf809306be06cc1b782c904d6121c0a782d3032a054c1488947111e0782164c07906d60bb2130c15505a238046758167059e35e45548add15a2133c70a8f211dfa399456a8e4f15ae1ea42d0893b07a23b342398b831d1a12c415580b303ba34dc70480931c3a0d7c07a81b31cb20dbc736821f00da0b2416d814f054601c4738837b06aa0b040de826108c60e340e385371da2149c232812480db11cc51e8831099e14c41b5888506ea0cc4036809d084d05565548add15a2133c56b8473170612c415584b302aa12ac1a3849f0646153c1bc8831063d05565688aa915ba133c56b8473096212cc1898ad50b421ea45548add15a20f3c26784b103ba12cc5658449025214bc019814302aa0dfc0368943046a011417384e31256138218fc84f03c1071e23981c684c33b747328e5906aa39b40de846304c20f5c0928eed1dde3a044f48415063d0c4e1a783a08607149424140719c2a14ac1b8406180e20c4c181403180620604094839f00c10e861d08ad6836f3b740db41779c1638740bb434d85a20d321e6cad5039a0d121b8c2d109fd0a8e1e082d30ad5085610f81af06ee0b04151409595ae0d3c25b821480c3025403043458b3222dc18a432782b60c9a155cad7009a0d1409985db05550d16016845a864b0c942ed8133009a0d1217acadd15060bd21a2cad705562b42192c02d0f52054208dc27502350c1e7768eef060e08a218bc50b074e0d5a0c4c51103110aae1b582aa860f279c4f4855a82e305c456842f98a662b5a177cd0709350ac6047855a8557082c1fb4171841605a2051cd4f0145033e40a8a3d139e033c0b8427984fa13bc17c411182220dc210dc859088507a62cd855701820322087c7a903ca043c158859b0ce6076200ac0150026111c1f340dd95ae12ec06e41c5906a12cc15541838a56060a0d7ce0905dd03762a58604814b14dc19840a38946134203ac0a504f100b623e862f005900fe1b083d0805b01340a4870101ba2b540d781c5155200b456e879b15a20f440e28ad706d612e4026814900ea1c041fb8345013a139c01f828b01460d5c1db402d87a228f40ad802c838b2b2c33a81e8835f2b6406e8ad515522b742558ad7009a052418b8ad115ba0dac1fb8129079900b620e8add15ae0dac03a8a0d0466086c1c881c509b6131425f8143030a0c1c0d7813d005a271419282f2862f)))) (q (q (ReplayFast.packedGroup 6 0xa60718ad315ae2b540028ad103ba076c244809d01ca00a456983d081cb2b64554851281c72b4c5548adc81b3059c093405398c215d40c981ed19d5005e6758c7718c233f4028801703f500a60298ad5000a2b5c277827d01b20db426582230052027414580c3959e2b4c3d48a0d09de04345088a0515a20ee41df850d0526103402b83ac80fb08fc0808207020e03ba029c49715b90016569800515522b72023c04700a501ce5548adc80772b7456a803b0b4229ac49d827f0f52205417a88b512e6077c1448315089a01cc08784ad108e239c1024073807603fc1d1406782d2139c077401798ee005c0df405b98c201f40fe8188800b00142398ad31552137c5684005959e0014569847300b62b6456780050ce625bc4ec81b90536133c568405b811a0224554819705260eda002cad715a62aa4002847309be2b4202bc087011e13d2002cad315522b4423980e500ae2b6402d8ad103ae11cc56781d300e60f24569806712de0ea41d382f3033610b40d68249009a0014273836b01d900161048135023210dc07180050b2a238c476818a80e711cc56880e5159e11cc56981d700ae016c56683a9074e0bcc0398325102a06b450481f280e710b40eb406795a2075c239805701ca2b642398acf045e14a41d4813308e60e2c039847105aa0fd202dcad108e603940eb847304fa0ea41d3854480af0ebc0f880c315a2133c0eb84730396003407e83a7090214bc1b582f300ae05fc12b81a100b60b1416684670725016e18e806700b60d6a0f8cad315a2075c2398aa903a5030e5678ad915a600245668ad1099e075c239827d05f212ec0618aa514c2297c550827108b21202061cacf15a6075c568827d099e0a6c0e5896f03e211cc25d80c283af2b4c2398aa915a2137c0eb41e782d204da0ebcad315b20f42084cacb0a8e1ea449d852304ca0422061cad90f522b542d0893b049e0bc4188835d0185073e0eb81cf03cd085626c82c10175084e26c82bd036101f60c482eb057a33ac03e4077911a076403b854c83ff2b540e681190a6e13820d5c81515aa148c49d85a10f5228f414f808107e207cc0e484b5089a09941e5884711ce0c6a09aca47102a0a14104827f06ca046409a800512ba0e9447388e1089a0f1209aca47102a0a141b281ab0232115c4728004812b385404a41099596151c09a8a23021204520fecc8d191611dc328836283e309f4277852f0406003423882c50725045e08b8aca83db102415d41eb86a6134a0f0c22d09f5071e1168376838b10a419a40bb838202ea0b7c4ef0722143204ac03f0129057676e8ecd15b206f426e838702de05720dbcad704da0fba084c83703d5041e7768eef055a0414208810702110646049812482e7323464582bb0cb205ca0c1c295065505ae1b682f3044505663e587bd056d01b651186bd04fe0974036410982122b9a028ccfd159a31845658ceb0aea01420a7cacd04ce053c0b540959d9a2b6456a8e4f012a396409c8e6d058205640de812709ba11441c3816f9cf239ec1fe811b1262064409741679da205bc0b3811b025e09a40c140518932107c0db403795a2133c56b8149090201e40c28051006e0bca0e1c38f0a0105de0bb8e58837f0c3c10c41b798c212641f582d90922023c15d41b59c2a0d320b3c16704d106be05980d2833720545238559050a092441a81ac82e7196c12f416186b205ca09bc94b026d05761bb845105823b441c38ee31dee058203ec07d03d905560cd80b881eb3bf40e140d38a5638240aa8e1d058203d41c180d302b9069e1f18e59037a39b422881279d9a049a0d1c4a71132112a0cdc3e90ad9064607883d308d9058608d8160824f3b44093416182c204ba02ec281076a01720aec11b037a0574097418388da03c20b0c1c301e105761ec80f0824f3b3456c816102ba070c078812f024e06061c38167041a3b720bcced102c105c670a82d106dd05be0d38ee682cf118c1c2416188c63b9a0acce731d0d04e6738837a824b0b3c1af411b9e420b1a078cf2102f103ae108838081af25bc220409981320c2a01ccb430071033600782c8802b005456b40bd868a2b52052c31915b902161d3808480ff020c03f407d80fa0a9a04ac18300e101f605c82ca806b00d45548adc806b11cc0928ad915a200d45548405017901b651e842e806b2b4416f847315a22b5c0368d79024a2b640948009102a28f44188159155231dc04a8e01154600d456e800915ae10f456a8aa30b4209e441882ab0f5228f440a83f103e625240f280a4806b04e41558efd1c9e01f41f8887f112622544a4803503ca0ae40668009010228f43628a230a8e10bc4b6825d089a035c08740cd819a0e343d485a10a6e0cc2066ce1505a2103c1678ceb019a0f041af81b306de3c841708e8d1d9a2b6476e811b09bd035e07880ea80db2b2c51186c502b2035c0368ad709e210ca036c8310012288c0ac8a3d073a049456c8ad709e21e9c5548ad10a2a07f426f8191009a0774036413995ae0d2c0048139064a07540a1415995ae10d456a834b0a29049609283d082a7087c1bb413986f212e201fce01007d04de1f683e0824b2b5c04884f300120da41ef822e8237103c67580b3019a3824151850f0429029656e843d15aa13bc1c880a4821f177412240f7851e0aba05ec009064a06a205dcecd15b2) (q (ReplayFast.packedGroup 6 0x28741ab8a0d081900be0398ad2804b151c5118098803b2b4c23e801d1c9e00a41688e15000a2b445698acf00b6006c01d8d791c0231841ac8d37032206cc1b7821f012608bc7668ad505c2291c1e48815004a3bf45548831050a3a340178d4f006e17740368ceb016602e4704803f05a615ac0e28e5906ee13ec160815d00fa02841a94037803a2b5400d8ad30052016c0028ad1159e00ec0ed822f15b22b5c3d4805702a20bcc0a4807906d6019c02a402f803a2b5400d8ad300520094746881500b6291c418828515523bf472782d11c2a00145688acf007635e47008c6106b234dc0c881b306de087c049822f1d9a2b6417083c918ee09fc1c681ff011e00bc15d846b0106353c2b1806d032a33ac059804305b200fc1bb8214805f020425a844d033900960028acf00522b4c00d805b003a00ec568822f15b22b5456b83b503b60dac28582e500ad0076014801b00b6291c569881515a22b3c002802f07a22aa441886d1154e2b6456e84ab166207740ed84731546091c037851301be0e5c1a0854f1596289450c80370d1a01fc11c84a9026229f4028879b0a16009400e84a1009a073c392812115d2251429f40518052006c40a802f15a60f4456c800515a2016c5548add16622b3c2398247006e08e4368806f0a9e286455188310f52054420b87bd07aa2514088404d82da0c943884037803600bc01b8e51010200a402d83c915a62b5c568800515522b740ee83d115b22b3c2398513013a1b44037854f1062291c13f87a9096a11340878151082e01ec0a48516806f00a41688e15000a2b44569805b005e2aa456e8d791c0231841ac8d37032206cc1b7809307a22b64418801b15ae2b3c239806f068233ac05c82d30ad6130c03280b3007e382470e84851a9e07740ed85131d1a3b3477e83c91cb203640e080cd00a100be02d8ad1159e001403b8b31006e02544188acf15a6016c014801b00ee00dc0028ad11662089c1198ad90412077452387a900a604d42cd80c90182155c099844d15ae00041da839f02be01a40fa804d005e090204ac11715b20ebc119405380ee089c1cd805280ef2b4c5548adc80b7006c5678ad300522b3402d8077106228f40f3847d00fb2b5400d8ad30052001456787a915a22b741058a3d106208bc56c8ad70b42076c0ee8079019a0e7c1bf80570a6e04cc19883750a2d01de0148acd000a2b4402d801b15a62b3c03b83d115ae20c451e81e708fa2b6456e81db03ba0334289407795ae2b445668ad300b62b7401b8005166208cc567832515b20ed451e883100d300a400d8acf15a61ea41f8836b03b20b940f4405b95522b4a029cad315a200145678b3110622b5c3d483b5006e12740a1833315b2250c1498a1d078e030c05f859b0cda03242268375084500de2778ad680372b4c567801b00a6001401b8ad1159e2b4c0048acd0036045c56c8acb00b6124c075836115ad016e56b8ad1006e2b3c5698009159a006c08b8ad91596016c01b8acf15a60024566801b15961aec0028ad106d6045c56c84ab03b6151c3d4849504220ed4294850b05c6025c0588175046e297c53080e70305016e03788310681014e0848ad4806f2b4c5548adc803731841ac8acf15a600240b083c1024a00a41688e15000a3804034801b05a60a8c12c845309860194568805b15ae2b3c569801b00a62b5423e8005159e2b4c034801b15a22aa43d48b31011a02241e883b5046614a41db8151006e0d5a02dcad71d9a2b640048acd1cca3854700805b08fa12ac044808d04522cc40048acd05a22aa412382330a1a3b7477e896f148e20c41108e8d035d016e56a8aa90a4e0a4c0b78efd10623a3423e829315aa2b6429b80a506823b74059809480a729dc293402792b20e6c1ab81b880372b5c569847d004e2b3c00d8ad515a629dc03b40279d9a2b6401482d11c2a31841ac8acf15a600240b083c1024a3804002806915a235e40d9836f1a6e0b4c2b584c300ca399400d8e4f008604e456a893b1a822cc41138acd148e33f40138acf15aa168449d800500d22cc456987a9076a05bc149833105ce0b741b5853905ca138a013cefd1062009c7468c77058214c4029828500b6099c01f81a6803700a41688e1518c20d645678ad3001205841e081251c0200140348ad11af206cc1b782d30ad6130c03281db1662089c566801b15a600140348ad107a20ed456983d109de0dac29482e3010a030a00dcad91d9a0d842558efd093e20c4239838d072e0dac01383411d1a3b74059807905ba0bcc069830d0692006a03bcad50b421ea4198893b062203140918ad480d32b745548ad2804f2b4c2ed8076803701f4034820f004e006a03bc029148e2b3c56987a902d2063c03b82e902fa204431c845d076503660f081bd038e067c0f580d88143005c0e04055947a20c40ec81370a2d006e11f810509aa006a028cc7700a233f46758acb18c2005c08582128053039423980e5000a2b5c56881dd03b60fcc0148133043900a6072805515a6038c56b8ad1000a076c0ee83f300522aa405080570a890286037839702d5015e56785a112761ea41ae83970a6e149c02b81fe80ab00a456c87ff159e29dc0718ad30a461ea42d0893b00aa149c050847a81cb0eac56940e381c6098c071800515ae2b440ee81db040614ea071c2fd15b900a6014847d15a5) (ReplayFast.packedGroup 6 0x41158835007e205451e800715a60c9443f8379000604ec01b400795a22b5c0008005021a11cc115801504ee001c566800500022b4c239822b106a1b440ab4007813e2b62001cad701360632000cad315aa148c000847d15a5000600283cf15a6000408f800f000a2b5c001826d15a200fc56a85a10f5211cc003801b1596007c5cb8545072e14dc00e401f95a600fc5688003001e000456b84730f52001c00d8acb053e00141368ad50b42007c1cb80dd028614dc2a081d0803f2b4c5688003001e2b5c239800504da2aa427c401b92da047c56b836d000a09b456a85a10f5211240c6801b005e050c04d8397046a250c03b8537008a0b9c5cb82a109c6031c51e80e0800f2b5c569800108e625b408f800f000a000c1368ad115aa168401f87a9159a28fc104868d052e2b2c22481430a8a250c0748397046a0bc41ae84a90a6e0c244f3812c80032b4c23e800f15ae000c002826d15a22b4c5548007000213e200dc129036d001e569844d15a600fc56a81c9001e2b5c00187a9022a009c0a8811d00360dfc56a8ad10a6e2b542d08007007d006e1b6809d008d003e01f822f15b1001e47883148007000c569852315a9000e569847d00060f3c002400380062b4c01f8ad500ca22dc23987a902a2007c0168ad10416168451e881500d22a8c55381c904ba11fc334813d11f201e4267888100de07ba001cacb19d6001400f8ad703762b4c01f8ad500ca22dc459813f08e61ea40a8802d00e631dc56885a1147a2054034806b1d9a2b645518aa703920a7c08f825d001e33fc0058c6106b2016c2458d79032a00ec70a8d4f15520b847278e8d0aea000c7278c6100b615d405180611a9e2b4456a81b1191a322c328801b0a9e07fa001c0a300e2054c27d82c1037a0154228835300ce23e447f8501009612cc44083970462273c69b800302e6001a039cad7000a252c30d851f05e224f40a1406b916e01ca032c06508fa2b4a032c005079e01ac569801f15a22b5c00280750966019203acad115a62aa426f406980ea01a2035c005079e2b4c01f8ad9003e1ea40a8802d15aa0b5c40a8a3d0b422b5c3d4800500d201ec13981d500d60de408f84a480f72b5453b802480d30d7449e8143106a221405580af0685003e569847d007e205451e8069001e20f42af88f910fd003e56a803f00d222dc569801f102a2b4455485a115ae1ea400281c904ba082414b84cf15b22b2c2588033089207741cf837f001e08d418483db11fe08e2034c005079e2b4403d806880ef2b54002803306fe14dc012406595a22b54002813b0a0201940124069807e2b64117401f95aa007c2918ad2803f2b34569803f15aa01a40e4820915b2047c40a800508e623fc00f823880d32b4c23e8005079e11cc5698acd007e2b4456a85a10f5201dc01f8ad315aa2aa42d087a9000a20d40a1894314060bc41ae8069091e14341cc83970a0101de036807715b201ee5698aa915ae001403d8ad5000a026c04e837f0a6e0094139809e80f70dac0c6407795aa0b5c104806a80e70b5c17b811480df068c19e406d902a0b0a035cad514ee16843d481c9022a094c0ce833b023101a656a8ad9005629dc0a2402980520cfc19b403f95a600fc5548adc807f2b4c23e803f15a600245668aa915ae1b4451f800515a2133c11584b3065100fe569847d15aa16845698aa915ae1ea400284eb15a20dac0cc818d0136027403484df06fe12cc29b833106460b9c4a1803f09c501a65698009159a28fc41884c715b1019e56884cf11fe0502001cd631aca000c04581a280572b644ac802a80cb0e5c29b40619c2a05da02acad91d9a05e40c08051025e03c40298055041a3b741fc401395ae09b4121400f801e004c159405b86b205540b0405788ea103c17740559dee03d2029cef501e9014677e811a809b087c09c4007800e06d200bc017159d012e0e18ad6807f14e456a403b834a05c201bcad7088e08aa017cad706da09b40db814308d2012c035824d01ed00a605480ac804f113420940258f522b542d0833105ce152c0f1401f95ae0e3c280401d95aa0e540e483148037001449d821a802f2b2c56c86750f6a00145128255050e01840fb400595a611f400e8ad100362b3c56987a9005200140178b31102a28f401b8687154e1b445518017004a00140178ad3006e007c00d802907a22aa456883c915b22b5c0ed81dd004e03342894025865a00944188a7d120e1462012c565019e03544b78293093d005e01482d11c2a0014568802f1af2380463083591a6e06440d9836f003a2b3c56987a9006e007c368802519d602e415184c300ca02cc01f8e091c3a1214554801b07923a341e88ecd15b23bf45988089048e2b5401382e106ee353c1608017017500de0028acf00522b4c00d8ad1005e007c1e88ad915ae076c0ee8acd006e2aa45694037804e144c19281a90199009e5698acf003a0a7c014883100361ea456a81ab010200b42268150803f006c40a8ad1005e00740468089159e2b4c113801f148e1a1c06b802700de2b5429b8526804f291c40a808d01121a1c06b827f15b219cc4ec802706ae13f42b083a4803f2b340028acf00522b4c00d8ad1003a00bc11381dd1062082c00f839100de0c940d5401f959a03440ad8a3d106220540468089006e108414580d7003e053201bc7a915b2))) (q (q (ReplayFast.packedGroup 5 0x2b5456980bd079a23a44878913065a0f72008c3e50022000a00bc00d00ba0012004c009002d00ce00480548063002401c402f80120292006c009001900b600480fc805700242b4402980120ca2013c0090809009600484de803f2aa456e401d95522b7200cc33300132aa45694007800600d45694005959e000e0038ad50012000c0998001000a2b5c13a8504800f000c002800115ae09d409984cc80072b4c0018aa915b9000e00c8ad500062b4400e87a90b422b340008a11004a001c047801f07222b5c277800504ea14dc0a1812d04b5001e56a801f15a2009c003800107222b4456b84ef03fd009e000839115ae13bc29b8526804b01b4003401f800e08bc56c400395a20064003800100062b6400e8a3d064a2054508887f003e00041c88ad515ae13bc29b401f8002006456b84ef000a09d400388f90049000e000801f000e006456a801d147a29dc1928ad709de001413a88150066284443f837900060a2c1938063042e0de447484c0803f006456a8a770b421ea456586750e99006600080190009007656983e5000a00041378ad709760074000802915b20e4456b800504de007c0138087011e2b4456a87a90b360f940a18537025a096a014c001000a09bc00f802715ae166c56a83e514ee021c04787a9028604b412d402795ae0f940028367089d007e569802700562b5c0008a1314122b542d0800504de1ea400f836d005a0014099879b02f600a2016c02700561ea40008ad50b420f94002826f06ba24f40a1401f803a007c000800507ca058c1d383a9036d00ae0008a05004e2b5400e802b15a600b4568800107220f9429b8526805b00041f28a05004e2b54015801d0722001c0ff8ad0804f000400e84450009007e00f8001003a0064002401f95a62b5456582bf0001007656e8aa915a5006e53e812a802f054c27d82c1037a0e0c26e805100a603c41f2812e802b2b34133848305fd004e56a859f122a0a82004cadd000e25a417a4007800e089c56e4007800a000456b84ef04ea001c1d383a90a15001e0038ad7000a0004222811304ea13bc1b382e515aa004c49e800915a20274101856680132b5456785a114b6298c0538ad2800f001c5698009159d003e02b8400800f14b45678acd15ae00042778005141a003c5698007083610e45688ad906ae005a007c0010a5a001421f8ad3000f2b3c3d48ad7000a000427784eb159a291c13a8a11141a2b44267800d010a00c41b581430a0214bc2408049065e2b544a181750082054414985a105e20114173835d040224ac26080e101e6154a000cacf15a600045548adc80032b4c23e8007000212340024007800a) (ReplayFast.packedGroup 4 0x540b2836f0099003e0038cfd08ea003c169400b800e33f40054015803600ac5698007159a00341e8896d12d62b640108015012e113200ac01b1d1a2b4c00683d11d9a0b0456c8ad7000614541a78e0100222b5400e8e651546001c56686d1148a393c1688e15154e00541f181bd00661144736845f07fe02cc0128ad080432b5c0018091030a0dac5698007159a05243e48ad100f2133c01281db03ba0ad41808021009d00ae00d8ad7000614541a78e01003a39947468ad300222b540068aa3000e2b343688831148a393c1688e15142a08841548aa714322b6476682c100560f8c0de803308a239b422f83ff01660094568402b959a056400ac14f0112005200ecad70022393c0018043069e145200dc01d15a5005e448888f03ca07e40a581870035003601b8ad7000602440c28283106a01640088ad51276001c566800d148e20541428017011a2b4434380d70055005e0038acd106a291c40a828515ae004456a81cd15a200c400b8ad9028e0c42016c8fd11f20812009c0110026001c566853508aa23e4112400d802200dc5688ad7000602440c2828300b20dac56a893b0a2a00c4267800d076a005c0cc802b15b20e2c016829900be051c05b80b512de10ac20c87ff0622036c01e40378aaa2b4a01ac007159a291c40a82850022)) (q (ReplayFast.packedGroup 3 0xe0088e4f1af2003400d801d18ee003c0ca8ad7000614541a780431c02002c01d8091030a0dac0038acd106200541fd8ad505c23a3456986d1148a0b4470a802907a22b647668013052600640178341072e3b740598ad107fe0e7c22f8023001203e415c4013800e2b345698015154e20543688a4500222b545518831006a004c14f832d002e040c25a401395ae000c28a834f00222b5449d8007159a0034418801507f6291456983cd0026089447e802d11f22314422855109ca032c55380fa803b00540038acd079100565698007159a1b446bc8015032a003c63b826a802b399400580111c9e35e41688e15003a) (ReplayFast.packedGroup 1 0x2b4c00f8ad7000213bc0028acf080e000a000cad307a22b640008ad107ca009c567800387ca006c00184cf15a1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008800400a000004400002000000000000000008400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008800400a000004400002000000000000000008400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008800400a000004400002000000000000000008400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 157, 178, 182, 205, 207, 218, 231, 235, 251] 0x80008800400a000004400002000000000000000008400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

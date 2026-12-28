import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021e43a839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1722dc1c837)) (.fork (leaf 0x10d1a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xf61742d853) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5d03a)) (.fork (leaf 0x17e27c4781f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c234466851)) (.fork (leaf 0x1de1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xc21642a849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1121ed)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61dc39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xa213c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde13c1780f)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xb614c2581b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2fc588af) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023f4768bd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619c32863) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1181e9)) (.fork (leaf 0x13623c45883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b43284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xde1a433847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf617c2d853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea39452865)) (.fork (leaf 0x20220430841) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1b23542c855)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0x121812))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1941a825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be35c678c7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x87)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1141bf)) (.fork (leaf 0xe619431823) (leaf 0x124898))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a2344580d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b232463889)) (.fork (leaf 0xee19c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15224444809) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1021842f851) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433829) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21842c857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e434839) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10218428821) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742d855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca33462845)) (.fork (leaf 0xd219c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4778b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x130830))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda19416825)) (.fork (leaf 0x15a29451825) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d234464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1da394668c5)) (.fork (leaf 0x1622b448831) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc59837)) (.fork (leaf 0x1b21842c855) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x85)) (.fork (leaf 0x14227c4d897) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x16228448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45282d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x10615d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde19c31847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc56891) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf616c2581b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239434865)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x10aa13) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635469853)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x1111a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1c237c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19626c45883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10e1c5)) (.fork (leaf 0xee1a433847) (leaf 0x12789e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf617c2d81b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x20238440861)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xbe15c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3ac668cb)) (leaf 0x1101b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe1742d84b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5602c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045f8b1)) (.fork (leaf 0xd619c31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f45682d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842e851) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c434851) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x106a0b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb155b2b4)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e434859) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744a88d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c821) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61dc3a873) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x20230440841)) (.fork (leaf 0x1131a7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12222408809)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xba16c2981b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x6604c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x114a27)) (.fork (leaf 0x1a62cc49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622b454831) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642a819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac71863)) (.fork (leaf 0x104a07) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224446889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x1c629451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b839)) (.fork (leaf 0xf616c2981b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2c45782f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda1ac1682b)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0xf21642b819) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619c32863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1171b9)) (.fork (leaf 0xfa1742d855) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0x19623c45883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1341680d)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xde1a433827) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x114197) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xf617c2d84b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c41803) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x72064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2444788b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19e334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1a233c668cb)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642a819) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x4f01e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x118a2f)) (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc29833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45282d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xce18c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45b839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12681c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1021842e859) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437831) (leaf 0x131832))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2844e895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b849) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a432829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda19426845)) (.fork (leaf 0x1d22a453889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742d84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19623445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1942682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x15222414809)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca35462845)) (.fork (leaf 0xee1bc34867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf61742d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ea394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac31843) (leaf 0x12589a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xf21642a849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da39471865)) (.fork (leaf 0x1021f43685d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be344678cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7)) (.fork (leaf 0x17e2844f88f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe619431843) (leaf 0x124818))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2d857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a232463889)) (.fork (leaf 0xde19c31827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22844c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc578a7) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1021842f85d) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e23c4580f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c437869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d63346584b)) (.fork (leaf 0xe21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xce19431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10e1ed)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x10f1c5)) (.fork (leaf 0xee1a433827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c634c61883)) (.fork (leaf 0xea1a432845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd219c32863)) (.fork (leaf 0x17e2c45788f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac678cb)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf617c2e85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3446784f)) (.fork (leaf 0xf61ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023045e8b1)) (.fork (leaf 0xd619c31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16625c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1822e45a899)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea35469895)) (.fork (leaf 0x1021c428831) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1722d41c835)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a869) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a19fcaf716710cf643486e10e110cee5d1843886732c8443488870dc2215219bc97703250cd621b8b28866325144a38b38865f10ec594432d95de2bd459c432b896e2e2425c4327965a0764193432991822b6c516418383062c9a193c5bd0b5d0c962728b8f09cd0c8e592831b171a0d4218dc35516490c662328b24823304643b88b2a861b2c74434830c862f16ac596430f91d622d4485430d963a198c53a87a0815b2cac25984bb015a13c40ca42f58252157c0ce42dd85ea0b72185c12909bd0c261fe83f903290c1e4a48943032d0c1624585b285d3126c173c5e90b4d0b7e4e082de85c30e941d3818c8307060c4c582df938a065a16ec2ed03190b6e2f4809d046d0b662f580a1046d0b5e5bf881285ab17ac2d342d392d225b40c942d184822dbc11e42cf92762c920c1cb27130e060c4c542cd96520894161c391071a0632112cb2905de0892157c39507260632156c35b06c2065214acfd91fd1086e10d8e188527086c70b429184363852147c21b1c250a2e10d8e10839307246974289839234b2143c1c91a550a160e48d288507072469341cd839a3482140c1cd1a3d09f60e68d1c84f7073468d4275839a34620e8c1d11a0509a60e88d0084bf074467f425983a233f212bc1d119f509560f98ca084a707cc64f425183e63272127c1f3193508d60e98c7e83d307a4637422f83d231b20f6c1ed18c108260f68c5e839f314410481cf188508b61048c3e80bf2c5c02f4227889e2ca2112c4490871088e1cd818c84432c942ae821d85920d3210dce0d0002383a106c95f12c62ce20f7ca0f1422064a0f3cb1d0f4e2efc3d241df98ee31e4048c6b901222c9a0e8ccf7036a33e20e6cd150256345a0e5cd0516ce341a0e4cd2303763492099c6e91641030e66580c28017002c66e8ccb038e002c0f881f319ba04cc6488ca11966002c66f8cbb1989071e6528b5f194d04ce6658c8716b23222005c20d026607cc65181f1192a07bc64281e918ea072c0e481cd03a2077c0e3800b1fce3f94602400b8016304a0e3c1c71841077e0ef8c2a83a3074461c41cd839a31220e4c1c918b1072e0f38c66826707cc0f881d303d207b465b8cb9194e32846488c93191232046378c610436073c0e58c41188630f46188133185d086e6288c4d0e31083665d8cc884130824616819b185d08260e58c3083e7325c0db8c9883e3074c0f78c8283a707c40f981d3039e072c6298c55189a31046218c3d186204c461741f383da318a0f8c1e918e107be0f781ed03ce31920f7c1e918e507b662d800318b907a663481a918d5079e0e481d318ad07260e681c9188d07360e881cd186d07460ef81d11851077e0ef81e71fca3f8c60141e7801630420efc1c7183d074e0e481cf188907260e681c9186907360e881cd184d07460e881d31fc63f8460041d38016303a0e8c1c71839073e0e481cb186507260e681c9184907360e681cf1fc23f7c5ff41cf801630320e6c1c71835072e0e48c23039607347ee8fdb17f507360058c088397071c60b41c98392072c7ef8fdd17f9072e0058c0a839330640e3cb171829002e5898c06801300245de800a838b00245dd800a838700245dc800a837f00245db800a837b00245d6800a800f00245c1800a800b00145a48006837700145a38006836f00145a28006800700145a18006800300045a08002836b000459f80028353000459e80028337000459d8002832f2c6458a8b34832b2c5c5898b3283272c5458c8b30831b2c4c58b8b2e83172a94005418991ca001a0c3c8e3000d061647080068307237c003417d91ba001a0bdc8af000505e63c7800682cf1e3400341658f16001a0b0c789000d056e3ab800282b31d4400141578daa001a0aac6d3000d054e367800682a31a74001413f8d32001a09ec697000d04ee349800682731a3c00341378d1a001a09ac687000d04ce32280028263190c001412f800e1904002412d800e18fc002410b800e18f40024103800e18ec0024101800e18e400240ff800e18dc00240fd800618d400040fb800618cc00040f9800618c400040f7800618bc00040f5800618b400040f3800618ac00040ef801218a400540ed8c2e0022075c603001103a6240800881cf11ec00440e585be0012071c2dd0009038616d800481bf0b5c00240dd85aa001206dc2d3000903461688004819f0b3c00240c9859a0012063c29500010316149800081730a4400040b7851e000205ac283001102ce09f8004816304f400240af82760012056c139000902ae09a8004815304cc00240a782620012045c12f000902160968004810703e400040818172001203fc0b7000901f605a800480f702cc00240778162001203ac0af000901ce056800480e302ac002406f81520012036c0a7000901ae042800080d3020c000406781020002032c07f0001018e03e800080bb01ec000405980ee001202bc073000901460388004808b01bc002404380da001201bc06b000900ce034800480630194002402f80660002016c031000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x5a458e462d82de2c720b8c17116390a360da8758800f001c146434f869e2c92315ca31165518a65198b2a8c4b1e8458e4623946a2caa310c1c516150d5e1ab8b24869b0d34592461f95922cb230ecac31659186642c8b208c2f28ac595461595962cb2303cac7165918165628b2c8b5316a4596459183521a9227ec85b164113de42a8b2084bf214459042518012189a01fc025006200fa0f6c4f709fa2cda0e3c25f038e33ac6708ce30e71071e2c88251199632ec65f81c703d9114676984511da9180e4298b2088df2c84434846e82d705ac58e46018bea04a40e845ff817e02f40c645f9829a048c0ce43c98cc60f222f8cd650fb2359a194c329165517be24a818c8bdb274c4ec8b388bcb297c5f68a568afb15f4627425184a233521c5c38b1f5917861c58faa8b23094466b41df83be31ea2a9c55319150bce17782f305ca164452b45df814609dc11b45dd9182263a1b1ce8106c63a0a2a7c1a90722153a2edcdb5106236da2e6ced3138e3b522e5cdf307aa37c22e3cdc31b8a36d46db8da9170236822e2ce8112963a0a2e1c9d5167116fe44388508b6f0b2427445b18252139a2d6c5f5013608da2d2ca6f0a81168659383090a932c9c1c2844907a510f61838549032d10de21e8b93086d143659282e508ca14322cdca9d095a295a2c8ca9d1649162659582ab0ba212ca2c1c9c3137e2ce225bc96b12de0b9e1738b2c854f2cac15384f1096d160659582ab0b7612ca2bfc5f5046d119e122823e88332ca4222845908810f56590888e86a7119423382538d8e1c8a11ac3d5165907ce09c813d121107c620c89c7164d074e1a98b2483a315b428541198336193a08bc11702322c720e6cb2b09de0caa0e5c8ed14da244a0e4c3fb07ee2cda061ce8106e63a0a005c1cb0afe07240e681e91a26074412982350016074c0f881f319e6338467a8ca51976030c6538ce30dde31e2061cc7f1926030c6538ce319121c52061cca1191e327c65a8cc50186336211ac235195e32ec66142539976094c6628cdb001633d22bfcd311a75072e6a78d4d0afe34f40e58d3e8aff07a46878281051209a66988d3883d309a42bf825119b607a41298cc68aff33c41288cd5199633bc6718b6119c109460f48cbb198507b60e78caa83d3073c11a8cb0839f09442bf858103d207b42be81ce8b03077c63e457f8aa632322bec57d189619fc626457d964a313402d8c4a8af737fc0038e008af338e40028e3a8aef391c2bb8e4716520bfc7244577964a23c472445759e1a0f5c78745699efa29dc7bf438b87163ea426e8fa687172cac1c58fa90a2e3e9a1c5c38b165915867e481c51f9509567e880091fa5094e11a8cb504aa154c0f88c90846b094c2b081df046915862a98c8e8ab738b41658e2a8ab32cac24480ac8aab06bc02381a08aa7321c0528c888aa33384671874b0e8e065a01fc667162600fa2a7c08d010d022e0ce808b0341152645d89128a87000417585428a8b06240cb4543853e0a5a2a0ca5f17de296229fc6df0caa193a299c6dd0dbe064a298c8ed14da297227dcf5d09f63d7a297cb2707062fcc4c64383930a2c9a1bcc38306f20652295c5f50a3e149e05385238136065228fc121090114767698ed507fe276c593451b965a2b0c5f98ac884470e5c11145178b7e145626e8b2a8a2716b4596450d964a0ab40ca80490645142e16484de89eb281c504819289c71e8c58e44dd95be170c59641538e4e054c26cc733032d135e0ea81d703191356436826f1639134e5a9821689a32c740a384cd963a043c0d581708997091c0878218899317241258214895f075c04344ad91f223ec0c944ab965614dc24984b2895313c42798194894f25744b3819689232c9c4c58be71319054e39381530e4512164c38b26890728b45954481848e08fa053c237047a029c23fc249032911f64eb89dd032d11ee53688f314b111e6088832a88ef13a45b684e2870317ac1c044758d5a1c22239c08b032911be590880d10a510ee590886908750e2e7d38fa907162b8c593442b8aba10aa234cb211106201c42b445b90d2214a228c9d1139a065a227c8f3141e296221dcb210dc2221c42a44398ba20f2a21acb6b034510ce479890a86a30d4459244319ad63602217cdb5049a36da215c2c906b110a65e3872c884f263c593415182a205640c9433f95e20cfa212c1a716da0682211c331121910863b18758837f3e440df8f92883f1d8c0c943ff9da60ffc76a4415871216aa205caf115ee0cc2203cb2908762e7c21b44039d4a3aea200cf1b037a3c721f3ca9d14c50f767d983dc87cb2ca41cc843687c32e842d743df964a159c1a8435586aa3ef21eec3551f750ea61d48b2687af27fc2378b24864f122c19343d58b622dec2d343c5878a1ca20c2c185031224221e4c8690dc21c2a1e2cbc50e550ef658e886902c10ac615883bc878724a4490890c87831bcc37d8728877b23145954161963a1e8c0b087a08777117459243b58dba1a921d9cb250ace0d4a1d8c43916510ebe0ec85ac875717042d64327965a17a419343a9879e2e241e8439b953a296a1cacf5d09ea3d7a1c5cfa70ba63ea21c0c1d90b650df64858beb12110d567db81c31f710d2e5d3843e869329d44768a5a868719ec1a14347901e20340c9433792f20cda1a2c72317a21c921a1c8870dc2) (ReplayFast.packedGroup 6 0x145c0ec85128f1707840ee83028f13195c08c4787848e04743ac47859166234432447838cb604623c0ca13094a2cb23bfca050bce08d23bdc109024a18ca3baca9d14ad1dce124809b04751dc635987310e1918a659586230c5222f43b681968ed322dc3244765828e116c58e475d87aa190a3adcb1d035e00ec0b64759847e2d6c1204435886a068226ec5c109ba18122f7ca6f14c5124e24985ee8eaf09c413c8b368eab2cac08a8547055616245d784b08ea721f4430864e8ea30a7414b474f858e0a5a088c11102e11d360f281e303191d2e1ea825e8e9306ac0d783088e8f128c250818c8e8b2c742a3811502d305a45b8816a8e8706ac0d781948ba729d42a044dd89ba174c595474184de11a239fcb1d007606bc316473d965a2b6c50286048e771bac2c8430386020c0c0c64723941628340c9471d94161c6646a86488e2b3b8477183ff1d8e1c1e7548eb28aa73d842a947059e7a3d4a37bcf3d1e9d0a3e7978f03051d1bd676c8eec8de7156c76446ef9d5e3b22374ceaf1d851a3e7438e9c8d1b08bc738468b9cb639c22bdce5b1ced15de2bd85768d1336ec6e846879b76375a342c5611b491a0e6c88da48d0336446d543b5876a360212bc2571ab919f66a18d5c8ce3095c6ab46139a86355a2fec5cb0d1e3bba2e5c5790d1a3b6a2bcc55b0d163b122adc55b0d123ac22adc28b0d0e3a7a145c27b0b963a2213dc22f0af239ca117c55b045e09ec1458e228ab7156c72e422f8b8608bc3428de88b8716dc3418dd28b6f15a43408dbc8ad3158433e8da68ac315843388d928ac30ed42e18d82876b0a0c2db8d6c8507095c1418d5884af09d412b8d4487172c8444386ed10a10ad64bc86ab0352200436183b4841317f415a40618c2601820e7c1cf19a208242b48ce884eb073c13a856119a506fe0df838a8d271a4c1c54697837e1a5a371c6930d2d1b767ad8f6c8db73d647b646d99eb63daa36bcf591ed51b5679b8f4a8da73cdc7a446d19df20a4a367ced11dcd1b367678ee68d973b4477246c99d9e3b9235dcea51d791ae673e8e928d6b39fc74946a99cfe3a52353c2871ccd086e6ee821a8d4b377c10d46a39b66371a350cdb11b8d1a7e6d98dc88d3b36246ce400b801635e234dc00b1aed073e34d81cf19591a6e6548cc084ab3f0412a42899f7e0952140cfc11f8909a67df8fc4838f071c6b0422d838e357a005c1c70016358a0f4c22d1a8d071e34d826905120a040e381e91a211a6e1168d4a8d3308b46a442559f8609521aacfb506a90e2e7d2838a8d2f3e8c1c545e19f42178234acf9f0bc106fe7bd81be8d273de40df457d9eee15f2348cf750af9154e7b985528aeb3dc42a942939e160a4a148cf090521100678384010aea3c52200c4011e451a3e76b868d9d821a2e75686899d361a1e74285cb9cde15e62ad8e58850f38a414342859c4e0a1213ece2504f915de710827a8ab70a2c2bb85791c3e156c71745798af238f22bbc5771c95086e6f7821a84b337b412c424f9bd6093a2bdcde7045d0a2e342828b0af637942e58df48af715ec70146859b9e1a0e6dc86819b4619f66c786719afe170e6b485b79aaa0a0e12b8d4084eb339c10442578ad216dc14182751a12339412b45b79a6234ca2b4cccf0ac332a465e41df987a077a14acc3b03bd095614a82550ac23f3a12ac2551fad0a5614a85690ac23f322b4c2551fa906fe0df8f8f0ad23e120dfc1bf1f3115f62be8f8d0ad23e0a2bec1bf1f2d154e2a98f8b0ad23e022a9c1bf1f290a4e14985751e310a4e2008f2685230a442ba8f1685231004792428f851e15d4789428f88023c82143c287051e156c71b428f8af23912143c5771ca50a1614282870ab638d2143c5791c850a162bb8e5084fb09f4142855b1c650a162bc8e4084fb15dc727427b84f609f42ad8e3084fb15e471f427b8aee393210dc21b04f6172c6fe427b8af6382a12cc29304b2172c6fd42598af63822127c291049e172c6fc424f8af6381a117c28f045e172c6fb422f8af63812116c22d050e071c686827c845b34c469b420984120a1413d82591a1508266988d3483bf093c2a981df045e0824116857c8a7f12b40c986750a7d0c6647b88ed06320cd2257c1a9013a12ba082c1b5029a048c082451d9da63b5428e85c2838b0714585456f8bce16da269c54114be15bc59244cb848e043c26984ca8cb3066c29f4421836a108223ccb2b09e611e2240c11d090100260048b1088eb1b9423a462783520ed21d1cb2d07460b52174c2e91659186e1f78b8f07e1158e2b1800908c6183c31345af87e62d5c1f645398e162f34388416f889a071429c860b0c3505060dd84f3023e06ac088814082db2c740b68b6302dd16ae59685af174e16aa195c32b1655193e42a8b20817706dc05d464d8b5e2cb22d3c5a71659192e3d48b1c87970f2c5934649800222c2323ca2f165519160e2861a88831104594443f887e2ca2321c857164119064298b208c7f06dc36d463d93122c9a14bc001052d18ee4c58b268c7306f45014637927a2c9231ac939164912ce2598b2a8c6706d408243cd879a2c9a1e7c3cf164d0f4e1e98b26890f06f424343d187a22c9a043c1a9010d00d60cd8034897712ec59544b189622caa25ac4b5165512e625c8b2a8c6306ec0a0417382e62c72317c16d163901e6001807882d3))) (q (ReplayFast.packedGroup 6 0x218c321494d963a05cc5a581709283112459348f19642097c5e986188f430b4c3d042ff85fe2c94478493f81c2065249ec21100ee085a49dcda91b7d11fe123847e92730e3c2e085b2926f137c06d84e687272cb42f481d90b550b8e1c9829d05c620522accb2b0ba20aa42ac4935964a074c5c58350926712743a74931853a0cca497c6790fcf195408c47cb8fce1f2c0cb49298a022cda492cee11ece3bd47aa8291123f22a47a2491b8122084a48ccb85079d245e3598196920f157c26f49058abe139a47ec033032923de08b861691d3201c473caf91599239635688b90325238e1f78b8b07d9238622d8b20837b06f459c48db91b62caa46fc8670d6e1c2246ec8310006065246dc64717ae188a46cc0030812065246bc12509bd08ee11f8b550475234e0d18b4d0349234653a8a62919f0f5444088ce808b011401881a2919f028c11b48cd808e015e13b819c8087015c021862c9197023c1e748c9964a3a2c2e248c78bd217ec30f48c5922604ec0c38196918727944f78b27070a110226cc46d01460fa208dc73109b1041e083811b0c6522ce1c382c70ea119fe072819480b7016c33f8b248b132cac29a858883f708040fd84b2916316f43f947838dda19d43c1483f823e06ac0d147bb8376065a31ecb27104218f23d4c6e109f907a614a8d53163a34fc3ea81e91ab635ba349c7a90d251b4641f86d0851f1eec41f828e8aa71ea42a945758f5215d2200c83f08011a6614a86988aef1ee42bb422f852a1ee40ef822f1ced09f63dc827c8b6f0a540ef85b71bad0a163dc82848d4f1ee4353422d852a08b2457c29503d1095e0ef829504ad071e14a81c68ab7077c3dc82950ab63b0a13dc2950f72077c13d468d83be0a543dc868c8d0b0a540ef86848ad30a540ef85688af3077c3dc82950af10a2e0ef82950f720a2c74e467183be0a5433845c3852a077c2e148ad83be0a542db8dd0876b0a540ef83b485070a540ef828284eb0a540ef8274839f0a540ef81ce8ac30a540ef85611b551a76005869c8de70a543dc81df0de51b8e3d486e2837f1ea40df46978f521a5a2bec7a90af91a463d486908dab1eec36a46d38f761b4a148c83f05210a4e41f8efb052522ae3dd8f3291531eec79a48a78dca1b9c0c948a593da1882158c8c305622c9a451c6e50dce07ba093c1270c6522860c68223058e0fa2445c8671115227e595819509520aa425a489d82d601140b8489b964e0aac2248385079516fe2df8b20913304a411f48978dbe1e2244ac42f1b85224e5328a6b1671223e081866d02a5222e443885c90e718f45f1863a90e325c44b9819290db157c092819c8c972c743258bd709c521ae593838506120ea2430c2eb05e2063242fcb2d100e2be430e43af965a17ac1d74437886e2ca242dcce30e7233823efcb271d560ffc3ef48598bea04a411c48519642201c590888310a11a6e391869b0325215e7b48f4d1ea1215658e865510e218922f8cf5d10623d7a1afc1df052a0a0c21883b50be2354a1aec35d06be2cda334c2ad057e0d5a329c6690ca60462429c1290349213659084f70c321bb41a3484b86c639d4424ce551cbd211e1aa869507ba20f2422ca7514b10cee19d832e908711741c283e8907729b4530469b96562b6c45c848280170a5434d88411076002a420c7d51a791eee79487811e550a5668281171a0d077e0ef866705291ee63dc8b270f7520fe77f89ef1df920f67e38254907707a40e348398aba14b241bc5f11a7d20d6164855d09bd20ce4ee8382906329145218196905f15c42af8a5a822306ac088478f8f1e2caa416c2c107f216ba415c2c908ba0fca314cb2b032e18a445e8189122520a65e5870a904b1cd439b8b3890432f34213481f830e05f431e481d832e19bc0a9481b8e621af439447d18abe14b2360ca6d0fa1189e36086268f8b2cac3e28a6d0f361ffa0e2ca7103892066486817d121520561628296902329b459543458d8e0d12404c4df09ce0b04400c0b103291ffe1838197117a244a3fec36903291fce2f485b280132bd400447ed872a3d9a3f5cf511ec51fa66b281c11acd0c9608f84f306491f9e6da88371b6d1f862f88d530c251f7e75987dd9d8e3b720e7ccbb039d1f6e72f8e748fb335943f18d668faf3d745228f5e8fab35940d98d66881f3b4c2078ed48fa73d047a847d1965629d453b87c916391f3e6c68d948f9b045410847c1941e1f023e5cdb5107236da23eced308fa3b523e4c1150971002654c80088f8f29d452c4157884e055c24247c5965628144608a6d0cc11f0645a86488c6b0bf417b818c859f2c9431a8be9059d1ef6023819e8f77386c1588e1c8f73386c4618e1c8f4f13bc3d347b79182072a3dac28d03251ece16384768f5f13d429847ad9d963b820f8c1f103291ea67c385711f111e9e2768b368f4b36546d447a3921a2f8c48747a18d5e16423cfc4ed0aae139a355c6ab0b21198624181650c4504fe330890d027e138a3cec72d179e1c9a3cdca6d118204ee485813b12251e6639886bf0e511e5e2e085a88f2b198c542890a8f271b0c2c845d590d2217228ac5d50a29177e2fa81290bbd08c639886b10e1908ae1158231033908f611d8b6b0479078e0f281e306051e463ab81a48f1f1db452286168c5f2c743178b6502e51e3659382a907f20f4a28bcadb165a) (q (ReplayFast.packedGroup 6 0x2ae65378a58920f17d448346878d0e093a55bc7470b652ad65368a0514b12ace059819488d711ac1284ab182521d62517c115145d1c46735894b1cd9171e7d785f71f61129e6d785c684cf0c1c2538b250aba0bec164845d06ad07ce3868bc10e21026605280990e5904f60f9813d17da2442131c26704c60652556cd7b03b635f244acda11b5a225253fcb2d14fe169a555c26f0c9d2aa648f8f548ccb1a242bb403d8cca00f458e4aa786ba0d5a054c0a901661d62552c6e90de92a8e23f8195011e08621f8c3f116b60fca49dcd8d085e365449d4941935e25ac4a0843e954304340824a9f93de110254bca911996216c141427584ea2a466528133194d28966cb8da914492a3e4108e788f932cac29b87c8951b23cc47a819295170634544c0a107d12a1e5958a6d0c4529fe5d8851294fb1fdc3fc819284bb0ab412e835c93af044c109427584ea216a472cb270c7a239424848d78e8e0b2446b49a9822e0454241414b829605241704447888e26a23ddc40913ae1eea056cb2b032a0aa405644d9859217d426c4a7b87fa026430d4a799642219c3014a7396421fec30143eb81460faa535c24f1b7e37521bcce8106f23a0a534c0af03290fae1f48b9d07d5294e01c818c94a31f7c4ba407b879601ec1e9440190ee100414a87b903be172c779424f90ee093a143c877050d15de43b857684b321dc12c46a590ee1a9210dc877043509ee43b827a8d1b21dc346428b90ee0a2a527cb2b0ba20454525c4b1175e12ca524cacf10491eee3dd8194852f0ae414b4a478a6a14b201ac0bf009a00d2522c2c90ade02a426f4a3f80ca01a411b4a3d825213aa035c06500d60fa251dc05b0ce6067251cc3f300e60fa251bc5e70bee187a51ac6e110ce2172519ca09112d20f67598ecd0d9e1b4436b86e306aa20f41ee86950d223d9c7aa891f130a3b8438a85cd1d7d1f3e6e185c70bb61f3a518ca090b4928be2e88210945b140c2828194945735943f28d66944b10bc6df48dd8a0a2372511c5b90c8928867408e8301861ff20c1c183164d287e002819691bb140c46e49c1815213a20c1c917030526b659389c1135910865068420943b2c9415683b2920f04a44834a198496091459b423b848e048411d4a17964a0d5c5a781d2942b3a042538e8294272c942b680550699282e2b689c8940726bc30e4a018a2a16ec30f49ff814611841f448779bc609bc6f041c790ee071c4fb8d5a838f071c6b949f79aca359c6a98b7693d73a644d78e9693c71b9c3c449e18e461ed24efc51515b60f3a2c2c5150b0a187a4edc1d5093e049a4eacb79041d05ce018817289bb13742e889d3940a2caa4e8c0c901a20f424e6c0df07950aee15d8296939317a418549bf828e06724c0c6eb0dda064a0d8c1b1035a2cda4b3ca05068e2b322c8c6ad0b2101f60ca847f011e01f44b38981017526f60e8856d05922ebc270498796520e1422e8986937734fc33e8b1d1ade1f524dccb2908ca18d4203498796520b944c349b791061b8439449b591061b8442e49b18dc2217243fcedd1dbe173475f86e88e6b21fc39a872c935f0e7459449ad917e18f233bc6770cea0d324d4c44d166d268608d872c930f112422049659ec615f24acc9f90689253e10b8b53043124a6047819491672c9c1e88b5307a522ae2e7864491532b6c44546a39106097a252c5e7094a074234fc6a30d3e36d46db8dad170236820aac70b02aa1c22447c51515b60e4a445cb2d0c0a2f8430a47918266190236ace811d062592369c3fb07ee1d243c8429385261b5213ec2930da5093e127827c845b08b46b94877838e35d236ac8a90da921ce4548f468bfb100476c8ef2850f0a3c3dc81df052a17f2142c2850f720a1c734486d850a3992410c2851cc5100620088aa85233bdc148426f84de21dc58e464981f619223d0c0f90f411a6e34d8b2a903f1b84445477f8f021dfa1f6c5f501360b4404083ec90230e6459447a99642221c3d4411182222c723e0c101111d02e60a6886c816f02e405b83ad07e50a8e47987c085430a7415182a11022244a3fac6e110fa1cd4393473b8a6a29dc2a0471d92ee1c72357c7f90d5e1cea3bdc1430ef51d4e3a98b208b6317a42d842f985f2261a2a1c8f50fe90b8e25082e285db0bb424e88b286f3253c1bc89590f7512367ae8f5f09f624a20c3c873164d00264fb800882fb05f459381871042207a1cbc48d072e0b1c2a140cf819e038c27042b385622c4c159467d8d3219f21c3c38707e9266653a8818932f2304536890a93272b84303498f95f2181a4c6c49d093e06324c5c65f1221262610781151639261e24e8814930b3bd4148495780a600d2473ca0515b6185224cc96b0931225e3b3828c8feb19cc44b449983de2b843fa88e6892f125c24c818c8ca3194408c479591821e52368c6d10da50dc64ab8371166d260e14184310fa926060368071042925ee76e897591563bc4200496f94763d7a4b3c07b0102085203ec07500fa08524b1c70d177e1c3a4afc8051006064a42bcf391e823d5c36e86e306aa20f41ee869510ae1a424aecae90c41135659084d512b713dc5ef864086e33a041b88e828c9313d445c864892af3a0c740836d12ab2c942e2494b9d022e6c741437192960dc459246f58dea0a3a481ce831205254e59685a9174a19324a8cb2110f2) (ReplayFast.packedGroup 6 0x2c723f8c3fd0bea0e1422e809b05920fd2324c0f70c911e8607987a08ab3008400e85588f7312240a385370fa11b165c68b208a97152c51146478fe21b121d8c3b1165104f63238b2a827304e409e478391de1e0a151c9710545017e02d805e8d131ee43ef45778d1215da336c5ff0cda26e255fc2f1157d27a604684ae886f0e6421b409387322d32044c093011125764f4895c971705145b1c143031922b64568576957f051455f40bb811e02ea1a5c3d511e10cbe7ce8b0a83f307640fc823e862708dc038823e86230c441894227844e0d2c1974a2591021fbc12f494d9b7e1a1a48dcb8b144919b604e854e86eb0dd423f466b8cd609bc5b1891b0e1116de081866c849f16dc127491192222fb4484466b8996170403e463f8d7e18fa0a9c11b0cd6054a3e6c5bd0f99125e24b894c973310c434046898d0a10bc3444b959ec61a441ee47dd8fba0a420f4c1e915a526ee4dd8ad29727115c3ab4b8f8c322f5432045ed8bda18fa56cce8d15b12e36370888316b12c0e3708b0297172dec6df4b899aa61f5413d4b4996920fca583cb29070a112421f45e185922c1a1eec1bf0aea0d542f0828107ba09521d0c46d07412d9622b8b3689772cac25d8b6509692e1643e8642970714542dd84849703219c453864096ff260435143bb91da0bfc1dd4b7d837628825bdc5db1b412cfe59f857696ef21cc7aa4b6f895a2d1259fc7c10d11252e69f8b1d1aa61f5459f48c995b2252c4644b6d9cea2d025b4c42f1b7d2d9e2b88a050bc9103647a895e880b3b4c76a8405081a2cda11acb2d0bce08d2233c38503920fca138c27108cd0a2e59485ff05152d866ec825887770eec1f24b5f9eba28b47af4b598fde219c3214a238c1211345114b5792be220c4784b558e8e0e4a5a7c88112be23c25a6c461087d2d2e27a8a5e969328e449fc059127d2d1e6b78ad2968b296c5fb8a5693a729dc2a389d314bd2d0e430874e9517088c54548a9965a28144544b3b91b225ea1d0c3a1167510562e0841495130e845444b419d162b621bac37514312cfe3098430967b07740f0818c85ff0bfc5944b3b813e0fa23d1c9e50f452cd65bc8238886f11842ff84369667201c478421584262d8c10a49618862365a3e0c4310d05148e1c283090a451b567408e830daa258459c47bb9da63b5420787ba8d7b1af43e04b318aea2cbe2f083dc9647398473a47bb93ba1eea58fc6830cc92c6e7458ad91d652c6674083691d052b7e56d8ade962f23045434b15807205b23e5c263000a1f2a589cb21162322044784b0d923e3e74586452387e60fbc15e8522961f375412740898112021a33fc3f3147219fa586cf551ece2c2e348884680a32c740d7805102d92c2602e86348bb317642da8512960f28e41564a2384da288a259cb2b0b7a04542a384970965170e2e185768f470c1c3d148cf8cbe2432298c7810a622caa19dc33b1651056e7ae815b1ebd21fe1ea8881119e2de405182388f733ad4763887f0f723b72582c981032619d408c46af8d861aba581c8870b7e2f6c27b4b01918229b457684828d1f23d41a3468d8d1a09ec34783631ca925364a68b2a95ff1a2c34745cb8b962caa0efc1df0af23afc2e686f495fb1e1c2934633821a18ca29cc65d0e6614e257dcaf70325234647688d0936b201c4da4af7833614fa579cb1d0cc629d40b042d587320b52402c11b0a71164640285908efb076c32046c58efa28ca2c8c6c50b210f5e1eb846110350c4e189816c865f27bc197471991721c62578c57d108d2bae4f288c112152b96207819508133b4c2048ed494c729b44768a62903b279418387b69037206c40e4ae3820620724b2cf411ece3d444b2884691b33b4c76a840f11b211f2313c6ad0c4d2b7e4608484830726b40c148338d6620ca556c10913b52a462fd85e90c2902be156826f10d202ba3e0c12d0216046c3968bc71035098e6da82631b6d19b608d87c10cda19ae5e7872c8ca319ac3288192846b0e6411a4797965a0e3c3cb47a38f46197c21e49eb824218c22e5c1150b95258e4b1870f0cce05aa4c1c68d0d1d21de33a8788907b1bd40ef87b987fe3aa234ac69507b90a2e1458b288b97145456d84b28b8f09bc32044018b8e20f214acaad1522260a147c9eb155a2a44200428793d62a44556828683bf27ac5488aad10ee0a3c3dc81df052a172c77648578b8e215a1afcaad15220d7a347c9eb0d1d08be5568a9110ee08ba2dbca91155a16da35dc9eb0d75100e4f5840284af2a4412b455b93d62a4455688770ab51a365488aad0d191a165488aad0d0915a65488aad0ad115e64f58aad152221dc2bc4671952219c22e1ca91155a170a456ca91155a22b21daca91155a0ed2141ca910505073e54881ce88632ab42184561955a2a442b0469d955a1a72005caad001636246cf46f393d62ab454888770de50d562e3835487bb171c1ee4ad993d63a8256bcaad1b0d2b4e5568d84959327ac75144479652111c59b845708812b1e28a85bd0c092b1613581ad02e10f9e5368a0511da0f9a214c4290e512b0e370811b0e250ec61d88b5d08812afe01c8034929b04542de84b2851711841f2427b955a27ac548827b0d1e1c4414548478b8e1a5c42348f78f021f42057cb1d021e2534057821682b728b40db883082b305640ad84828c8f045c3238bf711ed)))) (q (q (ReplayFast.packedGroup 6 0x10845f0456184ea1a646ad8b471b2e158448d8430893b0b1c24e8906963f3d9c423c691108d2c662ff89e89617069449b8742959329bc52c45a9965a16f424585a892ff3d747af87d70a0a236221ec4d708fe25fa0b2c4830c46059421e498b9292262a561c1030cbe2b0a127c569049d22b66d088ac806b063418180349507279423a49899656122425487c88fd3124c5a442af9caa2eb2043c00d055e023404341b99aca359c3f481b892bb219c2e8808f04de21a44c4416b963a09bc08a816a91b7076c3fd8214902b06bc0258434838b21bc56a81c48ffb36346d0842f163d1fae7a68814886309d434c8d5b168e184c2188b0b1b1a15a421786868a1b006400d801d0a1919265468649032513ce2be87eb16963d920b3c16705f62ca218bc5e9062d044e08984f309690e8e5968adb0745149e3c382bd0a4d15fe094857e82cf059c24486008847198c27143a38e4618121b9c3730ff90d864768422816b02d40ce4167965211741b08b2d16562b6c30087810746185444585fb0c0a076c0b385670592127c24e812917a21dcc3c38237055a02841ac805303190e8e30086e106c22cb40b389af12d60e8c1c08bd10f0e11742b382c9093e12742fa8a8b0bc2201602983588747220c40389b08703076c470437b8142226215ec35b05790d8624d8600867b2a0c4ae42bf83b6190212dc35b06c2096a133c91f1dba3d544ba8f671e822b220bec2bf06b60d620b3cb2b150a23044f28663121221a4370815504ce126c59486e103b20cf45958a8511822794331890910d218441bd8167100a0e040be4267965a2b6c594816704cd0cf637089e510d2198c5958a8511820cf40b38805030a236c3c08abd165218441d1497f812a08f21b5c47f06d628624a9c0a11785096e130825a857b0af41ab40c39682254c58c80c304c619924bec43b1aa51e564f28794867b25fc4be833c82c31b8443481611009041e0838855857e06520d1c855032502d605a81a2900b21a44024bd58bea2f9a550c1d515411c963958bd50e492f9e1648a3c9693063426b8aa0816302c45a44be393ca198c1be4be190d22f5a4d8c86913610ca65958a850ec62834194498f965a201c4c74bdf825224125eec265031a014c17a4bd7914e19020dcc1b903292f461ea8bcc979f012c1a8416782ce2caa4c9cb2d0ff6264a0b3c76b0c2e059c3d548e791ce2cb25e6c8690dc2193a5e5c3951ec52f260ca82ad00960d625e3c27705e91fae7a683950fd509960a78bc684c309941308194948b0474121496f84ee2262319c1dd0ef513f63198841168d12162f38a4488ab25bc7ae42098412115206ec1db09f9032606480dd03a505462418151090924d606f847e88d7178c23548998bd204a411b47e18bd22262319c67d168e1f8456942539106094a092c14d03ba0494319400f8bce003a293c52700960d8449a4bc7829a0632485c66314ea2a34485444388ba110a5e2ca0511d12f0e23f823c912f1fec4328bbe85af2bb43b388970d6e219c09582d7047d2efe3208bd50c312ef66df8258892f125c5954bbb83562d225a1cb4303192e864108ba0977329b44768a60976f197c399870a91bf1b9c46f4a238dc2288a5dacabd14ad179655e85e497633a3c35d45db8cca176c16d483d8ab620f25d7cb2d0916179c18b4bad964a39ac2e28afe94ff279432b837c8a6329fc29885a68f4723b43d14b9b964a39b41b18b6c8ca30b0c5cd45cb85ee194225ecadb0b950a0629b81150ba212f212ac28104a92dee20786f4918b076449c424f8d0e2dec12746798cf2278a0abc157118a109a2dbc1010b6d0a4676e829097571a241484105821204125bec86d1cf12ab65be8a148293052455643818b820e241c049539cda2c94730868b1cea39541b18b4086f7145456d89528513157c1bd426984d20a22544c5eb15112ea6356848491bf279432b88de8f2f1e5c5d983aa974b2ecc2d44719940e1c623d4c8670f512e8e0e78612974339e45cfce8f15ad2e761c78b9b88920ec25cac2e105cd0eae1c783aa971b19942bd437b96ce15c41bd8b289007223c24247799412200c3af8779051928d63f78a3496ff19ec448895896d33d0c7a88f690d2206fc1408255165e15d47b18f65072a2d2e79c86f6962339543454b0b9b1a36543408b6891ab23541514ad99d9a3b82345c57b16822b642e28e6d0d152b267a88b9487bb3d8c1ee4a33891616f41c949b58ff6228c53c42db9b1a15a4217866483cb079416d45d78fde2c421bdc9e5118229b42f28a5b0f0223d45a586ad06f516d62e0839286f70e4c44785c109090dd62eb85b50b55097650c837b06e9096e12e825b06b90b6e13b82da902f1d9c51988f1102e204a2c8c6e50b21235e7b388579eba23747af481590e6215c7aa83951ece1b7458543e5965211741f24651874a2052079c6e701e61942113c2271651003e009800f11ad0eee1dd8b28918721a44da487791862ca2352c8ef0dbe21da142c6a50509086e10d82848d4f1a94353435584361a9a140c355050109a61aa82688d772b2435d4b5995923ae256bcac91d6d08b61168ad6838f071c56b42599bb60962569cd7115a52d3e5bf8b20969b2d3c5904b0396ae2c82049c09316512b7e5818b20958b2b7c59345d98bb22cb220ac4151659288e5ac8b208e3325a438c49b9958a) (q (ReplayFast.packedGroup 6 0x3aac5938bad0d163acc76686ef0d9e3b8c3688985123e0c247aa8ed3079e1b7476e808f12ea2d7c4b2403587aa1a941a388f0804f2ca44b58979135e25dc01a8027012e02ac0c980af012a0f5459086ed109a097c55780cb07aa2c840c986ed16e2097c0ed884d04de2c9c2248f6f16962c9c2658a05061222cc15882a5154626a453640cb964a27e433a8b050dfa1c9a04ac097015e25dc4bc80ab0f1225ac4d78b2103262ca432b8b051ede051c592856717222d2c1778b270892025414e8309116502567b78147164a159c5c88b4b0336135c04a819b164e02340c681231476278a04ac0951ede00844e880ca812b11fc0ca814905a202545ee40cd9daa103c0f840cb943a016c4f140c19652183c2318440815f2c744bb897912d62c9c055819303363dbc29f8b25130e148430040ab92ee25ac4d78bf512f2009c05580f5012e28145948b2708923dbc590846f101a2c745e58bbf0e961d9429e826f139e1d6c266816f0b420a9414e807d032a11fc0ec84d7011e106c107861f0072277c08b816d082627840d8812b0aca183c0ce8029044902ae3708b20812f025c5908887101a23c204bc97712f2150c0c940858236065c35f872a8107051c58e40498dbe278c38b81f2804f2c844bb896b164e2cac1558f6f0a6a2ca422489af0dc201242e885210a4a0f2c112808d0926066c0138337068e11bc0b58640806b2ca47b782ef135e25ac593844907622c84290861117ea012450280350ff62b7430f4049964e3dbc5958589022e0454186403d963a21a43318624806b2ca47b782ef135e25ac59384490762148401a8b291ede0bbc4d7896b164e11241d885290f1200f40fa820703d603642fc8655128100f65948461140a04141378b291ede0bbc4d7896b164e11245908a790c9e221a01ac0351652075401e896b135e2ca45938449053a1d441ed88b2807b17fc2308940806b25e44bb8b291ede0bbc4d7896b164e11241d88b210a521444290860b0c1e1e2401a8f6f164214a428c85110a42182c30782ef164e11242168133017a00f412e80490aa606d423785ff163a0a743a88931007622cc068847e8093091c1248b2506a2012402d81b50326278a01ec42d1ede14a428c860b0c1e0bbc01e842d1ede14a428c8521011e2d4c10b80851ede19541f3403d8992086401e8f6f0caa0f9a01ecb25007a2c947b7808317ce17fa01ec03d04e60334057403d964a090406080cb012e0d441ae80ab055900d64a08465164a27a4069825d0aa63dbc1778b27089206d4083886914de1d8c01a803d0d46189201acf6f05de11244988034820f091c1248b27163a1a8c199816d054a23f408340d381a6041a351cb27007200ec0c6847f053a1d4406888b28aa7064c083805b13c5041e7b783e7178d02be1ae8350815702ac0034085817a3dbc1778b25010a041c592813316420f54066864f015e0d42083c2410196154c286834d020e17fa042cb250106021415680488cab09dc5e380cb05a117e62fc8f6e81b32ca47b782ef135e25ac593844907621e2406c8b2901a6250406580cd05a1036606c8f6f0a5210b41f38f6f05de154c4ed85fe81b311844a040d381b2034c168410584de25e44bb8b291ede0bbc4d7896b164e11241d88b210a521464290878917ea19545908f6f164e11245ae8465095e04140da880d139e0f2c14e818d009a2f1a082cb25095e09dc5908b271ede064c25688a7033627ac082818d053a0f2c0fb85f88cab25043c883470caa016c4f14655978e3dba2fcc277178e034c16841058bf2041402d8b1d0caa0462299c2fb16490f46590880702661a8a0d0c193151a14cc32b881902361c2a045c2b1121d016602d811b032e1ca40f981b707aa024451d81a10116016449f80c907a12cce5998b208f132c8440388f111050f0e37387890cae0f0a195cb2b09121e9c19549cd964e3dbc4e689cf032a106c0d886458c1619124e6cb271ede156450289cf139a0f3a5f4c08f04252f06047820e85770a6c15d48cb9782243a0b9c743032a05cc0d0441b964e172420d88ca93c723d44f14be7853a0be2511ca2316412f6e0ec827097972c844338a7d177d00ce0d2803303392dc627b8bdb04bd2ae65b8819e94f304cc21f4a45811e0ff41e7498f931e2cb203fcb250ada015403f8a129377281455c44fd89fa26ea4c7c98f17f2217a328c65116510886592845d0441285e0478214939f14542e0861e939729b452c49c196421b8453c49199382137a469c9cb139e2ce2416c611165115d617a81a5006620222a9cb250aba0b141a6429985320aea239c6f70aa50dfe5978705179615d2027cedf12e9012650b83510092013c0ca82b703190dde1238a44814f24641e580df032a006403980a680b30164239425d848e092412e837706fe06521b2c365143115560a3855f105a15543a18195023e234a5e1c12904ee090a5c8c1ab023a069223bc1ab035e1d0c16084769697051c2b38814895709ac10b4317965604542554181862e2cb20bfc18102fe0d3203fcb91069d01be03f806f07dd24665938919079913f634c8d531ab613f23e7cd95112a36bc3e749eb84de076c320433582660cd2033c19508fe27aa032c06500ce0cd2582c4ad16092d2622e8a39859228e258bcb17165502d602d867b016911de33f8476923706bc018816c8843) (ReplayFast.packedGroup 6 0x8e62eb8b20844b0dd459642198b6a2cb2107c53d13a5081e59683e10b4d07ee596861f17ea18120facb71164107c65658b2c839b125455041c392b62c820dbc875067906ce5df8b20835b28cc59641758942172a0b9c96d0b2105c64b686ae819b0334769416f96ca119a00ec01d003206e20b4cb210ff6219c5df415f87aa220c11b415d964e0a941fc88b282831c341378962827f15c42fa830a82130c241f84069940a272a01bc357006e0d32031c06300d20852083c169163903a60dd84508193032459240e395aa2922064c5e105920d5a062cae715d22ce2060c57114bd02b60d2803314d1022e592831b16a20d5a03bc5fb025228fa02cca9d11a101263bb875f0f6901165908887068e23c201acf631f362bc2002c00512ee2c844438b2111e20d1c2a1402791120022002c9791ede2c840228147000a2aec0f78f6f1146278c3a580ac800b2c8400287fb10ce2efa002cf6f006a01145a5814712f225dc590856716520bec013896b164e26bc370800504f203643a5826f03b620341a384cb151a066c32b89e30d4a016c21a808b14ee29b459581150ba2032c08c8aa3042e124c06481fa800b2c840228f6f028e25dc002834713c6016c17a4005808a3dbc01a8567028e2e4459086e1000a2ca417d896b164e2fd42e389cf018201dc4b5804516523dbc59380c117ea2c844e786e112f225dc2e380350ace051c5c88b4b05f626bc024896b164e2fd459089cf008a1b842e38f6f006a159c0a38b91000a045c05781730232016409489be80930124071805b13c60cdc4f081b5025606940a0819500fa023c26b8309079a031408340e39ede159c09489be80ef2cac08a8537019602bc0b9811902e20efc18b84b10fd2142407180db00a601dc23183588117159c17d8b2701162c9c26585c90496132403e8217011a032420b8109031a22cc09f89ef1219022e03b808b0c160572045c2fb164e06c403b845907be03a41b6808a82bb14ec455408b811622ca0a0cf6f02820a6c17c414189ae063404684c900ee17cc2b1413f86d20adc0e94119811a075c10840c192d62c9c5fa8b21008a3dbc01a8567028e2e445a58b2905f626bc060813f011e02340ca8059023104fe59389cf0dc2171c1e583cf01be11fc1078b27139e0f3c7b7814717220f2c06f8195082604a40d2815d139904667b78129137d01665908f6f006a25ac59389af00b6014c4f18337036a063414d82f88093159c0cd805313c204ac4df400592ee2c84002834710d22efa002c13f004e00d4022897912ee2c844b589af1ede051c2b388f50cb61bb408c805b086a06ac0af81630f06194c07a8a7516962ca417d8b27112e21a45e6838103421c6c38f872100922a8c4f78091000a274402c83b2827f3dbc01a8045028e2c842b3896b164e050447a865b0dda046402d84350366058c44b865b14ea21a45e687ab00921dac048813e828325dc590834710d22efa09fc0cb16550116590804502472c7453a86630779041e15d87f110022f52022cb1d12f225dc59088691ede01142948107101a2efa083c86901b23dbc0c989e300b60bd2022c027163a29d44bc8977164221a45948f6f006a0bec4d786e108de068422e8a9e806b2c84592802712ee25ac4d78bf512f21e2401a8045163a219453a8107163a198a083c6250ec22c12056c05b05e901b63f284e2808b1fec592812911da2ca47b78147008a157c03687fb07aa23c2036c06d1ede051c17a805b0abe04a459380ad0a2a28142c2861f0b1a163c1898b0a815b2cac50089e303dd01b60568a0514da2b7430f88c7105a126c3f985b103c62c2c039806d0f7206dc1e783cd13de0ac409d878f0c5102b65948b27035e3dbc59585370356122405681ad0bea12242af8b2709ce01cc03683a9020a183c3dc841d04a101de2258445036101b603b806d047101ce04080730471041622584450f4d025615484ba808b3dbc0a387fb0252157c0d283d511e100d64bb8b250252009c4768b2912d62c9c7b7803513de01140a38095140a29b4531857107860d1c082896b164e2fd44bb8b29004e00d45928045012a28144f78a6d11da298c1e1834715262a640e28f6f028e11142258bbf17a6218c3a582f5020e070c56781b10c3e231c307849b1189041e02d833116720d844f886fd0c6e265431c41058696069204ac445089604a47b78b2b0ba214dc04a81af149e15644c483bf08fe257446d8bbe812b3dbc59581150a6e17440a3855f091207340d287c909da1d5a022c9ef11da2c7453a88690cc62064579813f032e0554370403592ee2c9401a8b1d10d22efc3c18346806b00d459286a504de25dc1a38bbe806b3dbc4b58b27006a174408a80af022a14dc0a381290abe011406880aa806b3dbc4b58b27135e00d47cd882d0b82076424d87f2806b2cac4bb8027164a281453185710f1204a47b7814712d626bc5fa8035034a06cc0ce805b00662e447a68a6d1d5639ac2e28e551b42363434e842f0d42354c3ea822d1b3236b46e186a70d72100c7748b271976278c13a8337068e13f44e7893b04b2208473c8e8f15ae372c5878e5f012a1ff44a5876310d2198c3d540d987aa2132069c247035618c2068c247028101160d7804502e9032e08a85d113aa28ba057c249178102ae244819509520aa41404097905a17a446240959e72))) (q (ReplayFast.packedGroup 6 0x167c1ea88991562182430685e708ae0f8c26f8557143100ae23b85e502520dec2f3857109ce24dc0cf84c9005606321edc6e1164104ae59289730bc625ac5948b2508ba1d3c0da80f5135e25ac56085ad164205a42f38b29164a117416483e90b3e16642c5882d171e179413785710a1613a448c812b0cfe0f6c01b8b0904211d3e300848b09362cac55a8b670bb5178e300848b093618e459545db805e0eea2b4c7470e9d09fe2b4827e8b5b16b459086e08b5b2c7456088e082ab2c740aa81230b5a065a043c39113d1004e009808686ff2204599427f8bb622b2128c27f0bc6183412841bf96563cec7a087ed0d2206fc1bf825488e711cc597415d964e0e140ae40578ada04a402b827700aa2ae23a8c2770f7907c6596896b15f207c2285c5e70a151cae1cc83048e532c84370885082ab198c0aa4721973623245a040bb84920ff405d41578cc2055a31fc49d0c7d060659685bd091607640c0471f8b8220b424d85b288d709e4235405780aa15b402b471b837e09a238cc56d04390b161628a0a8c8b2c840b34627965a16f45d7429f9656005414f44b39656078459e829f853e12ca2e7c80b0c4d10e60528724882f2c9c046843886030c0458c83028823105c20881b08897173c136844b0c8914b617786110a591c4e16589068e1f263441a470d90521c3a385cb21101a16fa37fc55f01b51be6099825e8ddb15c42af8b448dd72cb44b589928dbf2ae40ce46cf85fe272a35fcb2d03b2177a292c91f0a491ad63ac847f06cf0d9c1b2421d964a117410e463b941e07bc5088af68a5f051c47b8537140a2caa25ecb270a5e18ec15884bc8d63150c02246af940a1502310cb2508ca1882354c7cf16c110ce53688b708651a8e39b89f50e551a86592845d05ad1a1e4068b208d0b0064010807c8ae7198c434879515062a32235c57308d51936431886f167118ce59589e511821dc45db8661032d03a607480cc81b716c44e480db0991148e2918ed28b5f128c31942b98b7a122c32642978d521ad43888e7881bf0ae414b80df0b5d184e13a86128cd31b1c4fc872e8cb718243068b368cab0e644ff4653860e233c3ff40578252015a299c98b1292197c29946479ab62d1a2dacdcb16c106962da8b2a81fb1e0424d8a58809303d407c80fd101a0122019c03310120692120cb210482191c54e86eb16dd18fe0a4818c8b5b198c4cc44db9642220c321400f8ada003a1f6c5ad09b60fb2211cdad1b850d3653a8422805f2c9416485e700d600ba040cb251cd617145b6407180e202041f7402f89461d1c0178029069918e65468ab482130e1408442bd88ba0af231bcd8d085e170a314c0ff0c5118c635b87128c5f016c17f82c908ba15b4496834c8c5721bc452462982022b8a218cd53163a34fc21841f3823607ca2bac2fb0ae90e065378a5e856729bc52f42098e4e1cac052815e81cf039c1598209070118961c28399073a22a4593462381ca2f2214ec29d06d90b5616a8b2c899304a401987e1113201c426441f390ce07ca310cb25058a284a2b0c5611639187e37f86f90921183e5ca8b2c8c0b195c5754217927a02b410b42ad964a0ab42b68bcf0925154e35985528bf72a3452c45f9951a01a22ebc73713e61ca22e5c05b0ae21f0c0ce45b58c462f6431545a78d0a10bc343407389c601cc3a144bb89762cb2291c8d31da910c63ea8430884b117429140c7815a1d62017c0c7005e0632088cb1d0a8e2c740888749061200ec31741f38d6207ca018c1af0c5e00c421245918b760c122c7c9790f25161650881ef066e1e4a2a4c2ab0a9115d622e88768ac72c9c1c2878c8ac3198c31245538e62271431f43d788ba0f5c5924161963a198c5f188bb02c114fe32b8996824f11d40f7410d821a049a29ac98512ea0a4c3f5445b88b62c82299cbe51219149e36e8b688a4b3d5436c8b1e8a3304a42af849d013609942ba45138bea2282026c14f009a2f1a284c4a9145a2a1a129c9f904a50c162f3830489fb2c844338a7d0c81139e163813e89c706945a881a68977281425d445188a2000c06644cd97ae2c82264c0ad023e06521d1cb2d12d60e8a25dcadd03f512c659482fb07c9125659685bb09160602249c669032908de59a823688cf25d41ff8edc8177026c05d445391f21c62222cb2d174a144a04acb2b09162cac0ca84a9012910f645d8914886f27945748a8110de188220ec1ef0f8d106e3fd88670eb9104e0f7867513c5103e2fa8a8a87c32cb424d861104690f7e595853708f10f6e07e80f9022e04544f08b2a876b183c1da43bf8abe214a1dec8cb12250ed622f82508767051c3e842218a6608821afc5d117d10a561af829516390eae37086b313ca1cc41d4c66310d21c4a116c22d1aca071c4578d3f1a7a2dd46b34381964e279c22942d78a4e2c920b2c7f705ad04ee09d816486eb005421e424f849e10c20b0c16116390db61118b4286d3076445840978936025a1a5c3b50ac10cf60808ac28187030c592433397c22c8218dc437165103ce07b80f280ef2be403b43178ff6207a185ca45164d021e0f0808685a3246c58e416b90d205aa0e2c9ed03890af615e8b248577225c590411382262caa15bcbcd16410496251812485531ea459042a587562cb214dc79716590a065ce8b2884e726d45904259910628d2120ca251641) (q (ReplayFast.packedGroup 6 0x7645d185df1995186e0b481ad1651027e05e809e81333d747af84550fae215c2f88a43148220941fe866f07ae026430d4015802a1fca429cb2d07320e5c59e862690131eec404484f9cd62c945be87be8dbb1b447358a8f1d563d345928ebf0f7e397c7658e751dc214d44c287df123e2d047aa87c301fe1b740ad8b1e8cab026c1fe88e28b9f11742b682c90b9d0e761cc839d0e790e8605185f507420b1c32a47219cc239d439048018b8a260a097c2c109e21382011c02300421ea207fc0ff02022852096c12d025e28523e1c01900361ea23dfcb9f0b8907c639181f089772cb43fd84ba8e33287c0dc47179caa2c442bd86a88d131a244ba4137964e3aac1ff8aa4826b04dc09a8908851b1d9c14644c38abe126c26146ed8f86297a0bdc17b1b5114b63098960840f1e0450282068987051c296416f898605ba1d4c56d07510b8655f82e08c631c6459245cf902a04222bacb990a4915c62ba8b28875317ac0d5843483e704b40f941a39b4220020bdc5a710822582098c9610d3902e602d83d50f7e214c0ed87fb026202e417a814f16522cb424d86110c1d04c642987fb165a213c3fc87f703b61efc1ea805b02521c5c2e78a8d1652068c59386b713ca18c41d48131163a29f420886df116a2cac2b88baf14ae05ec5c141a382522cb41c784951656068c592884d1095068e25681a30dda1b7a03dc07b164d217e37386e509e901ee224807a8ca323b455a4015802e0054430865090b32d0435445bb94ea296a208ca6d09ea29620d1cb1d14de1dbc2d28a31140e068a1e9ce5f0e2101ee59382ab0b760f4c03d841090032584400485390ce2e3a428cb2507b717d41ed484d825215b436f484b963a1dbc18647118d061c42318c9e50c6101d66e585248087010c03a48098dae2022236c88306250f4e59382ab0b760f4a03fcb25059211b403f4847964e0aac2dd83ca906b2d5459647e591d61f92414c7810a1e29dc2a0482194ee14dc52c481f8a3600ac56648199b4210bc59f445188a23d02405cb9f10961aea404c925108d20066d48525885e29aa200cf4d0d0a100476583ff0d963b8436889850a491ffe6c6872c8ffb1c84588430986120e141fa463190ce18c23f9cb2d167a0a6a258cb290c2212c22a7c3030f710aa659087fb0551027e04f854e8fdb05740ca452790e63d5429344e589c22ecc27247eb8cf2216a3f4c55f147905f62b6805508ca05f23f2c8b70e391f464f28ac48f7b2c7429b889c8a7b2c740a3853d0eb51ed67ae8a411ebd14b629e852c8d133afc34447ab8bce28e23d4ca2112a91e9e596897710bd1e5e5d8834f0d311d9637087648f271b844318b8485af2c9422e856d043a066416b46cf8d9e2ca21f5c2c90bea11b41f54791848e275a3c7c249142d1c465cf86bb069f1c4473a41d383a62e5c1a7478d95922caa3c4cb2712e62ea23bbc5f507b51dd62b88a9d04ee04a402386de866707bc3ba40f981f203ec40783328c432c9400b80150c6a18823b0c869163a14dc0b5475f9256248c48947598146177c5bc88588e9f076c1ea825e84eb09d45a38ad313ee184a200cea9164e3d34200441188221d0a3a6c3d50fc10e0630883808e5b2e642178a6a88a325d42288edc8dff332c42d86708d9f11741728b06884b1f044208678857b2c9417282bc835706bc0d5842487431d344b7436f8bce0b241d0436b965a179c20a436586ca0dbc23f436586ca0daa25cc67d112901d6593838510d61e3403a8194896b12e45c384b48d3b36842178da91779073e0e78b4715a627dc5d145ad8b4e25843ea8d3c8a271a7428944e7801619f434f88950b59095e27382568d773a4456b46a99d222d6234cce910d751a167478b58852f21b414b468390da39ea340c821052d19fe6e08b0e845b08b46cd41c7838e366233ec1c71b35002e0e3800a852b0a543404679852a1a0a2d3c2951b2d09d613a867c8ad309d434c41cf839e19f214ec01505390d2e1a585a68a33028428c449389262c92238c0150ad100c60188b1c86eb00641ba424f8696093a128c47104a1196617d86ce8bcb007c34242b985722cb2086c1d5021916461c485908b9f0e6459442b3940a0aca1b4c48b06d103ce07a80f2810f02f404344e992e6173a06bc3d5014a035c396429f80220a7a024ca0d00910e2e47786788437354c11681e90716372c10d8b6109d21b12289c69f0a25178e47687748b5b2d8410d45138d52086a274cd9b112911de47d847689cf073c34c44c9940a169223bc6750cb1108e24d83b287c73684217842287b704a44de438b8016366c34f419b964204ae4418a228107059c04140db8292144a015cac112e22c84015898101b60f5412f40db805621c40cd812b12e612b44b88ac1169e078c06d874d093a139c5da40db805621c40cd897112e62b045a7838b03c604ac25685e70b5a0dec44c8519176a15c42738b6301b5078e2d1837b0e8d00ae0958abd0056122c24d8b2b0a8229b2015c3db164204ac2d68abd158200ac53b854116e614dc59583e703c60f5412f41e384be220c0ec86fe805700ac1ed81b51642179c2d68ac116520f8c1d9830303c604a4050815f04bd0f8e09588ed135e2ad41b48b2a80570f6c0da8b2112d6179c2d68ac1135e167c416825f0e160f544418899013600ac1ed8b2916422b0412f88830252) (ReplayFast.packedGroup 6 0x1aa609586a882272cac2e88113078e1e42354c6d90e0e1aa22a8ce551cbe15421c8c4490721210e23285ff080d15462a88b108e0b1bd438286530069154642d827e88e73d8c239410b955a042c2a84327864e2cb2420cb9f1016008c3e1826314d514ee65d8ccb0a751bfe05183088a4f32ec37f4287850e149a3aacb2b0ba21d52199cbb10f2e0d8c42440fb808a03ec19946dd8dde1b7241bc8ed0a5920c629688fb1699204e11a84a309420c6a3d7ca9d07161eba404c7d71ecd1dc675f81e91d662614763825715521f5c3d0847d0a6a25ec12a8f410ee120062178bbc83e32b6c0f84761872e294c3b045eb8bee17ac28d45d5941e2954451892f0ba91fce00180848d2f1bd43f4443d9e821a5a183c307087a065a3f5c5c10bd20e3c55b435f84920d7a3f4cf4309e51f1647687c48fcf23045428be2802b2ca45968015050117561a385d4806b3d9c01a45498caa3d345bb453b90b609ea279cf4d0db63d447b4854904aa13cc29d47df9e86194c7a687a116d11f662178da11b1a32ec33287ea875b1b842df438782920c062fa8b29070a11840518301080e0ec42ff82c712660eb41c346978ca6195632a86968fa314942ba883705291ed67358b2510011e867a686da882f0e3c1b44391964e0e4420b422d845a22523c9cf671e823d4401a466f9ea209547b4866e806b186c01a457d809e3d047a88f690a92095429d857d1ec619a45bd8b5e8db33afc1ff86d88e332df438c46958d962d0436886d71d66169c56c86948db31b2436c469584aa261434a46e78b4e1b9a09ec83102791b76365897b0da23d0436d8f511ed21b723c6c61b1e8214d432986e28e372b6414883dd95523d9c34886cb12f61b447a086551ea20f72239c57d08e61c6a323c64704e91dc67a8829d1ed21a423b7cf6f0d211db642d84248eb33ce43e9473b8f02122c3c642dd8abe0b7452345b1825217a42d8893715651a1634285c48e332ec42e244519e9a3d9c7b48f5d1ebe1f5c7a8850508a11b6636886d88c330f5430c47158ada20fa133c6cb1d661b4456c86ef0dae261413346f787fe1a7e3658ad904fa1a7a34bc5a70d2d1b9e33782548c8f210432346e5853a095236ec5350db9095e2f98ec70da2185c37241cf839e210412b46e58dae261458646dd8dba09a234acaa90d291b8e7b382550dbb1a4414e46d98f5a1a7a366ce6b164a1ae42e246a98be63b1c36885cf0d3f1b5c4c285a715521a5e12a86959ece19be348853a851f15e476f828e8bfb3b742fe46698dee3d9232ac8730db1194e4398f568c37247c36c46179d9a3b8a2f9cecb0d99173e7658ee28017002c34f45a79f361b8a2a4cf9b0d2d14ee7cd86948a6b3e7437145199f3a1a5a14ecf9d0d29005e00b829c88e32d6c28c43b58ff20ed21d0c5f307410e7e2a48b2686cf1f44593436586ce0d9207cc0f9164105f6172817c86eb0e7c238400d801a0dd2278c6e70fcd12d625a8b2a891f1e4c590437f86fe2c8214ac4e30529112e29d844a821b123c08640f391f603ca271c2750b4d0d361a68b1c87db220c37083ec8767228c39d401585e20052181c53706060eca12bc257168d11b61ea846c891b100c36544558fe22d7a162c4a105890bd672a82f4889b016c36f41bd88aa1ed40de848c83cb04a40f244018e8e0b140c64009910a00221f6c66f0e6619a21dac6e50f410ea6029884c818f0fb406343a184f20ed21a7c4890bea0b0427887e8867b39545928e6b0b8a2e8217ace5f010107ce27d84050de906ee02d867b05e9039637080e50ff6219c32041ab8bea2c9411082c908ba014c54541a584ee1d62072cb2907c2039207fc8bf0705039656f8169165a03fc164856d07b618040948781094213940728b2b14de1dbc0b48b2d0bce03fc164884b16022c9c1c486550dc207cc46e81a5117a2ca422e81ab15122e2a0d5c5eb03560e24164812909b2173c1d4884309c606ec02d80a507aa2682120c7d914561c620f9c6e1021607ca072c169165a17ac58e80ff165211741cc8601001e15b4164812910562d242508a89151613945c5805301ca1d0c56f843483d33afc0f4423196521134304844080e3026c038823c8437281c23d41e98e2a04ac76541799d7e1b343648ecb07fe3aa41e9412b8d0a0d3c35440ff82d22cb4592881101fe11dc37084fd025605a40c0412b9656281c2d240ff8c363ce45958d3f115e372c7358b2502d23e745968f6f1d7e03fc5938eab07fe05e472a85c511da14b46a981e904361ae420186c9025612e43f98b611dd21b720bcc0ff164e0ffc7558b291a7e22bc58e87d51b9639ac0b48f9d165a3dbc75f8adf0256216c6a981e90436368425c83a10fe62d846658297109e100c76586c91dc232ec2bb87210fbe3ba429a40ff90ce186c5958b250d6e2bb40bc8d3f197609d430d8b2b16522c743ea8dcb02d22cb47358b251f3a3dbc56f812b10b609046a9821b1b420e845b087f319960a5c5be85771cc21e5c77480fe82f323b453689e51182237c48989430dc21dc43198653140e1db453e861702f2204a07fcebf1cc239d439086a91d961b3479c871504fa1b8435b8f4d10ce2cac07f840113ca0cf411885f08fe72c743ea8d3f0fe50e8655f83a08a5b2a745a240ff9e722cac3e180ff02b62022120c8af04ea19f444a84a70482354c29647f38346))))) (q (q (q (ReplayFast.packedGroup 6 0x2cac0018b2d0b7a122c2f385ab165103ee2d782e081ab2f442448470819732ec6658527084902a62178da11b1a0a0c33c8b8d03710206385859b0b7d01862b283a080b31b84434853880831f0c1308370800709b459086a50dc2009400180591dd223b45958b2910b63cec65d8755072e3aa40308f6f008234fc6e580fb1aa6032c0a28b8b0cfe020409485f509ae028401d815f0151032e1368b210d4a0094001806111da016402080fb1aa6372c69f8f6f0eaa3aa43708ee91656151c08a885b1e7632ec39f8081100e11a45ab8a0f02d625c41908ac7149502a65558744810315a46c681c704ea1f3c5b085130faa365430987ff052e100c1ca8f4d1b42069440c842f01a20f6c6658e6115ca213c3da808104cd0106331886915060102030c6a500b22cac2a381151652051c2af8489064a0a9c030873f032a07840a386e1068e2d5c301810d0bea00343b0406183c2050a02cc755164d010e2a381150e7e2c9c15585d1073e226c2d083f707f60444283867f0151000e1368b29004a2c74590830d0246230c08b8bd10dc21e4409488ed14ea20bc3318b2b0bea15fc0978afd0006010c5958b270ba201641cf85d306920f643c0813e80bf2c9c155839080b32cac2448588808727941d58306808318ec4768844807f36346d0842f0ed900c622482c3087d00965958025035a2ca2012cb2b072a39541368f3b197615a46c686d9038e2c840218ee9085e049c3ea88ed0d4a05846d083e30d4e00947b781051a7e09d46ca869d1b521a0401f8dcb01f629ac6a98e5f0c261a0c3cb88190d16010472a81611b42363465d826d1642010c01281051a7e09d46ca8da9085e372c5358e5f0ad2071c1f1869d0d06049c3ea8b2b0d4a23b407d8d530c26206438b868b0db21a9c3408797007e00c453b8f6f1dd21b841ca8f3b0b9a23541a38f4d0b8e1a7c0658706808305e40f481a50da2261429d8689087900fe1368b291656049c0188a6714e229dc72a8cbb0ad2363436c81c702c20f8c3538b21008600940828d3f04ea365434e86811b4236a47b786a511da1f54094842f1dd20e5479d85bd091600ac2f481d917b61b046e580fb09da29ac6a98e5f0c261a0c3cb88190d161c5c02086a5165604544f286e111aa0d1c47885c7091e223406582110b0600fa020cebf03d2069439589850a7618243068eb5080a3b1c7a683dc807f024425e40319b962cac1ca826d024e23b459080251e9a3cec0218ee902c236846c68cbb020a34fc13a8d951b5210bc3ea839b1aa6184c3e0894d1caa15a436c81c707c61a9c34e86811cbe1a0c3cb803102f21b4436b83db1cd606946658ebf1ede216c2e288190d1607a44c2853b15521a2441e81be80631a9437088d5068e150420986ad0b0900960b08b2104da2ca459581270d4a045409480430dc212242af8865028e058c0f08347008a01640a18a4d0a361d2c2e385f70062067411b8107007e009406a804100c20f6c02f405984da2c845948b2b024e1a94021848903c201141a381631caa32ec2b48d8d0db2071c0b083e30d4e372c5b08681085e36842b18d951b5229ac72f86830f2e0454370814710ca05043ea8ee910b60e5479d87a3020207245958147091204544f286e10ba2156452780cb00b20ac41be86670c5a06bc4f5811283933aa40e489e50cc60c3c0a141c99a7e085c35289e50dc225ac46a834711e2171c24781b3111a041c437866706c22b440e442179d7e05e40d286d119962a5c40c868b03d226143018b8904de1a2437487bd1e821eec38241e18e260a8a0e4caef0c0d058e244810d105a0da41d3830282c32c8417e40cb9656293c1e380ca824f09b45908043163a29d40b04043965609b40938b271642010c0e48ee902c634fc7b786a511da1f54755885b1e7632ec07d8d531b1a09d46ca8569038e1f3c34e8e551b4236a421786130f8225341e98f4d0db21a9c3408403072a0ffc0d283db19960bd42e18eb3055e1bbc38d41c99106201c47841638d4a23b407c841c80872c841368b291656049c08a8b270ba212242af81470a6e112c3e483df0ab201644dc83a10656115c0214059828e157c370805917a20efc094879102c6085a093cb2104da2c743c188ed03922c7459088c316561b843c88bd104da122402c8126839303e420e412788e215fa02cc8870baa0162092c56b04a104164f2866310d2174c09388ed0b7629d41e14051891216f4092882d07320c140f0830280872cac2768b270ba226e408281c90656010c2278051090d1db63b6866490971b84425486594ee14dc0b0484b91061af23edc80d0c81050e3708783068e2382096c5691b1a071c69e82750f9e2ef442d8294821b050c086410b9b1a32ec13a8d951b52395459280c3168219e4096810a85fb220c599426d96560f6c59241eb964a15b402982fd043902a613681eb0eae02a233fcb21100e220c12f4563997615a413a864712fa34fa2adcd8d1a7a0a542178a6a889f2c9c1c285d10616158c0ca4155963a21a43708bb702a90f363708a750f8e113c47a834708b506e66c68b410ffa008c0dc8818818739b433f87db0185023e59385d1011e0ff41c283cc851f0a3c2ad8ea907fe17f2424c869038520066c68b9910011e460ed845a8b37203c2cd46d9838e002a089cb2b0ba20d7c089889e8283279435987310281) (q (ReplayFast.packedGroup 6 0x3347748e550042012447688f311ea04bc306860916421b840a8814b1d5617346c680570222372c3ea8d530a4e1cb472f8e6d197615a40e386470f9e20045478e75168204ac56c8985035a3ce436c83550d020ccc09d86d113ca332c42d842f0c223dbc0808b031b423d3455486db0a6a095414e86911ece11447ae8f5f0fae1bcc521811b079234fa0abc7d70dc2056c5af846d020505462e08e811d06008c3e1890306ca2404335414b9b1a015c0888dcb0faa354c293872d197615a40e386470f9e20041e98e6d1cbe39d436c83550d022a3c1998b210dc204045a08eb30286220c4af825e828706b479c813b0da21f5473686111ede372c40c8aff0dde185c4c28f4d1552114436d832e82770ffc36540d3821e034a09ac6cb12f61b443c6412f819a012408080210c222d9c47a88f3008a2c843708129068e16642f4825f16061d2c23687e1109a012c2d840fd85921bfa066c0490c2204045368a58809304045908b2914da17a40668b27118227940248b2511da072c4a28943128e0e641b485170efe04ec0ab86b300560e0c1f089d914c21b843198a990c9901260668b2713ca040446085e914da2ca40a580cd164e279408088c11652050c080802116422ca4066804901fa04bc1cc8134825f2c840108b29020203340248399025d052e1cc845d05920da428b877f10562a243308b1702961e8c0a888f311ea05843c48193036a05620b0c2d50e8e07aa0acc1eb080105464f288c114da1e6c2a283bc829720cc59341438f02049c44784b71751050658186be826b0c6417380bd017e1d1a07ecb2907322c843708135110e16dc07e88f50042033459385e902022ca402482b913ca23045368517012e198458b8183032e0b7c1698185070605643818642826b03f447a88f316421b842f4810100422ca4066804905722c9c4f288c114da16bc0a0849b05d2223c25b83a7074a054409a4141819a3aa472a8cbb0ad2363436c81c70042044425386a71996216c6a986710faa200434084031b9615d41e980fd11da39b472f8e7511ea23cc5908101165201241cc8f6f0faa2c9c77485e905723ce42e689e511823aa45368e550a2e025c3308a1516823acc56c898516063d3440c8aa915fe1b7209ac74b17b903f60108b21019a04045948049073204ba024cb2713ca230450281c502822b6c01586ad084e270c08c805701fa23cc47a8a8d068e259c02488f115ea060c43d865f041a244207ec659164e23045368157139603f41b48821029620e208ccb27005627944608adb084e26b40a08091140a29b4370811911e623d41a389670b8e266c4d287cd0cc2060c08d81350e4904663708b27005627944608adb02821ab45028a6d15d6055c32b870309161f6c32482cb141503362f4810114da2ca41c7829b0e3e03343578b24819b17a459488c5053604041c7871f16ce081c5368189023239546c6802102022ca42f48207071e1c7c590829b118a1284251866d022232ec2b481c7094e058434e816b11da39b454788ff1d0623047558b9f0db21a9c340840311ea23cc1a38da11b523ba43708ccb1ede105c79c842f0faa04a46e583cd008a29ac69f8d53028614ec75986ef0c2e26143a5851f109a0c4c0258b5f019a3d341ee41199caa36340108101165217a4103838f0e3e2c8414d88c50942128c3368111197615a40e384a702c21a740b588ed1cda2a3c47a88f3068e1b6435386811b4236a477486e1199617042178a6d0faa372c1e6804514d634fc6a98e5f0666050c29d812b1d6a067428b89a90e96171c08c884d00a61faa0cec12905360d1c1c785e90e3e3dbc20b8f391d561bbc30b89850e96147c4268313009603345af8f4d07b9062622e8a5911da176a0b5c101165217a4103838f0e3e29b452c4163842a0f3c49a83ca82c317a4103838f0e3e29b452c88f311ea2d5a0a9cb27038a05044038adb0de2207c4a8833e825f2c9c4608a6d0b52111428a8661025e2c5a04bcb27138a025a0a2c47b0f8e1a3c22d41439b1a32ec2a84141964e00ac1b3413f9d663b1c30b829105261ba42fe8286825f2c9c4f288c114da1e6c48982df0312245c1c1412793ca281c504819302472a3429f41178d7a2072081c103026a054a088c85b199632ec6ca81ce81f334fc2718d8d0fa210c2010c101163a008407c8b2110d20c34594834d0ec618442b98b270b82044430886090c1a21a4542884909ee0f541c985e90f021cec28f83810b4a134c54687b1164a06a441a81290fc2014c0cf831306ca074c0e088548223086c45340f981f204cc0808b1d02222c9c1dd8794822300842e08389088903e60108b1d02022c8443480f916520a6c59340f993ca230458e8a850cc61c242b086ad0ec6242a04bc6b30705008658e8101004220b408b40218222040458e8663164221a40108b2116522c74080809702022c741868763024e040458e830d0ec6048c4348a850cc615c421980f90341049e07c8638812f2c9404b84c880432c9c3ca89e508ea0ca4546401980320082088c101163a04441ed84c91649045e59089bb061a23cc47a80f9083d044e3b184cc822316f4594882d0e55043610a805d04790086010877316d62bf203dcb1d0a960a7c595854700be043403d8b8b162904365958547164e017c15584968203000c59681d90201041655f84b28203) (ReplayFast.packedGroup 6 0x117409485f504e200640308385089610640678b2d0fca04a42fa86e10d4a180409383470a1e07b4301819504de1342067c1eb019e022a020c04107aa057c24e80a117b90626596817303e105be1bf8b2c82d72cb459389e512d605ac4608adb0f1205ba0b8c38b0fca0d1c1d6416f94da1cf4473880d133e2a34302864882cf0454068835f015502fe5368a7e80132cb44038b2905f6119420380bf017a14bc4c6877b03f6280c4218acf153e18840b8800911da0cc41504113887605bc590811316522c940b38b27070a02c2084c38508ba04220b7c7e702de06220cec45b0dc105be593816f16510626590886900422cb43708189100e136a0c4c7e7164e0ffc0898ebf1d5639546e58cbb0ad2354c323867d164203946c687cf16c210bc6ca8da11b5229ac1e987ad00160d5434084030d923ba472f8ccb10b6149c21286651622294401081890fce2c9c0898b29070a02c20c4c2af0dd21bd40c24109859204a41f881090da613e40694185930a3d0c329829309e502c622e856705f6180424e82c9025217d424f840f09c2053c0298435016210aa056c0a304ee2ca4230855f025217d41808bc306ee053412488cd015a0b04184416f8abe09dc0518087093a013409485f504ca263412182490065044e5908021165a1b840898b250fca1e0c1a3845a827f033409d8985052604fc1ca8f3902dd044e59086e110d200845968113100e136a089c11316522d2c0c28b210dc2008459687e50f060d1c22d418588ba159c17d82c9025217d40f580cf06ad044e5908021022606140108b2d16421b843f28783068e116a0c2cb2908ba159c17d82c9025217d40f5803706ae033e2b3870f019e254a089cb2d100e28143d3886902260c320bacbf90c0d05c61c682f882df04ec06686d1130a2aa436d84510dcd05ae5938adb0bb9040e5bb8f390f25010659389e512d62b6c46084270cc2040c16f402380461f0c1b880410b92253c10a810f12510566011804082af1fc47544153930a0a4c09fcb770ca904e637a8f4316ee13ca09acb9f0d2904be7ae8b5f09820c4a093c2c90ada1382091c50102dd035e4f28b2d111613a40918870812b02543ba8a5711461902062cb2519763acc75a8eab055e1f9c3328d3f0cf1030e75f83ff0fb9008659080210186219c3fd81b281872ca40d6802116422cac07280c30dc205c44608aed13ca1adc53680c5024e120c330876705be2a344c889970cae0b4a061c0c31651031632f81390e19030e59086e10042219c53980c3164e0e3c30882e881872c8401081691652008459380c30dc22ca44338a6d043219043c087f70ff217ea061c1ad1655001e135800680930e5479c4021809232ec2b48d8d0db2071c01081011caa030c5938ea913ca03145928e6b0b8a23b429987e70f6e251c3ea8d3f04ea36543e786a70d72100c5948ba70c2204d40618ea9018a39ac59285c51caa32ec2b48d8d0db2071c59381010fce34fc13a87cf0d4e1ae42018d9500421f544f287b7128e251453688c106fa29fc476853300922e9c3088b211b963dbc41b8b611aa63d3419e8a8f0c261cb472f82f501ae05e40f4812f02a6189c79c827d1dd21dc209acb211b963dbc41b8da10d3a10dc6a98f4d085e36a419e8a8f0c2629ac40c8e5f05ea0abc09a8a6d11da056452c41359d7e05e40d2885b025e332c41d813f1532247449087f50a3904be0f48b271d5228143138f3904fa3ba43b840d791da05cc20840c59652040453680c3164e23044f280490c2203145d380d702c6117401085af0ada179c16487ab03d604a454486350e8e00dc447850909d5046631385351e722aa437140d78f021802062cb2101863aa465d85691b1a1b6472a80491652372c1aa81c7020200840ac8611018a354c32387cf16c21a042018a6d164e23044f281631cda2a3c6ca87d51dd21b847b7815108ba182430685cd0ada179c16480570a4e2e6439688411cbe39d406b8b2902b22c9c4f286c702c223cc21989690ed226cc4d1861f136d035e00c8819025204640dc81ad1d663ce456c8985025e0bfc31780370116055c1b286b5026a08f437780d715fe1cc4556412f94da2962062ca6d164205443708b27086e279446089cb0dda04bc44388f314be13dc0228a951536218c35f85830f3a1cdc37d80c50705058e3af8bb882c32d5c5904159964e27944608781024e1ab44b6880281872ca4024810114da050c30880c30a822c92061c0490c2204040a18a6d0a82030c1c485e710560b242b680210b5e11742e081eb081e0bdc0ba8037077202dc1db816282a323d452c414b8ada04a428541438f0228141b540c39652040453680490c22030c592854102021e04502836a8187170408080c30f0228142f385aa82831bbc233412f9642272c589847b081903361ff8ad8818715b401087d5025e03344768e6d1dd223d447982ff197615a46c686d91caa01246e583550c222c84304860d0b82040453681c710b61b840a8814b0d72221c3768339169a13dc0a0879d1a7e36841f1826f19961c0437e8a97052a1f045b084cb0bca149440c80c3151e397c38b8aff06663ad40a18eab11821174164891106e60d5a0a5c0210092183430480cd16421b840a887d511da39b447a88f31b96363472a8d5300ae0444293872d1cbe39d45a0814b1d6a2bfc5ab88188297))) (q (ReplayFast.packedGroup 6 0x332c42d8527084a199438b868b16421b8436c83550d021e5c7748b29020200240ed845b02d62c7469f813b17123ad4066898505262cb40ed8a0503f62b6c755842f1b1a39546d08b8902822d2c28a81d7025201d400280ad1e7227ac0688115015e02aa03ac0570bee07ac3874069820201d403485210c0101d63288b2c80d3159c72a8dcb085e36846c68cbb0ad2354c3238d951b5229ac72f81c707c62d843418ccb10b6149c21286650e2e1a2c59086e10db20d543408797001207540eb8b2d1dd22ca408081db140a116c3b2816b03f63d3458e8d3f102a04ec56d87d50a9e14ec7558f391d6a050436880cd1e8226143298f5108aa00d202bcb2d02ea1872010c1410211002602b8b2101ca0084596800900ae045c592806904e6178a034cb2100ae096402b802116422cb43fd81171dd2219c03488a310ba02e44f181ef056901a67358b250b8a395465d85691aa6191c33e800b045a1a9c35c8da100ae00840048b2109762cac59687fb072a3d340348f3b1ede07ec2e98ae1163a34fc75587d50c26100c0988961067a36a437b8eb300ea0bd208bc05700422c8425d83db165501a659687fb164e2b8435b88df0dd625ac0fd818703de228c4d286aa80af00845968b210012015c0808a0514da01a40a888f3068e1b842df405780120084596810114da015c3578b24821326140a98293072a3ce4056405780422c8402b80ce80e32c743b1830c80af177c0848b2900ae117475f8e55197615a46c686d9038e354c32387cf0d4e365434e86811b4236a42178ee9001200845968101140a2c845368f6f1996149c42d86e1084a253472f86830f2e05e409c87d5022e01c40108b210012015c08481390faa32ec2b48d8d038e354c32387cf1b2a1a742178da11b52332c293885b084a253472a86d90d4e1a0472f86830f2e05e43708ebf1dd23dbc1ff8dcb08b6206469f87170d1609ec3d6868917560a4c05683db1e7101c65938ea913ca23042f5839d02c601c4736874b0f0e1ea45a081e91d66261476382931b96116c69f81df051e1f7a09cc6e108b62c72084c00900422cb40808a05164229b40a8821b068d015e59086e11caa32ec2b48d8d0db2071c6a986470f9e1a9c6ca869d0d0204040108b2d16420024502810903f62b6c755840302d636846d4842f1dd2372c22d8a6b163a34fc72f83d30faa184c09d88190d163acc0668985052604740a080570a7504767b780ad1e720e542a441179caa39d42bd8e6d0b86174c69f4113965a28140fd8adb1d562b3c04c8f6f163a0c34331886909920acc4d88a291436192c736888d10fa3ce47af818b1cea1b542918f4d026904260108b21020200245968a0514da054410d8346820709dc2fa8554804b2814531400980422c840048025165a1fec4e040d793ca2cb404c8807140a1edc28d840b10f22cca069c8830dc22cb456d8a05022e1de406b400980122c8401080cf85fa2cb204ccad5150218aa03ecf5d1ebe1f5c04c8a4313fa206a004c0091642039403e85de815b3d0432987a10b4e3d34337407d965200845968113163a002403e814907ce12740d5407d82262c7472a842f1b4232ec69f82751b1a36546d48ccb10b619e44a68e5f001215a425c869d0d061f546a985c30d1607a433e800b0d4e1a043cb81791dd226141498ebf004201f40048e55085e368465d81131a7e09d46c68d951b52332c42d8679129a397c58e87d51aa6170c34580210bea00642b484b90d3a1a0c0f4867d00161a9c340879702f23ba44c282931696372c5af853b0d1202b203ecb251cd60abc2e2868900f902fe08e80d280fb1f542178d8d1b423ba47a68b771b9620f43f440418896157c0a38b4b021100260108b2100122cb4403888311e100260108b21001201f45968171164a0102056cf4d0eee040a03ecb2100422cb4370807d0ff62b7420d81fb0afe1e04238407d9aa6368465d8113163a1f540048dcb1a7e177c42d8ccb0aee395413a86130346397c345856909722d84341867d00160d5434087970e2e2c840108d8d085e2e2475a8041164a39ac2e286f302d63ba41ff897b165a1f942fa80190dc204a42af8b1d028e3d3409f80050a4214443528937068e180c3a184dd04de10d426582d100f9010629086008013033c010816f00422c840898b1d0082033c0048b25017e2c9c05680408147028c2fa8bc2817f230405f818880132cb457c8807038a05ac37089510011033e2ef804196420104010806185fa2cb2020c0411642008444386e116522cb41f38b25044215c402d864f0d621e7437e843280832c8401084bb1caa332c0898d3f1976216c58e87d51b42354c1a58e5f04ea15a433e84e3094e2a5c098868300161a9c34087971dd2363431b842f16221c5c0208b251cd60abc2e28eb51b961bcc30b8985019e3ba472a8ccb022634fc65d885b163a1f546d08d530696397c13a85690cfa138c2538a9702621a0c31b8717162201041578eb51b1a2c942e28e6b085e372c3798617130a002c35386810f2e0ffc09d829300c1033e59385cd0d960a4c030c021165a1f942e2842f02262c743ea8d531b42216c6658d3f1dd22c8472a8cbb140a1a947a6834703f6372c56d86f31d5625ec2bc81388083044c58e8149025217d459086e11652008459682fb0a5e1ee45368041163a2ca417d82c91696) (q (ReplayFast.packedGroup 6 0xbbc2af82c908ba02c4545839d00a6076c41f835900320d6c5e440358f6a1a2475a8f411d8e3d442be80350dd23d747af84fb16be3aa428083fd01360e1422583ef172608da033c03912ad017e5968807110623c2021c03316421b840728101165a002439485f5008615b4172864509921e445e886a080872c840728b2d006601640808b250e5204a42fa81b70dc211bc502845b14de1e4423b880f056e1d4c5e8869b032621c4256888d02be2ac43b587850bde0294126819702362a4c35985ec80832cb4264885080672c843708b2d001201040218b2101ca2cb4020810100120f6c59284c9165217d42448bdf09de04a43cf81cd164e0bb42af85d10556017c1cf808f04ca0b741fb80330c161d5a021cb29163a04542a38b270ba20aac1cb805f08920e7c0478b8b02ba1d24021875b00cd01065948b2707fe3afc7558cbb10b62c8407285691aa6191c6c68d951996149c79c8dcb00a219f428987cf16c20a5c20186c901422c743ea8d3f05b63984388801104fa030c0048b2101ca2c9c224815d07fe3afc7558cbb10b615a46a986471b1a365466585271e72372c028867d0a261f3c5b0829708061b240508b1d0faa34fc16d8e610e22004413e8f4d165a14f413182fd1b42010411787b50ffa3ad45d586e90dde2aa436d8ee90af9030e7b780c316421b8459688071106097a061cda1085e08bc3fe8eb3018602b47748a5081432c840728b2d02022814370800908b6230c53782b703b617d41ea8b29164e11241c2815d019e15fc05081290abe0bb42388265018d033e4dd84c909a60bfc35040c59d7e07a475980a902123b1c3eb8b3a816f2c947358718815f2c94476894715260b3a055c3a9080102a675f86a881071b843ae40119d7e0ffc3d64009802200240ed89c080fb2ddc36d807d00e314d434886e480d3354c42d80ca80a31ffc3ea855a80232ca40348101001201440418071001200440ec8b2c80e32c940ed839d09b1004672a80511cda372c65d85691b1a071c0808b210022020c0388111094e2d8454786d906aa1a0400481db0dc2216c6658069164a2ca47748a0515b605141ce8a371a7e2d2454b80f91cbe0ccc0bc80a9019e168c0a540a99ede372c6c681db1b4202a40ec842f03d216fc5c486891e9a0422041c051164a2c9c03483eb0012020c0348b2716520e140288b250592117400480c500d22c9c1ff8ebf1b9632ec2b48d8d038e00240808b21002204442538b611caa3aac3708a05028a332c42d8d3f152e03e41e987ad0db20d5434080511cda2a3c72f87970be639d45928f6f1dd22ca46d081d90fe2042c5288f4d0211020e0ec8b2c80fb3d9c7b48073872a1d62028c011020200240ec865116590046590800903b6004444388f0802301a459483e100a200445928645163a2c8422e855d05f60b241ab800903d6020c03980cf07a212c2039c45d03ae07542fa812901b6088c415822901c201ca028cb210012076c028888711e101465948069164e0e1400880b1164900465948051164200441f080090b3e040403e80d7034901f60348b2700fa2c740288b2908c20e1453d83e102020f9c081407d80a22ca459083e111860692028ccbb0ad2363436c8e551b960d540e380510222129c5b0868116421b8442d8ccb165201a41f080090022167c2e28ee90202076c1f3845b0a42354c2188d3f0faa397c13f86830f2e1a2c0bc81e90c02034415780d30d1202ac0c24051964200240ed80ae80232c84034807d034a2ca423081010012076c31280af022601440ee878b0936179c14583b1084600441ba82c701be03b405b80e707e5044e0d280d7070e2c9a057cb1d033901f659483e102020f9c6a98f4d1642044c441884b0b8a32ec2b48d8d0db239546e58355015e39ac35c81c7165201a41f085630f9e2d845478bb10dc2216c665810101323ba400481db08b6189458e8d3f08621f5472f82f502f209fc0f482af130a1a241498b770db6045c0288f391e823d447b4807d13ca2b6c3e2411781a6045a03ecee916522c9c055807d08e5045e05587e8822702bc59483e10202044c1f38d5282271714068cee91caa39ac6e58cbb0ad236340e38b210ac61f3c5b08a8f00d236546d08da9085e29ac72f82f503d226147a6885b01961994157868916ee1b641aa86b9176205e4149800903b21b846658ebf03b6116c3f48b1d1a7e1f5441e40c58bea08cc1f440af8ae22ca403483e1164204041f388ed0012076c0aa8041164e0e7405840ab9d7e04da038cb1d00e215ca034c00903b201a4590800903b6220c4784069964200240ed806911e2221a034c1a500d101d679c813480d301a459285c5085e36846e58d8d0202332c42d8e55197615a46a986471b2a36a45358e5f0a4e1094332868b018a0abc73581c707c62d84341871716421b8436c83550d021e5c5968ee90012076c502845b02d607ec7a68b1d1a7e04ec0668adb0faa26147558293028215e45bb83ff0d2d01a672a8dcb085e36846c68cbb0ad2354c3238d951b5229ac72f81c707c62d843418ccb10b6149c21286650e2e1a2c59086e10db20d543408797165a3ba4080800903b601a40898a0508b605ac0fd8d3f02762b6c5c48eab1d6a0504066898505260472034c0691caa372c2178da11b1a32ec2b48d530c8e36546d48a6b1cbe071c1f18b610d06) (ReplayFast.packedGroup 6 0x2b6c4038a05103e209c599402580420404000802b1652184401287810a8229b2012c00103b22c9c000802b16522c7400481a5004204043088b2102e62afc2d78025004e02f41b682b10bce17fc3d9813309aa214c2d5851511da279418f84110642025c08380f30279009e00081d9163a002455f80010b5e0e642f385ab007a009c000403d86da2184049831c80572c840108101034a2c9c0008009004a00aa010c03d00022c9c35b81a500122ca41cc8b21000a08e43f78867004100f659080e48057204c59440278bd212bc04e8201178500960158a0515b623a2010c02108a62bb440b8b8080432c7455f85af1656041414f848b0b7a04542d585ff031a12d404484c7099e12a402386190dbd0016590817310ce1fbc24c80f501ee1332001c24b02522c742618abf0a9616bc07d8747031a218414c847f0e8600ec02387750006183412e807901e2196c2ab8751106d000e58e85af03b217a430785b303fa07dc107810680032ca4000805f0202000c5968b2712d6239c02f810100062cb4593896b15b623044d3863c80030084590800500122cb402f8101140a0bcc0018001164a14342328025004e076c2fa823b08ca03f2013c00900022c9402f8003164204040028b2d140a008428681fb11e22b6c2fa808f024221fa012cb2d1102201c4c786f9128100060008005165a017c080852d11f223ec0224021800a008421d8b1c804300240018b2100be0404000800500422c9437088870ada16fc32781db04de132c0064021910e1b845968a050a5a009c357867b13f223e447d8a650e4e0d1c07181fa800b00140d28b2100c1001602f800102022cb40028b250ca1001642d8d530a4e332c02f8d8d197615a43238d95038e1f3c5968101000228147b786d91642000c7a6800906c60b942b68005163a34fc21887d510020a1414b8dcb00c209fc6d08e61085e1a0c3cb822f168204ac09d802500422cb402f810100021942010ce6d0d1a3ad406680211dd204240a08eab15b61cf454881db0d41009602f8005163a00240008b210ada1b841ea874f09ee09bc265800d00be2cb40808650800b2c84370805f165a04040008a050289000602f8101165a01a459283e70002013404380250002017c0808b21000600140d240258c7e2c72011ccbb1a7a184c01f4005965a201c4c789770842208c478400180d22c940028b210dc22c74596846f0006017c0808009140a116c5378477101e2f4419b8347095a000438e8785004614a40a6814f04ca00f41668a2700ee1852011c9f9077e06ec0114021965a25ac7558ee90041008e58e88690dc229bc01180850ed61f8c0f34023963a19740364005800601a459289f916421b8402f8101165a051c002880f12f21b0c2c7805700460f541e08082804706ec3518b2d0132123c028400590b6017c6658cbb013610c403487d51a7e354c0048003164204046e582db1cc215a46c681c70c8e1f3c6ca8527100239ac5be872102562c942178f4d089614f436c82850d9a02dc73a80231b421ed475a80cd00be01a40018b2102022c9437081290276051c4fc8f4d165a02643f28ee9000a01a43528b24800b1c8c1a383a303f63aac56781410212001401280570e962a6454985cb0bee08dc4128438804704a40a386e10abe2cb44c7825307da1d044b580051dd2016c0dd80b501d2056c755822b04f2008c0b38074813701a402f8b21164a04040018b2d0dc2116c23b83470fc9023e22487f10fd901a603485210c0101a64c3800880bf2cb40b44051815e0cb2021c01b179101066c68cbb0ad2354c3238d951996149c028403788a62bea019cf5d1ebe1f5c0978a430fe5003659282e5059211743f880370925000e0068b2d0066000c5908b2d062d00ce0068b2d00662c8437085bf0e16203c2fc4033801a2cb401982a9000500d6164845d081d00ce0068b2d006a00340198b210012221c4788b2905de076c164855d08ba01040068b2d07cd010611082bd006e14ac0cc4035964a0f9a019cb2d06fe003200ccb2b0a8e11e2006cb21001a2cb40d28883100e23c2006cb29197615a46a986470cfa2c840728d8d0f9e372c5b0885b1b2a332c29380510a260a5c019810100be0f6c05b8ebf1cd62df42178da100d2199473080090e4204ac2f981e91e9a3ba401a81290bea1b840048489039a0d3c482800d025217d43708791056e03540af400d963a14f40a384a9003200340ed87610c0500d67b7804102122c7469f86890faa1ed2019ccbb10b62c8407285691aa6191c6c68d951996149c6e580510cfa144c3e78b61052e3afc79c8043163a34fc3ea82db1cc21a0c3cb80351ede017c6d0842f045e1ff40f4812b0be609f40478cbb0ad2354c323867d164203946c687cf1b962d8442d8d951996149c02880431a7e2c743ea82db1cc21a0c0808033006a017c6d0842f045e1ff479c8513052e1e5c09485f51ede00240938ee905ca11742b682c91d7e04ac2f98f4d01523d7c28185051792055c062408f8f6a2eac77486890159017e17e8b2c806b32ec2b48d530c8e19f459080e51b1a1f3c6e58b6110b63654665852700a2010c69f8b1d0faa0b6c73086830a260a5c3cb8ebf020200cc004805f093a05240d58da1085e08bc3fe86850be63ce40f4827d025217d429e8f4d1dd2261455486db006a052424e85f5028e)))) (q (q (ReplayFast.packedGroup 6 0xb94164835703d6096c031874680bb15b422e82e505920e242f382e310562d2403583f90e8e2e2c5e480530e29001e00380010c222ca2021cb770db600fc12a829d00ae01cc030401f807e26140378254800f2c8437080170d8a010c58e8883000a001c59480010b2e161c2ca856d02020b242f38b2700060024172845d0c6207ac304860d06ae016c3a3825b00c60854113809100ba0fa41fa8345138e26ac248400796421b8400b8b1d00862ca400282c90002179c2b684df090a000c370888300120b9422e8631174e182430683570192016c0c8817704b61e7439c81d9044a001c1ae401b9d8e01e430b801b003e26145af805f9552186c02f80570dc901e67638617130a2aa436d803f04aa0a7402b80610fae2cec3e940439b9632ec2b4800310b6332c0e7867d00021b146c687cf16c2144c59086e1002e34fc14180f9052e2c740808883000a0b242f38ea9164e00241b18f4d00562ca4408884b1aa60b9422e8ee90ada1f5416d8051173e007475f8b4907d200c442b80a508521ccc03b848b1e721b4436b803f04aa0a7402b8aa9130a1eb420480430f7501de2b6845d0592179c2b7848500e900765908453003901d62b682e510562d24311400596520004002849b0c2208d2002c19b164a0404015800480e300fc4c2826900df2aa402b829c80db093c13f8e61045d01a60408b2080c33da43b7405f9ece146202bcf670edd01567a18f5080a3398434140459ede2cc201fcf6f0a6900f67b786928063100c2f940278d321b22012c6990d95008e5a08eb480431a343da401980622ca200bc849164100565948b21000a06b479c80171d7e32ec0018ccb10b6073c6a986710b5a00142b4867d094e1a740058019085e36846d48d8d0196253405b8ea9109e17cc5938e6b16fa00040ec81290bd21dcc0808f6f0faa2ca40d68b211e72008469f80151b962062010c1ad1e721f542178cbb0006332c42d81cf0ce216b46d480cb129a39ac7a680090b86398439081e904fa1f5421780211b961ed2010cebf1d523acc7638b2717561ba403e8aa90bfa1b6c7698ed500e2277446b4017963a10bc65d80031996216c0e78d530ce216b46d08da91b1a032c4a685690cfa129c34e8ea9109e2c9c7358b7d0016006405b8101002a372c011401580b23afc2f98f6f1cd63d340048e610e4207a4759827d1d8e3ba44c2807d155225ec36d847d101201c2002cb2105fa066c001885b000a372c02040058006001400a8cbb0ad2332c42d81cf0cfa354c33885ad094e005c2da80b6802f00045948025071e00140808ee9197615a40018ccb10b6073c33e8d530ce216b42538f6f1cd62c94004803f1642372c58e8d3f07da2d843ea8b7d05b61c84342813b002e3aac2298020802f000c592884b0be23d3475980cd130a0a4c36b80711ece2aa40c08f38802b363465d85691996216c0e7867d1aa619c42d684a7164a002c00b80191b9a0fb400a402580062c940028b270202114c59086e104a619d40b04021964200760b9802680330a1436640178a261b3200ac801003a1f543e5812c800b00045948ebf020236347748cbb0ad2000c665885b039e19f46a986710b5a129c7b78e6b164a002401f8b211b962c7469f843116c2144c3ea82db16fa0a5c05b8e610e421a140f485f3130a0a4c0ec8ebf1e9a040403e8a510006220c592884b0dc200041cc85e70c4e3ce455486db02323d747af87d710ae00f452183d700de3acc05d8ea88007002459480010006008414082f105d60e3c18d84a30bce170400b85b28007000c03f80088007009400080150b3e164c13b81290032000c0128001002a01445948021000a011200cc31300322c7415d4019800600940008015105a2c8443387fb001200842cc858b0032025447640038002009400a859f00a22ca409482770012164c026800315ba281459087fb178a25dc5998b8110460a32001c1e506261f84122800280a300940728b20808b0024224859d1656211c590860d0b3201ec105884907661602012c101002a0004416859f004200240d280a3048a09245948087007e000a00ac02100120054004807f165200040108389164200940228867009a2cac24a86e10ef901363088b21146216945038b81114e1fe453e81f5095a02e4278402596522c740008021004a0022022cb29008a2c740808001004200241c786110c1218342248b2110d2011c592856d00aa11941728a7906a2212415f84f704b61d32023ca6f0a821e0410c4045965200840048025000100fe590884910be1692013cb2113f2220c36386e116ae13dc07a8675160a1bf43974025957e00942cb809f0e8d00961b58017802e2cf2010c021001201fa010cb210042069442486e080432c845948ee90012000458e8abf004a204401381a5004223e447d8b028043069401081db11e2220a01ec5f30da23d3476382570c2e3d7c3eb89850a0a23644bd807c804f11842f3836f0ada05f416487ab05ca1d1c48c8bc88043009c0048001164e06940108b1d157e214c79c80251d7e3aa465d85691a7e09d433e8d8d0f9e372c5b085131b2a1f5408083e10056354c30987ff052e100c42785f30da23dbc092854b10223d345a28a9915261b840e1886310de14743d6898515521b6c08c84fb037a03bc50c80a2805714b447c8830804f00840d28b270202) (q (ReplayFast.packedGroup 6 0x2c9c3c083b502ca00da006c169000f001465d800310b6332c0e785691b96139c33e889516c22c843708ee9165204a46a980010bd236847a680091b1a01040ec842f01960a5c3328051001a2c9c75485cd000e1f5400981ad1e7200641ea801f13f21efc3148799091a17c436886d7007e095414e80571552261456c877306f22c6c591806d1cd634fc25285d2803f00040028b29002606b479c80070faa003459385cd1d5232ec2b4800310b6332c0e7867d112a372c5b080411b42354c6c680cb085e199402884e7052e07645908ee9025217a47a68009164a39b41b1880b1646123458d86d115b2261455480430db625ec01f86ef04aa008414e87731a7e0eac42b8056803316bc2e681d9025217a47a6823f0626120412687a90aa62e7c42b848d0da21b5c01f801915b22c6c1bd8b23015639aa00cc9851552015c14e825480272c84003800d164e00040ec80030dc204a42f4801304f200640028009165200042a581d9025217a459282e50c021dcc22e858d0091004e0008007000a17a40948bdb03b22ca4004823f062612040098650803327e422980d90e961a1c4078347160a19d437e82088027152c0948b250ada0b9442682ad00960d0422c8463008e11fa003c00d164e17347548cbb0ad2000c42d8ccb039e19f400288951b962d840208da11aa63634065842f0cca01442738297000217a40948bdb03b22c843708ee916523d3458e8d3d10d2004c00381ad0c12183427b8f39036e0f54446887d08da08fc0de824d02b2154c5cf8241091a01b43688b1b003d001e0098b21001a2c9c0018b1d00b234f42e68ea9197615a442d8ccb039e19f400288951b962d840208da11aa63634065842f0cca01442738297000217a40948bdb03b21b847748f4d00120c9c79c802507aa09e400c89f90f7e1e6424685f10da21b5c01f8269053a015c554898515b21dcc1208379000d00960028013064e3ce469e8b1d001a2c9c2e68ea9197615a4001885b1996073c33e88951b962d840208da11aa63634065842f0cca014427382970002076477481290bd23d3411f8313090209343d48553173e215c120848d00da00ba00fc6d715b2007a00ccb29164a15b417283990bb211741648231154d004e5908b1d14de000400281d9165217a40048a05137613245e880c105fe1a82006ccbb0ad2000c42d8ccb039e19f400288951b962d840208da11aa63634065842f0cca01442738297000217a40948bdb03b22c843708ee916523d3400485c100b61824306800d0faa1e3c02e8d3f00da004c59287b513f200640098b250ca1006610c81ad1e7200941ea879910ae0de400c4025825208fc01981590033216401180cd130a2aa402b829d04aa00f436b86d107fe0092009c001000a07642e0800d0f1e2ca402d860d0c12002416282e50032004c000805b025217a42cc81d080270864009842d00921e042a08a6c80930ab403180be802717040ec85e90092043410f801280c716bc2f4812917b60764156824709fe04341ae840100a60c8a02ecb210dc22ca40028001001221a427b83d500ba00660ec81290bd208fc2d78bdb165215b4172884d0156014c0258a3f003211fc22c8341008f07b4272400d96522c7402e80011652016c00285e903b22c843708b1d10d213dc1ea8481001215b400685e9025216640e8400d808e003202ecb250992011a02dc00103b22ca414d805b130e002202dcb250ca100ce0948f5d006612fc226404985ca20d45c58066808b0d744024039839e05ea016c045007a0952015c05500c200f413480451ec60124334401d9ec6011200bc03d008a09a2002c00516420bf2003c06d1635001600283e1165100160038009000a261c00b81010335005e0038005005a2ca40008399000600740028017164e2ca4004802b16fe0004590803900b6017201cc01d0006224400b85b70d8e175c004800516520b940038353068a1e7439a844113f627bc2a1803901ba1bec4ce849080bb0b9410e828880732c9c0b984f50b52111428a81830ef2064c47288b91386224c330402f8da22c6c36b8ad900e100ae0008003000a001c00e801700122ca41728b2712d22fc459486c71122179c22e89ab08820f141a289ef0ce62c84169895f0ef2136c08d83c10a2e03fa00bc007000a00b400b802a805b0004004813316520b941f2402b965200041cc80070efe001c11a8001000a0074004802b003a000458e8b21000a15b400382350942179c164839908ba0fa4052800905ca000c1a18a9d00ca249c52e8b8b0e8e1534029803902da2eec1ac402b8ada11741cc82e5059205fc318802f0116063c1888442803b00b400e80050ada000c5938009000a2ca4172800700020b241cc845d088200ac1ab8314805b066c080402b9642220c22989590cee058200ec009000a2ca4172856d000e00042f382c9073211741f28077066a01ac3a38053005a005c1ac8b1d107e1782003c001000e18445944007965200740028001000e0e243628b210dc2005c58e85c100120b9422e84490c1218340ae830b00ba165c015405d800207641b5402b8592179c2e0856d1792043c08f812709fe02cc10984ab011a0d744028746803b2ca4002800700de0004306860916421b8400b8b1d0d8a170408080090d9e018c015801d00b901be000800703b20daa031c56d08ba) (ReplayFast.packedGroup 5 0x4c00080050bd204a45ed8b29000e0e64004802b000600146d08d5310b636340658cbb1996149c01c842f129a00042f4812917b62ca4003800d001200942648b1d1a7e1f542a585c3004600a2012c00500022ca4003839906d23ce400985e91d5232ec2b4800310b6332c0e7867d112a002c6d08d530a4e00e42178bbd050a3634065894d052e04a45ed800d1d7e3ba4004802d0faa152c2648d3f0b8601443df80310da2008c0128dcb0f6900b62648b1c805700541d785b90045007602a801c802f3d343e980171ec607cc33440299cd62c8a012cea9164e3d3400c86e91d8e013c2e787d3130a2aa436d801700563d8c4bf86f480472ca41cc81290bd20b94415846b08ba0b2409380eb00ea13e42234013997615a4001885b1996073c33e8005112a002c6d08d530a4e00e42178bbd050a3634065894d052e00042f4812917b607645948007001a3afc7748f4d07fe050c00986090c1a16946e58b1d1a7e19943ea805100da009c0118011130a0a4c0128001000e2ca40068650804b06b41b58f39003e017a00bc6db00c200b2009c00707fe2ca40048449197615a4001885b1996073c33e8005112a002c6d08d530a4e00e42178bbd050a3634065894d052e00042f4812917b607640068ebf1dd23d3415289870b2224e47358f3916fa132458e8d3f0a96372c3ea806d0f6a009c368801304f20064763897b0fa6007c36b8f63002e015c55489850022008e42c85c4803f3d747af84fb0245006601185c480272ca42a584a1094607641cc81290bd208fc1bd81e3049621845c584410676117c22b80290362069a006cb2503d60b140078034800f00040ec800d07aa2c8400388670dc213da006c0051976000c42d8ccb039e15a46e584e70cfa22545b08da11aa6149c01c801f0faa149414b800d000e3ba45948001004a004c0268d3f0aee014400c8007004a2c84370802f08a613f446f402f803e00140008007004a2ca4009804d001200345d38449025217a411f81f9090208140ff82030432029c01d8829020d00665938ea90031004e0018001000a32ec42d8ccb039e15a46e584e70cfa22545b08da11aa6149c01c801f0faa149414b800d1dd22ca40098d3f0aee01440178001001a2ca42f482a4805f2c9c7548019835a3ce400c4013804a00040028899014a04a42f4823f001a001c5908b290025009600080050bd204a4189823f003e2c942b6884d00a6012c2d882d90e8d007e5908007004a0f5400f4025963a00340038b211652001409480010bd208fc44c80a5004a01340094025800a00245928b2905ca15b400085e90d41007e370886709ed004e102829b0b56))) (q (ReplayFast.packedGroup 4 0x6c000800f000a17a47ae801f098a2f6a00dc6d7007e095414e805715523ba44c24019800e2b7a00acb29197615a4001885b1996073c33e8005112a002c6d080151b1a1e942178bbd050a04047548b27001a003c75f80071e9a00240d68f391b960ce45358d3f052e1f6402880170d7600c400c836316363b1c2e7827d1dd2006a00ccb25106d005e5918e6d106d00560038ade801b00540808a050002003c0038b2916421b84034800c802b001c56f40138026001c56f40138002001c0ec85e90026005454e8b29073214c200ac00f00022ca400640138202001c502801316421b8403440138002003c594800c801f003c0038b21110e1b8443384f6801f000c59080070202003c4fc83430d861eba007c001000a07642f48b29000e002459282e505ad001e0038b2b165206b4003810102d1001e003800f01ca2c82007c001000a2ca4003800d07323afc7748cbb0006332c42d8da11aa6149c01c81290bd215a40e7867d112a002c0048d8d085e2f6c0658bbd129a0a1414b80131d52008c304860d1b96199402887bf0062003c7a685990992074458e8d3f1cd61f54591802100321ba4763804f0b9e26141498b770db6005c79c83950f3e015c202803d0dea007412a400f802a15b416282e51056003c22e82c9024e00d407580448047) (q (ReplayFast.packedGroup 2 0x130a001c00700060ce458e4003965232ec2b4800310b6332c0e7867d000a22540058da1003236343d2842f177a0a14000800703b200542e0878f001a17a400784150712125479c8b2b07fe004c75f8f4d0c1218345908dcb0672221c3708a6b1a7e13dc14b87d904de014400b84cb004e1ea442c801104fa) (ReplayFast.packedGroup 1 0x200140ec8007163a000c24d843b056e0f542388898800f2ca400080030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400400200000000400a0000000000000800080000004a0800010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400400200000000400a0000000000000800080000004a0800010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400400200000000400a0000000000000800080000004a0800010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 47, 53, 55, 58, 87, 103, 157, 159, 170, 205, 218, 230, 235, 250] 0x40008400400200000000400a0000000000000800080000004a0800010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa334628c3)) (.fork (leaf 0xba1542681d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f43a86d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622a453889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a228448889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4561234)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d633c658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762cc49833) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x103145) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644b889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc4d82302)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232463889)) (.fork (leaf 0x1be17c2d81f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c4c859)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x20238440861)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10413f) (leaf 0x73066)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b846))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xbd5732e4)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121812)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca35462845)) (.fork (leaf 0xc217c2b84f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c457831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x87)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1a626c49883) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb8569236)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3746684d)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11518d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1cc2a835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba1540e815)) (.fork (leaf 0x15a2944682d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc8589310)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d236464889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233448851)) (.fork (leaf 0x1021c434831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc157b2f4)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6584f)) (.fork (leaf 0x104169) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1161a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f63cc758e3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422744681d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x122894)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca334648c5)) (.fork (leaf 0x10215d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63857)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c27847)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c460881)) (.fork (leaf 0x1722a452889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a472869)) (.fork (leaf 0x16625449883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6565234)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0x107163) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629451883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3945a8a5)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1151d3)) (.fork (leaf 0xf21d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b44682d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644a889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 40 1 4 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023e440879)) (.fork (leaf 0x1762d459893) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbf57723a)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc33857) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde19c17827)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5b036)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xba56d236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x116a2b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ba354668c5)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc39867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762744d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e3346584b)) (.fork (leaf 0x1c61ac33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c48821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2cc51833) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12222408809)) (.fork (leaf 0x1622b45582d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc357f23c)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61b43584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e42c839) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x10d1ef)) (.fork (leaf 0x13a2544681d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd259d338)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be35c63857)) (.fork (leaf 0x1021fc2f83f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5563234)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d633c6584b)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x12789e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17e2ec4f89b)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644a889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11f88e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4e899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c23646a899)) (.fork (leaf 0x15623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x11d80a)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21c434867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de3ac678cb)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd216424809) (leaf 0x15a29416825)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3946686d)) (.fork (leaf 0x13a26c4681d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcd593242)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb215c2a853)) (.fork (leaf 0x1622bc48831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1101e9)) (.fork (leaf 0x13a2644a893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb956b236)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd219c23827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x15e27c4888f) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d42a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc558a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x120890)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1101d9)) (.fork (leaf 0x19a2444688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1121ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11e88c)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de37c678c7)) (.fork (leaf 0xda1ac3184b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0x138840))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021e434859) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d84f) (leaf 0x124818))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1a625c49883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11b806)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c629451883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e18d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1de3ac578ab)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b45288d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22844c889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc758730c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0x1021842f821) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4e821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a899)) (.fork (leaf 0x19626c45883) (leaf 0x134838))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc05792f0)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1111a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1da3ac728e3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee19c2b837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422744a81d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcf597242)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1111c7)) (.fork (leaf 0x1be17c2d84f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c64859)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622b448831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16a25449815) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbc5712e0)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e27c4788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xee15c1b817)) (.fork (leaf 0x1de2fc588af) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d63346588b)) (.fork (leaf 0xe619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2344580d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x15222414809)) (.fork (leaf 0x15a2ac5288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb355f2bc)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae34c63897)) (.fork (leaf 0x102a03) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1121ef)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x123816)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a22c448889) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb4d62234)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xae15429813) (leaf 0x14227c4e89b)) (leaf 0x3643c85d0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x109145) (leaf 0xba1340e80d)) (.fork (leaf 0x1622b45288d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11f80e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232463889)) (.fork (leaf 0xbe15c2781f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2d459893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x10813f) (leaf 0x79072)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xbdd742e6)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de344678c7)) (.fork (leaf 0xe21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1101f7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3ac668cb)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d88d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x121892)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e324638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c457891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc35867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb8d6a236)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd219c31827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1662ac51883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2444788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea35469895)) (.fork (leaf 0x1ea1d439835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2744d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x120810)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x13a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d638c5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021e43a869) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354648c5)) (.fork (leaf 0xc217c2d857) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e2844f88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c4b857)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1b43582d) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5)) (.fork (leaf 0x1d22a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13625c49883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb6d66234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a32c4684d)) (.fork (leaf 0x10a163) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629451883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2dc578a7)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2c45682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc758723e)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d232462889)) (.fork (leaf 0x10aa13) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235464859)) (.fork (leaf 0x15626c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234466851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbfd782ee)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x10f1a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1e23bc678af)) (.fork (leaf 0x1422744a88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xced96242)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xbe16c2781f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b899)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x6704e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbbd702de)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023846f8d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da394668c5)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x130830))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d6334658c3)) (.fork (leaf 0xe619c31843) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1322240c809)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc53827) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba15422815) (leaf 0xb2d5e2ba)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c69857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x106605262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1101ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa334648c5)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc56831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f460881)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13625449883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb5d64234)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba344668cb)) (.fork (leaf 0x103163) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da394568a5)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xda1341680d)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644a889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc658523e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646a859)) (.fork (leaf 0x13623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023c440871)) (.fork (leaf 0x1762d4598a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233464851)) (.fork (leaf 0xde19c2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x610a212422843084)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1aa2744a815) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x11d88a)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13783e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc2b837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcdd94242)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c457831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x5702e)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1111e9)) (.fork (leaf 0x16a2744a893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb9d6c236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1101df)) (.fork (leaf 0x19e27c4888f) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc5d8b3)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d42a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5582f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x109159) (leaf 0xc9d8c240)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1622b4558a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc2d7e23c)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224447889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021e434839) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x17a2744a88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c244)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xc217c2d81f) (leaf 0x124898))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4d897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b42682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x16626c49883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb7d68236)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19a3144684d)) (.fork (leaf 0xee1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15629c51883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2b45282d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x1021842e859) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a859)) (.fork (leaf 0x1962ac45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e234466851)) (.fork (leaf 0x1021c436869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de33c6588f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1131a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x11018f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33857) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2844e88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19231c62889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x72064)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63b47586b)) (.fork (leaf 0x16a2744c895) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbcd722e2)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13e23c4580f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be35c678c7)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1422741081d)) (.fork (leaf 0x17e2c45782f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xcbd9031e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1c61cc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e635469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x19222424809)) (.fork (leaf 0x15a2ac5282d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc4581300)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1101a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16228448889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11a804)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c63857)) (.fork (leaf 0x104a07) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x123896)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c30c4243953210e43ad82430893296455744478e761cdc12a442d885a2a4a221cb1b07bd06ce0d9819d0ec91106460825488732a643b28b550eb910c60e8825c885f223c4488aae885b17f45a185fa883b0cf41f24419901a29144bc441188ba2c2c22f440d95360cac584832686570cac54d44098e6a2a8a203c2a109f5100e20d8a9a87ff0a4413243ed953609a41e18817110d0f6e08e849d03210f6654c8a5b0eb50f5e08e845687ab2a4c1368077018d0f2e13681d104c10f161e287ee878f0efc1dd8262878b1e143c183c39126223413443b78a86224c42c43a18c022a4a1c7c60515250d6e25e835d06b6093a1bfc88515350df61a58347049d0d4603c80c285d30bd4174434f86a20d3c127437b86620ccc13143799e623d0216fc2df1b1d0dde16f8d8c86e30b7c6c5436f85be36221b6c2df1b0d0a9e1538ca486d70a9c6514369854e32821b3c2a7193d0d961538c9c85630ac464b4363856232521b0c2b119250d7e1588c9086730ac464742b5856a31e2190c2b518ed0c7e15a8c74863b0ad4639431b856a31c218bc00b18d10b6e16d8c16862b0b6c60a431385b6304a183c2db18210ace1598bf685a70b4c5f342ff85a62f9216ac2d517b10abe16a8bd685572f2415582af17750bee1558bb685e72a4440d42ef952219f2176ca8d0cd10afe54582be85d30fc41ef42e786ae093a172ca9b09360b8e167832285c318d431b8aae810b021412740df81be2a5216fcd830002361216ec07900e10b5e4b5896d04a90ade5f78bf1011102762dd809d15310ad6636828318dd0ac66458c8d023f047c55042ad98f62b9463e414f994e053c65442a799320a3464d42a598b2315c6168adf185d002e60d800b05b20b6c62982a5180e305c613800b05b60acc62982a518aa30ec61e8c2d185e308c60a82dd18090a966228c4317fa2b6c5ff400b85be0b8416d8c1905b2302c16b8bfb05a62fb415b82a7055a0ac415a82a500163cfc79e8b7c8017002c5c542a5854a2e6215ac2b517450ac61588bb0855b0ab45e042a7854e2f4215bc2b717bd0b8660d8c2a85bf0b6c16c82b3187e31046168c2f1836309c60b8c0905bb2fdc5f78ad317e10aae1558ba504ea2e9a155c2ab17510b6e6068287181d0b6615982d717f10ace16c82db05660abc1558bcb179a2f145dc8bbb176a2ea40978ba685b70b545ed42d985a62fa216bc2d705aa0adc5ee42d785a62faa16acbd300062f52169cbe104fe2f8a15bc2a705662f3a153c2ad054e2efa156c2b1055a2eba158c2b505622e8215ac2b5056e3cf479d8b7a856f002c5c442b5854a2e5a159c2a7055e2ef2153c2ad054e2eb2156c2b1055a2e7a158c2b105663cec79c8b788567002c5c342b1854a2e52157c2a705562eaa153c2ad054e2e72156c2ad055e3ce479b8b76855f002c5c242ad854a2e4a155c2a717360aac1568f351e662dca156c00b17010aae1528b8e854f0a9c1558f371e6a2dd2155c00b17050a9e5c882a5951e2e32005ca8b16fd00260048b2d00150a8e0048b2b00150a860048b2900150a7e0048b2700150a560048b210015001e0048b03001500160028abf000d0a360028abd000d0a1e0028abb000d000e0028ab9000d00060008ab700050a0e0008ab5000509fe0008ab3000509d60008ab1000509a65488a8d1555098e5478a8b155109565468a91154d093e5458a8f1549092e0058a8500110926540800a848b29fc005424394d2002a114ca670015089e500800a844b256c0054221905e001a10fc82b000d08464128006841b1fe4001420b8fee000a104c7f5000508163f9800283d71fc400141e98fda002a0efc68f000d070e3458006837f1a2400341bd8d0a001a0ddc683000d06de3298002836b193c00141b38c96000a0d7c649000506763238002831f173c003418b8b9a001a0c4c5cb000d061e2e0800682cf16fc00341658b22000a0b1c58f000505862c6800282bf1604003415d8afa001a0a8c577000d051e2b98006827315c400341378a56000a09ac529000504ce29380028263148c001412f8a42000a096c0070a3e0012095c0070a3a0012094c0070a360012093c0070a2e0012092c0070a2a0012091c0030a260002090c0030a22000208bc0030a1e0002084c0030a1a0002083c0030a160002082c0030a120002081c4f300110406258800881ff12bc00440fd885a0022078c2e50009039e170800481b70b7c00240d985ba001206bc2db0009035616c800481a70b5c00240d185aa0012067c2d3000902ee15b800081730acc00040b585620002059c2ad000102c61538008815f04e400240ad826a0012055c133000902a60988004814f04bc00240a5825a0012051c12b000902860948004813f04240004085820e0002037c103000101b605a800480d702cc002406981620012033c0af00090196055800480c702a40024061814e001202fc0a500090176051800480b701b4000405780d20012027c0670009013603280048087018c002403f80c20012019c05d000900ae02d8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbba15cc0010571161600185848d170a544ae468991122a6a343c88715351a164418a9a8d070a0c085468184fe01c2065c0cb1525030e0618a92818b031454940c981922a4a016c2750059116622c8aa088c31184550445f88be2a8222ec45d154104ee146813a89670a7c25946578506195a117c22f153108b61168a988553001c154423384662a62192c325153519f64be8a9e8cf725fc54f466f93022a7a334c2a314f90cb61968a9a86470c8c54d465594662a8a329ca37154519465178aa28c9f28e4551464d946a2a8a310ca311545037606e8a94897f12fc551461d8c3a2a522c9c27f0b25187e3108a948c2f185c54a461b8c3e2a5230cc6191529141e30d8a9488cf0024283446388c6119c556431f95321dac21c4313953e278c269855285ab0c7c1898c6118c6316462b82a50c9a0c4c63082a518ae3164631862d188a31246198c1b05a9193654980ed188631246198c1b05a90c4e189864d0c9e0c4c60d82d5186a307418385c1056e0bfc15785ed05f62ecc5628bb48c9f0c4c6178c3318360b52326cc2d1866306c16a453d9c8a14f47234317954213b4550811d062d106620c8a9e81c3038454a464b938a2d8c4de45ed8bda2f1a2e5c5cb1e09180e2e58f0286270c4c62742b7856e2fca2e0c5c118010be617a82f905d6180c4de46499532026414c822a8c8f073c1a546459396274422443359bea0cd46fb434b84fe0d2c2de46439a5a1dc469746419a5a1ddc697463f86fa0fd41f241c18e2a0704134800504c518f66b4828f1acd18ee69d8d3d1a5a34bc6908b011a3118de6fa88951bed18d604d80970c2b1d6c54c4613954626944d48a308acf047422f405580aa159c54a461193aa1672307c3c7067a0fc41c5460d869a0f8a2d4c3c30b5209a2305c33d07c5181e1f18b0f07b9011e54d82eb0836011a302c9f10ac226f2301c9f115351806276822a8bf32a642dc83d8852f1a6c3508254851f0a3c14b8a990fce2a522fbc27104b917ce0f381e5049d17be2dc861689eb13d45514579822209dc0b8432986522a6a298c6af0d62095218bc4a70af10b6613a8530856b1aac3528254856720d44e9885c813f027c05d824e81cb2a5406f8ad901c90ac64e989650af90ab61de83b915590a9e6fa833b1bed002e15685ef054e0ac41698c89056a002c60d82b318460c5c1528c3680170c5c15282d9187631440058c6a8bdf053c65942ad998a330c2f782ad196917be1698c8506c60dac190c14f19610b4e19085ef0626314416982d9187917be6338313189a310c6228c6518b22b8462b431385a630e460d82d58556307a169c2ab05663092155c3130bde17cc16982d50bda0aaa2f9c2b717e917be2e08c028bdb17bc2f68a951786159c5e245ef95362f1402c8bc28bdb2f0c02a8bc48bd735d40038d768bcf36bc0028db08bc336f42f08dbd060a36fa2f0ca9b107236fa2e7c5cf152a39dc2148e748b9f39d42128e768b9b2a7c76b89e51da9172e54f8f0109a63bfa18acf2105463c8a16dcf2900123caa16cc2b318520b6c2e082d9180d0ace18a85cb056e0aca2e5c5c1180917266d18aa105a23682115c22b1531171e24e85c3078e171608a819f0331170e0d18045032917065fe809b17fd16fe62b8c590c8218fc13445bd80f601c22ddc33f05760e2a2d7caa3148e1c9451b45a9900e21722d3c76d0ed60f0a2d1c9e7139e270a2cec9c516ca26fa2c8c59f0ea1163e4af89d5138514de2ea85370a61163645e85990b25162e2e985d504a9162641a89d31385062654c8a950b5a18640c487608b0f3ae42328eba8b072a6411885818122098a2bfcaa3145e2da451b42e786a60b9a11ac235153115f64df8b4d138d13062698a9e881b1304551404795360dec1318047081915ee1d580d3076115e616784568aef053424681728aeb25844b1825489a729242698aa28ae72a5430d81670ae3189c13441c9838e0724127456f95aa086a2b6c1430ad7043c0cf81768ad308ec087821c8acb072403845619082210c12a455f8912122c5564559884a2a522aac8a7116209a20b3ca950c36059c30b455392f22a7a118c22b0462028c2a8c23d04c5153e04180c28a9b274c41d89be88b71184574845a8a97190c3228aae8a8f3c1c2778f088a7b248448e82688a67200c54f452f90c607ac42c452d95ce065a295c77d155d14a61e188588a4f20ec42a4327864e2a6a292cce119ed148e69682411a5d14862d687608a3f2cd431040e381c62a520d9c1b31531112652a84488a3b066c57481948a37084413445198cba195a288c8a30a21145e774829f1dd5145657f825c8a2739141e08e468a2318ac4ae450f94aa2964217409d87c22c5c1ee409b8136027454a450d9c3238b2285c69713e220d424c45099d020a54741450593e2272227bcf0b09ed14064068a9e89fb0d541ee44fb8eca2a6227cc8c507b90a861508f1489ef0a84789442592a6109454d44f5898a2bf425e44f384be2bec12d44f190de21ac42b44e5901e2a7a261c69f14ee271225dc413153512c64a98563089d12be2e98592895b13440e584c0894b1344260449f84d20f0c41987fd10b112664e18b711381125e3808705155d125642a8b6110a50a8678782a11e21113e2278a9489271cfc39e82548883230c2204483952a179c2f9861c88ff29c4541444f8c2e) (ReplayFast.packedGroup 6 0x26c04c86168fff1ffc40986c28d330a24133418f8d3a1a6412a418b8316063c36348278a760b62412c0310a9d10fe4b78aa3087e2a82411c95f09ea13845504821821a207e08c86828a5f0d5c297481d8d5227c44de422f953208f4048822e8b432a4c2d086250741206e54f866f0cf620243328268843f19ec10f85529023200c361480f8f72202e34f87b2835306a40d683c6900f068c01c86da8ffb2b541c447fb953208cc56e82348a5b14b40ca47e789a21f9c310454f952609dc2a74285850a0a6c55642b985760ae23fcc031028200b23fbc2cd057112b62568aa28feb1f6c54c47f3833e068c1e347f1887a10ec127416f82de2bb40b847ef833e068c13147ed882e0fa23f5c69f13b616723f4c28904e204fc133445b88b62a82297c09700ee14ba3f3c4d3153d184634f86108faf2a8c522895f0c411f3e2ee85928f7b0c24185824e8f6b259c4b482548ee710bc3b983c28f57259c40c86c28f4f394428947999526032c56880c48f2b2a4c07b807f018d1e4e74d8eaa86df3a44736836e8f1f392472d478d9c4238ea3c5ce211c691d066fd8e1085ff0bfc6f247179b9e37922f5cdcf1bd517862f585e08e2b34cc6a347139a663532387c3651a391c1e6838d1c8e0b341c6914339867233da0a7c14f19a51c0665c8cd28df7053c666463d997233322f3c5c90e2e38da2e4c5c90e2a388a2e4c36d0e26384a1b6c35f0c7a37f21afc2ff0bce379a17fc5c905fe0d7c1b68d988b9317246e842ff8cfe0bfc3878d5e8cff17b43838d488bdb14443828d348a230d943808d1e86cb0d9437d8d0886cb0ce42f68cf886730b741b28ce285bb053c19c8cce852b09fc009834f05b9053e18d814f1975070649c82950a2101c613f807903b601c20dcc70d03720702257c8c30b2e09fc39785b5095d19b64ac88c88b9b299440e45cb94ca19b227fca7b14c511c653d8994885729ec33f42c388560b0a1bcc4ff08e10aae1558740856f0aac62482b70b9a317a18dc2ab06360de462545178a2e172a393c5170e4d1c6e38d87268f133adc76347879d6a3b1a3c2ceb71d891e0e75a8ec48efb3a5c75347779d2e3a923b8ce6506ed1d967208e568ec7390c72a47619c8239523afce191c5d1d766f88e068eb737cc70347599be238223abcdf31c111d561b48dda85bf354c16f47539aaa0b7a3a6cd2b1a7d1d2e6948d3e8e9334ac6a0474799fe344a3a2cd011a29002e0058cee8e87002c676474198920c6a155c741055630823a0cc1d18690b6e78c82da86d73c5c16d43639e323c72190cf171e390b4e1698cd685f70b4c66a400b85a6002c66c42d585f632f2169c74106420dac1b182d505a6321a3a0c2fb19811cce17d8cbe85b73c6c16d42a19e1a0a822e5cefd0b951c9e77d85ca8c073be4301471d9dee180a28bced30a2d1c6e76885168b833b3c2e045cf9d9a170229bcecb0a6d0dde739837686e339c41b845099cde14242e78e7a8a13142474347179c3e1c5670787139bf218f66f185e78b9237321b4cd9f06d10d9e6ce836686c3366c1b045e19b2e0d7a2e4c36d0bc2179c6ca85c91b49179e2f38db28bc317846e042df9aca0b7a18ecd6306390c1e6b083068bd7357417f436d8e1e0db42f58d5b0c7a35aa2f5c5eb1af11c3e6a287079a621c1668d87019a0a1bee67a85ed99be0d966658339829e32da18dcc5d056d053e2e6814f06ca0ce463f8c5b0635053e0a78caa8b9b311c1bccc1d18610abe5da82ae862b2ecc15742db86f20b6c18a8f2685b70b6c797437986f2173418a8f248b9b0b6c79645178a2e3b9c2e68edc8a2f145c77845c18b823b942e68eda8b83145c77745378a6e3b8c2e68ed88a6f145c776437786ee173c73f43778a123a2a1b8c3710b9e39f21b8c5091d110dbe1b785cf1cf10dbe2848e8486d30da41b785c91b590dbe2f38dba86d317846e4436786ce0da42e48daa86d3179c6dc43678bc2371a1b0c36106ce17246d443678bce36da1b0c5e11b890d7e1af83610b92369a1b0c5e71b690d7e2f08dc285bf0b7c1af863d1ae50d7e2f58d80863b0ddc18e863d1ae10c762f58d7e860f0dc4183863d1add0c1e2f58d7c85ff0dbc17f863d1ad90bfe2f58d7a85f70bec1b482d519060d8217dc14f195d0ade15b836706be0c7464042b7829e32b2157c3070b820adc17f82af05f617b2214c9690cbe1cb432b4425884a10a454a43c5852e158412a855d0a6d001e00383c4880720fc41a840307b908c61188a9886b72a8c270835a8df30d6420b860685470a8c5358a7c8def09fc03b80708ab30fc4305442187c610842ac44a98b3a27142548a9a8b1b09fc2e9858c8adf08ec087856f0ad1159613a85368a330a0c28c452f84fe159223fc27f00f20d0c038410b8506054c08c810a841308242974009801211fa37ac42509f91bce13f84ae896312c454a46f187622c2c1d945bd84fe02541a181cf0b791bae033805d075d1b9e02f806b075d1b861da8ad9075d17fe54985ff16760e3a36ec25d15e6098236dc17315c605d2262c4c5154502de14380b6897b12f4551445788ae2a8236cc76315311b5e3af8a988d971d8454c46c98eba2a62363c0070fdd1b0e00087fa853f0a7c501469592f62a7a347c87f1535140e1518502818f031c54945fd8bfa2a4a2fdc5fb15251a362ff8a928ba30a1c2e842ef823e))) (q (ReplayFast.packedGroup 6 0x18843de82fb1b9629ac764800b035a199c68187470cee33f46878d250e920b7c3aa875d0a1a1d843b887770a66233470e8e99153e39a4272897507063aec0f687831a5a226469d8ec11a9e240475845338a6612643b986b710b106b60418aa10cf6154c27283830712135c0f6839108b611b423283c7055a0a040d646bd86f222fc1fa83e307be2a7c4af89d3154213bc20a840b11a604fc14080830d7a1394059866f0aa6236c088802502f206940be81830fe6117c1c3846909ae2ab235ec3830712135c0f983910fe60ab4484845a8d7707443b7446f93a611ba35bc03d0a8a030a299c6b70d761af429988588cef332417d890519d106b60d680f981f20aa2237c859165e0aca1bcc26d153e274c45f895f08320444406866f15322a842778a5914aa04041fa83e3082e2a544438a9b084a0f7c0e881cd039e18843de8a6b06f2198c33b84990ee6216401e85450186020a1bccaa11536234c09f82c108de2a8401e8025006e220c46d83c311620a1c236837888df05e40cf81a302fa060c22f8457131e11ac1688263050e0f0c237826883cf296452a8417152a2a6c21289f10ac622e40f383c30c4216b453586190c5e10ba3b9ca9510d6238a33bc6b70d761af429988828cc70bdc17888da8a670f0c217862f0eea1b1a237c5570d0d0de6235826285830c3c1888170820307141468a9f13a60fd41f188bf12be0f7c0808a4509a6020c1c3838307260e441de83bb09ca02cc18688db057e00a401282c106f2116c4c8846f0cfa03fc3314101953204a454f89d307ea0f8c20b8a95117e257c4438a9b084a04044f886770ac622e434781d10ede188452c8a5514d62a84217877309de0b4438484fb0dfa16cc22d82b5132214cc33746638cc615e23a2c315007a0aba0f3c1e503ce28643de89c6820322fc3a288ab117e0fd4080474583a21dba309cdd31bd104064438a9b0c6e2a6455084ef07c6105c54a88c51c6209b462184151a2e377c1ef8c1b1d1a33cc72c8e0d1a862a7c74c88e112be274c48681d111fa020c31088cd1de6184c4d38ec90e8a020c469813f050204023a2c8db04ea00a40128315019a030c56f8c590556241c17b86631b961d12483ca9f153219ec2a981df037a200c27d86570b660952455c3f507be22ac17b82f111b522ae4838a99117e0fd44438a9b027e18dc1f18417152a23147188c43082a377c1ef8e591b9622aa483c8bf07ea0f7c483830b0932274c54f490791b60f7c184849913a62a7a455c26d04be0a0455084ef1a2e306c7468cf31c1a350c54f8e9911c2257c4e981d10c42233477989b91d9207340e788fd010604041278025062a030c066862d18b20aac48687450cc6154c33d84e51322241a3a2ccc911fa0bec3998cd119d6002c67e87450a263874550889d0a8e3aa46ab8e69196a22ac0fc81f512160e1a455c63d1a06339c6878cfb1a4a342c3a48d2105be34f4455490d9d72264475d490b8fe605e2080ca9f016622c41c183891322135c0f9867b055a198c080890981fe05da01fc0c7007e030a483c45b07220e22482ccdb034e33721e6ce45079a391a480cea1063a3a541b383711bae39846f68e511c0638f470b8e2891fb31f40888c7a8cb30b5c32c48f79d3a3ab247ac77f04d123ce20988dd07b923c627784e10edd23b66818d0a863f0c7c54c45439126150a475c96b10012396696877f1a5d06ee36581bb0c2900264f6800891c70f0c217862f0b5a1862470ca9f12be237e40689d310d10c7e33b831e9003200436148dd86060bf412741db83b2076c12748db839a073c12748d795361a145af837e91ab155c34248d384e204fc12f450b93b6142a386ccdb0e1a3372466cd9109ca364a465ce69080a39aa464ca9f12be274c3328418918b296c2dc85f903761b2a3b7c64d16e219523b4c7690edd22c64588aa0917f2a8c45f84bd09c22a8245fc1d1154522e654d8425082e1a142b18a94916f203415940fb806e098a043c0870b4a030a07bcc5918ae03dc07d82629167195c12a48b1859a116a457c8af1529196612a86590cad22be14880dc8edf1dbc55748ad9c7a3942039c0730d0122ae3aa8d4f0eba0c7428683670ec2375c3b88ded0eee380c3c18e17113238a47608e3d1d6239447508e6106e23a523fcc0510ff1205e54d83c304d2205c34448a987ea0f7a453c80910b1229614b89be913f3ac476043d187a2098a44ecedf09563b8244cc71b0b9e0a8438e832109ee0daa44bc46304c5222e3b682688ba31db42e8488985262ab2443c3e316220f7a442cd0b1a41150e2a189db1107215c5ac885891031db4365487f878609a440482b290ef165c2c9486f87ea0f8a434c553038619ba432c25b15de0982430c1df037a1b6242fc61f167e141a429c9d310a320340aec85502ba2172427caa303a2213626884be909715144f188548b6b16d42c94849952624f42a28a930b4a1f1c2fe46938f7e1a4a324ca9909da04743244847952a0a2c06e4845952618942cf83a083c7279c4e589c683c3078c0f087bc907f2a6436c86cb0cee16b41e1483189c213bc328482f83ba1fa2416c09b012a185a415c9e7139a271a349c6930f651de6549803701f60312273c3c30ef21dca256caa309ce12b2414c53905b1072629781c9049e01bc10a46a7953208ec08987fa8d471a9c35182549027) (q (ReplayFast.packedGroup 6 0x1ccc3bb402d828200b2539c2dd0a4a241202ec05d00c2086215fc4e5057d29be7268a6993763974284498993123aea533c06700da0862032c06500d20862118c02100322a64145823086f31c0c1bc4a658fb61eca077c021003e316462b80f701de2a4c4bd8a9494c715d440286c294c318dc54d478f9bea2c4c6fb436f8f1e0dba342c5630d0928a60ac8a2890ef20d445389c6907305e456381768e471b2c5a586d68b6f1c8c2db8876818f031c5494305860a20e454d40e781ce098a52eca991a2e190c6908d36942b2a8424e845d16162852413ca93185e209a2a8c23b0aa1295e1a48a5389a2131a22fc45701aa117a412ca9307ea20945494a499a5a34bc3208781155d18ee69e863b1a2e348251cca9b06522c1c1934a37855623941344a3588d22ab2519c27102e528c67608e611d620dc4517c9b71d4128a62518190944b2c141c34a239542127422b4a159542127422f4a0d88d62a8240fc155103d280e39a8a5b147528061c58ad1070927fe3ed861493f327e454f49fb924e000c13149f98d2a2d1c33749f58232115a4f9ca47147527be0cb8ac9033127ae0868277042927a64ed89c89227274c4894917953e09543da891693cb0a3c36c49dd853206424ecc081070d037e06f805f01b9232e54d86371bfd2276202826d019a020a3fec0c300ca03122ddc945067a0f9a19fc33f05761ff42dd45718c4a15c2053c171014e05ca44cca950a0e2cf430d40a9842a02a410c405981e2098a02ac05900aa2a6a413c101063603b4621437d86fa22a234ec5df0d3a1574413438187022c541c1489789a20e0a408c115033e065a050caa108ae118405088968ee31ed440847459272250c55742d58e8a332465a890505aa33446724315862a2262399c8cb0ee10dbe44e88cb06dd14de18a85368a13232c28445ed8e8a1cca2f0c8cd0bc10d864668360855f1d1415785ed1a990d9e46683668eab23343aa42fb8e8a0bea4e7c74505a9053e1578745029d0b4e3a282d28b930abc46687450b9238d21afc745119a0abc1af42ff855e1d1446682fe8e1f1d14157870e8a231d1415785108bcf0abc46687450bcd0db61578745119a0db470846fb855e1d1437d467f8e8a0abc33f49cd855e1d142f68d4686731d14157833885bb1d1415782dc86371d14157831a82031d14157810086cb1d1415783651a451d1e3a187468e370c5438d4517862a145a393c3150e4d170618a85c08b9f0c542e7477d913a1df23bbc89d0eed0dc6465837086ef232c73383769377227474949b7913a3a524dac5d90bb60952168c9430cd1046e08d868282af1eec168404382e2010c0bb415382a6055c12749b3823a08ca355c5d50d5620a24d8c5231a7526b64e589d1155d269e20983dc85a31f7c35487b281930b4455040c781922b0406349a1917622f412a499f893a04640c8499d81b2098a4cbcd2d04a234ba4caca770db9264617882f7049d260e551873514b61942418c83109da260639a8a988c170fd4305497f84da1b724beca77103925ee62c862d18ad0a9670e8513054925e654c84ed023a08b24bbceb9124e3aea4bac37b058e0cb24b9c07d047a08724b7ca93007610042a74965851204740cc495d866a37a46e58dd2883b0fd420e495b9bfe380419a8dcb0e2d24be150871d09ee24ba4acc833106e09524abc9db11491ce6398873912ab09b436e4953906a270a4a7c46d154124ee17a83f90887110c1f0493788260cf41d5493593a6271a499c10d04391d0e3a2874312092276746843f1d1d1d1663d811118f90c56550889c855f0abc3a28a930a920c52465ce6b1cd2232c498c945152524be78f82da925b0a44469492b80be01740634929952609c401880c2924f26444c78268924b12ac24e89c0924705640ad89be8dd7102c1f440cb8dd61b9c0654921895612744e3491f85920eec37040ed98b203b462b491d87ea0fa248dca9f0cca245e4018552922b0b3c20983b4805b00c4016412f826204bc30b41478c3a051c30b4913953e09a440d880904422172488caa314b61dba440ca990b5a2202487c6290c562aba484ca950c4a16b430f4907952a09a42ab857292032a5431285ad0c3900be0178041005923f624e84868de716cc37948e3953e23844e9885309a510b654987c70a8a10b2004ca59001122e62098a9b13e222e245fc15911570a4427948a793ca2a7a3e1c7c30f9210ba3e5c9d7054519ce54d89f10ac61a3a0a5c549029600b232cc255056a19cc32c47738f9604fc12f46ff952a155c35d46bd806a00b235dca950b72113a318c08b00e518be318862f155d19de180854788260f72299c55705222a52290c3c3114e09a2269c3c304d2202442e446f866e098a1c8ca5700110de637f8268856f0e4c1c8845a855734b43bd8d2e854b38940f3ce391c9906b654c83c30b4e1482080c2ab054a0ada005c26d0dba07140808a9f13a60fd41f18417152a221c54d842507be22fc54c800b148a134c136866301060e0c27280b311b6009406180cd15be11bc1e185ad0c3a17a42f28494801722fc35d826d06f223342898e1d117e2a6455083f507c60f7c4438a9f12be274c08081e7113a3324277854714b638c47548a5914aa345c54d8637082e2a5420a8e991bbe10947348e8d19e639647068d431aae1af40e881cd039e23f433180831de6) (ReplayFast.packedGroup 6 0x15565ae8c1b14e50c562aa83148e832b643a042af98362d74157475f95b21d7a286cad90a19053e60d814e8b932b6460d8b5d119a172217fcc1b16ba0bfa387cc1b16ba1c3a288cc1b16ba14422f3cad916ba306c46685e68df7306c37d467f98362d7433f49cd98362d744e6433998362d7419c410198360402292cb5d0a490d965ae8c1b06c91d1e5ae87468e872d743a18cff1a290a862aa82a089ef155427b4b9595b238525c9cb5d19f92e465ae8cfa971f2b6470b4075811601d434045058d52274c53b895f106a141228fc51f0c392e3654d894d0aba1a3a5c5c41b07b9222e3b5888a8ce72534339436d882e13f21afcb5d15b2306c1af87410c760db2497c5550e4e24ba5c4c5231a2d2e1e5818287124d2e16260808307012e0e69c8d030e0d2c160418b049703044434a4b7f93aa1a7c4df4b7d914e05ca5bdc11f16f32c0c22c423f89da08fa5bbc65f14f91c4e389830696eb2a8c5238a8496e701540c84b6793a6257c4df4ae18c9a2dbc5704b658e3e203a026c02b009a1472027c06b009e039a5b1ca99023a1fea5b0c95f1269260627084ed13022a8a31dcddf0f1e37822aacaa11e0e13bc784449b9a4e18ea0d5c3c30aaa2a6c24d8301059e104c19641a9835206ac15646a38d461f7c3d9438f87422cbc1c742518136023c30f424d84a209341314b5f860a0f74209883515352d7667881d319e526c654c8d191a4a26c25acc3f907bd2c567568e4d16292d5e20b8a9496a728bc75845518ade154238ac71706871c542f04071812e0d0c0384b518f160dba2a8c55104c6020410e4add87662b741da497384ee25ca413c35907e20f921f3c94507cd0b7660d8a95188625ec16e42358aa208d218dcc1b0636209a580cd0d1a422c025a6c9bb1bd92d2e41d883d04a92d1e54f89d30cdd0c6e18d810112f6311259ec1590d3127d655087f1059e27d2085c7f102152cee3578656967304442a94b37877e023c3784b33860e34dc6a54b31815a098a58aca691d390eb61d58b1507592cb61528a6896570f1c48f83b1011e098a594c1c504c92c9e1c1806707150c1e46683068bc323342f0431d919a0c723a9c8cd0ea50b7e46682de86bf23341af42ff919a0bfa1b6c8cd06d92c8651e890e963f19942b84b1d89da02441d74b198512096a58bc4c9099a0692589c695043e077c1344063876a018c1d54b0f89c213bc329414b80a2052a585c26b0d312c2654a8053115d2c1e2eb87bb0f651aae4b186aa91db34ec31d864311d92c162608a4704292c0e506894f04c522866fa88a11bed2c062918d368e5f253c3974aff899e140a57ecdf51bee0a9c23749fb800a09a2397ca0d13f5029605284608d23041c08b86910cba19e44594231811a08c211fcaa1023a288a11cc23f04722ab2396c72d0e5e095257bcdf50aaa37da579ca9b094e014c1914aef8a6209ac36e4ae5894e2a6a570c3590ca12b7e144815907b523366ac827b1aad0b4e46682d315b63342169c2d319d12b6e66d8cdd19922bda56cce0d06b2382a255c4ab15412b5e2ed882891671ed44594ad5869222a231cc4c1148a0e1a0e3c6330c7209a20dbca930bae2a520b1c163036e095208dc1c7086e046a109c08304ee085457c821295a700f413b81789453047c33c8a2895a31f9c4af8a9e8feb0a3c13384f3038a1fd20a3c5b9028d034e06780d3071103c607880db07110d465498351049d2b3e55084e307ad1a5654f869516b619ea565c5dd0bbe09520d2c1a503422ab2564c2630aa202040328a6700ba02da563c15904cd2ac619e841315612b1613885158a2a097a558c2eb15612b0e13588db04b91a660e28698957f1f6c2eb861c957b0a3c14486ca901729dc3ed85d710152aee53b85310fb62ae62eb87b2956f2a543ea86290c3d2ad604182148acb04242b24ab384da0972558c3f107cd2aae401884a95532a544a686ba954f086c56a821c8363020413141ab835606c41e34565852e1592552c26b0ad92a76696824d1a5d2a5e1c48ad507152a4626b8502950329143be48a58152098a3a6c9d511491d263a687491a5a34bc6928d191602345a53eca9f148e154a4dbc26d10430744133477d954618845aa864e8eef04fc32387bd039a20821bbc3770ef90d861bb8776860f0c1c1b042fb85f633a2466c2d319d51df64db877c8a1326dc75143698a12392472f436786ce23341b48ddc94c70d9c6ec49bb86ce375a284c50913750dc67318370946b15d453e499f8242298a3b8c1210ee1098613688db04c1055e2eb815691d709b40ac8698904710fc41148c5927a2a020aac155133d1f464628a988ee71eec3b947cf907623aa3d5c5d70fa218a4283472991821eaa2cdc7290b361f3a2b3c13d1041156e55084e30acd0a560068294809720f42ad402d809600b24a5ceb91d76161c51a481f886e207a1c8c94b0721283e2608a0f08191c062f68700951f0cf420982cf0765245619e8914951b20144734a8b901a274c42a4a89884a0f8a543ca5b0c9910d621a8437049d2a16395862095031694540485b8a82216a541ca4515452a064068a5111cd1a4e3ec87350d2529fe730837094fb095415a86790e421aaa53cca79154529ee4af8a450c9d29e645a8a4b14eb1c9448846ab8cbe195a2adc55b0d551dbe3b78aa281c7203442540e1952a038456480e28e67)))) (q (q (ReplayFast.packedGroup 6 0x30c6701875e89b730b45498a951886136c4bd8c308c0720d43014c318686190c1194a738b9229ca615c2330e1e190c1a14855901a2152614ca9b1bbe18dc5424c2791ca265c0dc4c258f7a0db2611c93d0a7212525f0c26b17c1307641a8b4e866b2a6c6f083350551239e473833d183930862d68a94983f28dc0018b9c983b0f0437842db8b5a13ea150c2a105b530661848c18983717cc5634c198be617da60bc5b30c2d072e0e58a5691df032447783b4982b0a245944371976e0dc2609c7b7074130465318dec968300dc36d4683968213ea0a4c1490d05046e0a4811a964b378454d8dd50e2e37a46e5833517ad297604d83b28ea30744252436b8e3e222c3a8432186420daa252c3410949213652e8bbc8e1731640e38c568e131c243858aae825f2a542dc894d025e0b6229bc84d164a14da25fcb25097d303e080863c97e737b45f1ce0313fd2e4e1aa8b928a6f0d2425245179d3e3ab476185cf0a2e0c8429b836a975330147124b9f8be6099a398c9630e62196c33a8b3a972b1c7c5834b9389c212f2554ca950ac61f8c5544741827e2ea229bc7410a6e3afc74c87929723372c38b4b8f9a06342c3828be2903320643d54b839c7e394238bc5eb17ae2e5431b8de10e2d13de75e84f68467340c2888343171208ca0dcc1b919b52c5658a8ebc95c33ae43978eba89fb104c27e49f58026003c4fa41e5973e2a52085c1e50026042a405c7bf10152b6641b85d515b11d4e0e88ab28d23048c39b869086cf1d4c1b342df85be0d9a3aac7530ea90d8e16f875485430a841b1432185420c823afcb8f0ebd2afe5c78e2a93ff2e3c71442fb85f62e4a169c2d317250c766a8831c933f339c5c8472d89de2a8232cc72d0cb1227e44f8a948997132c551453f8a7e2a4a11fc23f154119ce3398a9a91d72b845514501891a229c28084948f9f2afc54a4565820a15923b8c109133d1c860848770892307144754445887e11121fbc49107ed1a9639086a4871f0e3c549441188222a8234ec8370d391eae45d87ce860f1eac54a42f381920bca176c11105d9058e1838b82826f04dc0b140f798b2315c5f980f6939b0d241fa88868bc32a642dc89fe828304fc585413d828204f41274233939a178205bc081016d07fe54c81cb03fe08ca606c7d90e3e1eca605c22b00c208ca5fac35517d92c0669b8712860f2fd4580421582220852157c2af060d2cfe54f89d3101a154a594c26b165115ce54a8571167e15ca18ac78306293026292870483cf079c1b84ac182ee2b040ba42d585aa2e425cace011729301e1aa8bc897f32a8c16b8bf8980b374c1544bf597ea34da601ccc9120a0d7a02bc0570769275e19e83f107c91f2653589d70f920b42600c9910d792ffe4af841897fb2a543f184b08c07257c49a44f78a2e14dc150860306c613dc16d435d88460d722cdc5b30b352fee3578531169620025fccaa314ee1aaa25dc835060a12ea5fbc5cb0d692fd63218d1897e700140e34bf182f204442a942ff8b7e0bfa06ec099053203725f7c425115d2fb620b83e297d714247584bb388260bac5d94be98aae2262465ccc9120a14423c7cb950f1e232a154cde917ad091e12382a897cf236c1334be5906a0c142a38a9a97c72e0c2918d3695cb29dc255895f126a20d457244f59546138427a4ba184422e825f0c1d104b92f7e01b817897bb25ac22386f305ad2f6e2588a9a97b3353c18e4b9b8cc6110a25dc4bb09f92bfe75c8b031d750fde1fb8afe81cf14c42ba89c480af018c02b80e696db33945c849c193822db44de47f793221fda540caa312be2a021aec35d173506e60dc8cdc846f024411b4bd79bfe2e525eac03b14652f4e0ea81d7049d2f4601e803b10a92e6e04a83aa969f24f45cd49c393862d3c4e34ae395f208b210bc21715c608625e7c2d915292f362928d0c979714943834581867a0f1c2c04bc9882e181a5cfc5ad173d1d0630184f68e2b1c543a04bc79bfe2e5471243379bea0cdc6fb495b92b62e525e2c80d168d20e6135813f10712f0e5ce8005146d2e0e6868d1714ba34845c14bc19c7229ba2c0c3b507620b142c04bbf948a28ea5decd4b060d01661da806300b1136e6168a93152a310c4bd870e8997136c265840c95ff09e457f467f8cfe178244fc09501b90c5644f8314975309ac0e88ba897370f0c5cd4bbb8a82215a5dcceb9170e3aea5dbce271c72144c7264bb5811e038216ccacb04aa157416c4bb386aa0fe41f44bb1953e20344e98a510aa50bfe17f835f0e820cd46e54a858e2e1d02355caa314962a121f0c6ab16360f825d7ca95129a16e430e4a3f8d4e160a046c08d04c517fe51f876e8a7f14fc31385fe93d320d44f4480b8e6a202a5d6c6790cad2eae0e9873504d60972355c94507bd1a9635286790d552ea61488266974f109420b890087c325141f0492f8b8224ba5d2c549127a203442a4ba3879a098c1e4ce450792391a4adcde1153637546f4895a920f24f41e188b69203240448346f38b321bca5d0c21106fd046e086811a973f04ac09485710c3e2cd44804b9d9a5a09346974b3f967e187a341c10d0d0513d61aa84f4909b2a8c1a4884c9737220c2a085a897330cf41744b9785ce0f724d3c359134d2d7617f874086ff2a6c1bf8b350d112b662ae882894e70dbc289471d8e3a13da466c4ed1541) (q (ReplayFast.packedGroup 6 0x16c08f812f088219d4060819d1536230c16b88c1088e2dac02a819105222af42998a9511160dfc4cd8a7d10122a7a12dc68711ae1094544899b10de0ff45498407153d062646d864701360e8c0c4811f07b209ac13341898c8e026c7648159093a111c12d8003003a00cc148818900aa1fbc0cb425b8c8e3b240ac849d05ae111c1d4807b11b60fd43e5826d14ee321c12d88a487532a4c22e8ec9093a0ea422f445d84c62a942e28291152a202c56143a38116191a12dc0f101a611720edc3f500f20e0a060ca9b0b7216c447c8a9507860a445b9868680b73b2410d8301025e110414187bd06160c2418288c305ae23042238b6b12060f6402d865f153d016e76481591676195c4d58a9b04b6076c02d86d70b4e235c1bf868900aa2fba049cec904360c04097844105061ef418288c1088e19e43398a950c8e22fc04d80930181086e7648159118604bc16b84411182111c5b5835907460ad433c8bad02222a7c51a821b152a2e2c45f850515350e8e1ac8ec911522a4c0ac8aa1093a230c09784411182111c174809d07be10941f983fd07d61d9c147829105121aec54a85f900aa047c0cb88c1025e111c5b58291152a16e455e828f05121f441ac88a91526109414082931542067c0d181a5153e274c2098a9b106a1bfc26982870efe098c26a83a28ecf3b241ef83fd084a2a4c0ac8447082e2a542dc84f30a621f3c2eb87db0c4a189c54f87670b7228e456f8a290bf11d9e32d89c8843709ac2dc87e307b217e43b38b29038a090453b8c870435101e1e18835177621fa1e9cb2f10b10f3e26a83d313b10e8e23183cf0746101a4e4c87f153504be76488c306b2230409782e913923b240978275061212145c649c991520f7c5c583fd052205642798a930a722a6c41e8a770a622b5c54f895f13a613c44e44b8d8522236c135826695af20f42988ad6934b3b244d489a50b5e2a7a130c26d186904be13a81071d92230c5b588c1152a16e4647830506020c2454d8b8d0aba25344d5868715b204bc4498a930e2606241304c8f89f22a541ac8ec9191e26ac2098c9083132a5454d894d051e0a240c481bb07d932464548a9315b22a6a647ca9508262a6c4218b8c87b30a3c14483d895db13941c44033833200cc0c846e58dca064e5768192991b0204645c3bf070d2a1e5438aa28ad3074c39a872b0ad22a62586ca9b094e014c5868af296ff257c5bf4c89953e199c523821e846b08d454c4a87950e2dbc4c142e59536104c1724c8789821344329456f838a09ac2b74c8593a615f2052c0a508ad2ad613684d103a22ad2641c1d109a202a20b1c163177927ce39589f29903139454b4c7f807e0f1a63ec4e507012d065a0826298f709dc55a4c798fde098c08a89ee98ef199c53e40c18fb20f6205fc0bf018205ca63ac079018d025604a868098e714f41b745c7851e1f6c2e38a9498e30444333817698df050c2518524961b2c341924a2580d6017c1d84861827e21824d8ca25070923b668589b11a4e23b2636c305013931ae54d82cf08262bcc04a88dc85b3158416c4c69820e196a633c413059e018a5e2cbc5153d1b361828b6686cb044413d803d0d9a05c20b1c31b0bda33445b68d0d06ca058c1574c65914e10622d5c5cf0b55318e2a289e30da531864ea89be96132a5420d8b0898bf2a643ed87d0823714bc08d87bc976b2a5448787ce8b53068c01b8bf08387154c33781c30b51216e449885a81d32a540748bb498bb1dd42734c299b9630a22d5c7270e3a0c822c9c5ab0b2524c621f8b3e87fb0ff44984b9f8866288a1a7c00d069e01ec3404b8f8e6a19425c4c3f5067a0f7a58cc3c714011f2e0e7897e8e27074c4bf45258346012429641db83b62c62288c7c114821f2a157c31b0bda33445b6863d0a4a2e3c6818511055e2e2438940478032006c00e80468ee32d2c3b882548d4f2a7407b45fb952624f42a285fa86672a8c5228b9e858b1a9c16283328c032a6408e8600973f1ed4310446f867611ba193c291173d034619380d106451b9614786e498b71f6c39a8ab8968b124c310482d905a11fa198c09713e90b1619882c4964b14343b04889853a119a430c1a503311a0e0ef868310c10cde1408888858b0b1419642a797ae2c9419b82a7173a0d0a071c93d01c5186e2dc8a988c33186c5a2861898af24f42a2849495731efc55c4969953e278c32e89690831315614c8a98950f2a8c39a8a8698a7056424340cf81b6033a628ca9f13aa257c2a9446588d211945564bff82222ffa067c0cf08b129ee53d8aa2989f098c1bd8049065d1b9608f86e5032107560ea8566989b24145b6498993123ae2625c1d70ded28e602a80530c2d27d654c84e3023a08aa4d9ca9909c626ca2f7c7db0bdd160e55084e113e90cce2c18049066628e2624c41b07b922864af8a0291370d642a347599bbe2a6c3ae87591bea37dc4508ded113626ec51b8c479a6e0c724fdc77b13f609323fbc7f7049d2fce4dd8bf2983b079460e465b8cea196c4594c458e822a521b5c1270cca0daa620c9d3106a270a346ca930a82189c346412f952a1f6c0974c3f80760fe406249bd917a22ec29889bc986722f445d8531186530f62dc86ca98772a543ed89009873299c1314c3787de102c1f14c3591b62b1a4deca2b144e26f2619ca2b144e192a60cc30b1831) (ReplayFast.packedGroup 6 0xd043104333954622ec19943138f6a098652387c884a72a4c13883f5006e0d420dbc9e713da1da2072c04501c900b6185802c83670bd462940d78f7a110a049ca9f0bba059455087a90f620d145108a950bae177c0db8a930c160fd44fd87b501262c3c1c9831281272a8454f85dd14422a540db89fb0bae2a4c1fa8271068a098412b8083007e035c2608a47148a024a06bcaa10bba0d145108a950bae06dc130825701ae2a4c1fa82710c6224ac3de84370eed035e24e81b301ae19a40d98a21152a175c549827107ea020c01f8aa101ae094c1314313810618e2129c115142906ce54f85dd14422a542eb8a9304e20fd41e88083007e098414082570bbe059455081b713f61ed43058415068a23f424e846508c61a54088881f0f7a0d2c318839d01ae029413140d781ae2a7c2ee8a21152a175c549827107ea020c01f826104ae177c0b28aa1036e27ec3da860b082a0d1447e849d0f5a05340d98475086e1ef41a58395073a094c32f8a290851094e2eb8a930106177c0b287b507ea2b2c4d08803070e135410784d7034a31c4189817683672a844fd8345093a1ddc1ce8a23014a118408f82630852268407840d7953e17745108a950bae2a4c1fa854f007a09c4041803f04c20a0412b85df02ca2a840db89fb0f6a182c20a830115360c145cc834511fa050424e87a90f421eb40a68475086e1ef41a5809b072a0e7406b8083153e195c088865d036631ec10e8ac104a628e206bcacb1342200c1c3838909aa135c0d28aad01ae2a7c4f189f910b22c0c4f040d7954a098c23180d7096528e626b81a48caf195c514cb7b0d2926964f189a484c3288454a85d7152606dc185830904c128860db830b061209ac148814d11b6099a4fdc9fb154517762ee8aa11546288454985d7152a0db44fd8aa294432a8c1a48aa113f622a22eec5dd144217741a48aa1086622a4184830b0be6138452b4a219526175c3a08a948bbb2a7c0db814115320534184830b0bba2a4c2eb8a950522231e1358be68bbb1ec419e82710c160fd420b88c7152a177c2ee87b516ea1df426080830c72236c0548c7e836f0274221841707ea06da207c40f07d60f8a509c30109f927ee2198309061617cc3f049f798fe0e1a4f0c8950965024e33a80a901261ef246aca9b08460b3c57941db9536224c46a40c193a600f4143807f01820e2433281da8f5f1ebc3d287c892eb25d4131480192b220024ecc67d02222c1230dca95051e0a2430d861693930cf4646422b95c608aa4d2cc77153d266e13688db04c925ae53485131c99247619e891c816f024405b45af9546257c2d7491994b6246225fcaa3097e103248cc8b512be2efa481c11f023a1852410c26b104123fe4b582d70aba20a247ec5d7186e2a4a47ccaa3086613d2459c123022e04444598a9e91af165c1c7485d8f7a0f721e9c3d310b9231e2eb8b5707c51c2e20a84668d572a8c4d086aa86ff050c47e42e586fe0b92076c12b025203b43858a94914b148c4728a9890ff10cc55042fb85f6336c16989cf196a2bd466e46b3828a1aca277caa109de297a1bac345118d0b161628a9a838705740e1421586ea0852049c0931525171e3ec85c68fef0b9c3fb43398e6a2aea16cc53105b1058e19c8162854f0a9c54d436b825a0daa22bc457152513c639584f09053041456b424b849631721a7cb9f1541075e0eb834e8d9b0c04366451192861442341c1bd0d051fe661f8a928bdf17bc54a45378a6e2a8a3a8c751154512962528aa28fc32e4c55147cf8fb62e523e6c4ab13ed1f26551865316d61882391c7231531186630c8a948eff0c0c3fc47738efe27ea3b3ca430f91042e007810a88430ff421043a387463912342c68515351bfe04089b08d7704fc4b242bd857a0eec54b44578c52304a05cc0b90176115a1ebc4ab154213b41eb4689807a030a33ac4c1148e020c4f54673878e2b72334c2c908c102164af8c84805302ec01480848cb72a1c54c45f98ade2b222cac95f16e9164e2ca859286e727845208372897b074c3968a21097916c65c78aa28b0b0a3429e437b94822c82195c37b065514ce5a28aa2865b06640198b3086572a6c1958acd06590dce3e68668842b13941b982150aa514a64f889e8838324644a381c089e329dc0ab445f9d7a3bcc497445d8f7a2b521ecc7e107210f462458a90879b020c1c183a9953e257c643423b9126161202dc26b00b62a6476481430d3104ee11d819f02750e8e72383cd07a10aee15d838286ff0c0454d425b8092065210dc2910b85016e47f805a83b7139429441898bb620a429c84f0825f230c460865b088103061c3838909822a7c27289d30aa5024e1fa807903b6031c1c3806b1339016e09784410506230c46084471d922a8445a8b6b06b2056410d830506020c24185847909021ef4049818901263b2410d8301153604bc220830502b22a8424e88c1088e2dac1ac805b023e19d40ce80c104b6169c1e18abd032201541bf87730b22291c54f437f95260fd4544868f1d920c2c18482711836269212dcec9154212740ac821b060a0c04049805b023e04bc220867501820674460844716d60d6412d876d157a064402a868711ae10944378a930ee6164450989a484b704bc220805b0cea3b2410d82f506022a6c182835904b63b24550849d02b2086c18283010126))) (q (ReplayFast.packedGroup 6 0x16742468af118ca11e40ce883504d601cc1478289030e238c49f844280e70744133404383c2105c2808283086222ec45e853109fa2a842708327143e28ac5168a2716d20d6441a8043117622f451384310a0214c451682890a761f6c3ef843103ba04fc0c9848701a9010e54c87db0cae04fc13d887f093a0dfc5bd830906161ef42f98a9f167e23844e98111033a30740ba80430c6a2a4c0cf80730f6921fe21888bb117a14c451384fd106a2d9c54f453b85121ecc09f827b03ba099a0f0c501050610c445d88bd0a6213f45508a1f145628b45138b6906b2181c43f837f0f7a14ec0f082890662195c13d8ac68a7720d454c87db07c60ff459f853b11c521fe27e8835117622f451384310a622d9c54f453b833a061a280ca27086222ec45e853106b22d7c0498b67153d13f61ac8a27086222ec45e8a9b0a62104c1ee86cd153d121e2558c32886304fc1e2c26b08610c9e4b48a2b144e22f445d89a104ea121c18283c504e227ac54d853b12ae05341848c19031e0c9a1e2c30512ae0c0454d84fd152609d41e244fd952a1d02243c9a10d4226845158a27117a22ec1ac84fd15360f7c1fe89590a76255c0a6887f0a02121c25589e8864f17cc1938bcf0db927ae50984fd060a255a0ebc01303ad1b96147811f0dc9100604186750802093a25bc4b707bd137e54f89d314f9119e04189ea853b0a7426f8466972b0fcc1f14ac1882e182a528c93f17e9244619e82bc83bf1f143634193851207740ac877a817f129c08e80bf0532014c0c941bd837a077c27d42a59c620a923c7cc7515250cd619a878f17ad02de11e83bf016d19560e981c512222a620bacac114a205d2070c72d09c21952047ca95011e28940704b938866131a200c401057502fe02984a7017d2e3e2ce89bf060a0b8a5c6caa311862a1a2bbc26b0aed1bce39d86f2970b278c2904b7f948e12fa281c291118d09e626b827907e6140a5bdc2f5090d2dde21283e4847f032411f4b738866262a529c1430046007c00d849d18f1262e0e883408ef72a64550849d01a90ed61e3826313160ed212fc28104bd09063bd824115310d061a08a5296d7064c0c84b27860a3212171ca9b08260b8a58cc13f11552c4e075803701992b3e46d86f69523296c61e4353882e0d4c1ee43ff827e0ffa2ffca550bfd1b864af859c85972a6c20d82ca8a2b053428a43b387661b8404d872d0c2920de4768bd8826320dc54a855d153e2034138814d092a070c09887f502cd149e4e988030a4d29465d28a92858b2a6c20982c494030ff4443485b948a2a7a0dfca9f162606fc548866e8dff0f1c37f82628f6f165c29845858f6e1f04557435b802e0044551843b06b515f618288a708f215f22adc05908c110f65bb8a9e874716141d140d59542156c56780d50bb9075621e81d48eb70fd41ef47578eae1d6c31d8dec8c7b0c6c31e46238b722534311452b823a2aea273c7bb0b4a29441b5424b9122223c125852b09cd1dae3b585a710b50aae15588e512a9277654d8835102d25561e1885b9776134a05fc11d13b902f6500885b0fe602fc05e485b8046007458c454190b6224c2a08954817b2c9c1c187ef017a05ca5adc803148507be0fa81ef02dd2d5e6688b6c96932a545658c1704a92d164c883f907bd290e5218a9e88b72a8c1a4840c871701e434040db9542098c1e382c90716036c22d498b85922a822c1caa1094e160a4c3cd251a75131655184e1068213121d8c98713162aba154ca9b1bbe18dc154406d80c201b41d84b43948a2e12475c359068223aa4ecc9d9168d2cc62988b4b16cd19ce19e8672965329dc5bf4b2189ca21a2195c413065529b668185230cfd0c8e02a8305059e104c253887306450b463e08a6d05a10abe6648cb5055d28a62b88a2896071cd43294af58982020c1c144c393aa130a579ca9f148a2f124c0c981161d294e2708a5295c7202c54a4ad78226067c0cd49f5843a01b403083ae93670cf41f882bc8bbb2a6408e8033136627d403085dc807300e40d1817294531eec514423184622a62165ca9b05962bca566ca771545228653b88a083772a643ed85b903752b2602981191577129c0c84ab9860a0c245b34aa594ee2d9a548c80904d12a26011801f021e1fbc41c4a65834620e252fcb4b0109251e54a862b128e1872377c05509561bbc0c84a438cde2d2433e4a398cce1b4a42fc85f152909861308aa2855f2414157458188261602195ca9b05d60caa3fdc32d0ff528ce34f8ab89453167c1c74a238d622b622dac8c30b6925b64b682d7088216d212dc1a304b516ee20985ba9443104c5d38a9a8a7314e4545491392262a7a4fcc07f1915278613187ef006e28ca4aacb5b10ad057e0b3850702be09a207dc2770ad603ec519433186622a6247ec3f9019921263f9819a8fb32c0c5a347b59542098c1648a9f08c229144af8b03178917be54a894d0bdd1b2655082cd07ad061e36c81870c2912f627d84bd0d911e86523866712be2cfa35bc3f50d6d1da614486008d2b236c55945fb88262f6a116ca9310921f1c2d28b430bf5066e0cc8acd0335017e02f8069045919a60e889548caf1cd4532426192be098229ec53d00060e8a318c2c907760eba2eec32d096704541314475851e1f6412f431386262a8a231c44114050f460418c8286a313841a0891e868b) (q (ReplayFast.packedGroup 6 0x846113821110f21f3417985cd13f9099e29b895f0e32274c53b892109c20d5402a84d1098e2e4c1588b67028a2044549835507ea09c404189f683ff050c50941bf95822a4a058ca930c16102c20a8b17099a12d41fa895f0e32274c53b892109c20d542068055028614b428e81970dd2046422e838b0f1e026c1ce80b1097a1184232876d037d077654c81dd1542138c08e8289027e07fc13341918a0a0642394c4fb1012222a38cc83506462a6a0c8c11d05122b7c572819081bb037454a46ed88261bb2339c5250ce51bb6180809c8dd3015408f86e9032d176e2c0852c8b872cbc290459199a225a226eca7704c112b60958728883f047c5b543a791160e9a1f5c28904cd0f6e41a8aa4874f1644134436d97ae1dea15cc939111e215a14fc86b10fa2afa14ec2f1057108d626e841f11110766608880083431c6414f41559ba6076206fcbcd1811028605087db01be0cf42568a9881bf2a7c05087db15320cf4376828f00aa29dc06f8a9f01421f6c376828f00aa1e744af8a7713a60f6c2ce40df9536104c06f81450a562a82083c3f5110d037e36683dc81430154147810701422a5420b889f0aea2a8a050c79d00aa0a3c3768a9f020e20d44e987a315462a842708a95082e0cf44928b6b053a22bc1b6813f13f6086c08a8b9507c6037c28e859d16560fac0d0843f074e0282083ca9f067a2a5453b810715361e743668b8a820f2a7c3768055154220d44af8a7713a60a3c54a8417113e05544908b6b022a047408c8a99020e05140a18656820f291c53b895f130220d420b833d051e1eec2e18b2b04c208d4198879d184a2cc408387db1889041e54f8a770692048c08384470f66024c5af8b668bb32a5420b8099108d15d654d85751541160e46e85468aeb23542c188dc82ab0a3c54a8417113e176c2ec879f0f3615d432b833d02aa1ef41ee43db95322a840a183da83b31c1c4e24071867a22a43f4807103b21ef2565c84d18091fb617a83f10fd92afe6fb8ddf17e5108e54d82cf08462c32546c13f0fe6147253ec833046928ee45d8a45151925762bf8043147514f629e8e9c90032f8c4ae880094c7148c5994a619a0626ea44bc083112d297635789be91af1eec46b4a2d81aa340c4764a2b95462f4c29b44c58982291c2624a2982321ef2394ca29152504e609c88588e4730ac61441478fb6051a372c683179603bc0dc46d789822dfa11ac8030e51023654c808d04691b2e36587230dca1b5a513c143091a201a50fceb9131a3aea509c48d16f527fe52288e293df38c45db49eb9546110454349e195fa29824c1caa31182260a4ebcc310c761d7a4e2cbe3100218ee31d8de886530ca458883248a9f0534135826685972a4c1fa854e81d72a6c00b801511ba0b2a072ca9501d603924cfc61f10be29724bcca990132192457c897886370c6c5b6899f15b618f2319c6330c39034e07880d308b126f654a80c3019a175c31684b8881b1304523840c8d6f020c35b49bb98122ccc37a89a58a4620da29eca690a7a39324baca95188625ec37d4969920a2db2216c3f50859256620982eb13ad10b61fe842c916724145e5487f827e3052251c4ab094627122c0c1a3033e1602432c1a913dd0d7627082cf06b920de68b8bca820304045b6899f15b6303a414cbcd120909ee3a3827a85b31a8c369874901aa0b623b5c76d0ed5053e0ce814e900338144ff477b9c0a2afa3afce050ebd1d5e7018abe8e87298c3ab470794c637ba382c9bb0ead1c064dd8dee863b34e418e46f59a722ef217dc2fb1a1d1bce17d874285a70b4c68746d385a63442351c2d30e8515562aa87048d07155438346618aaa343218dc31b0e0117b618d85ec82030404380437982520de21d9cadd0765195e2548b8e8a0704fc2814655827e278230dc975153517fe5748a9b05c6046446e45fb820e22ca2f9c123100116de39b8c68853b109c14e459586022c9a2b2c1d10ca914ee2ff8aa28a3f291457a44c392be130a28ac9a5153d0cce09083328a03105c2fd44fd8522186a1b2c365154512e628f8a94890f22f43794431821220a21d5c68315310dfe31680cc86f30de433086d286cb29dc2ca40dd882e0372198c8c30b6d09ee3a4827a864f20d44be42df84e2145216ccbd905bd09ee41b82de84b327c42c441e18d322a620bac84302e9067608085ec832729dc4af861082eb15742b2413195323464291898681ab2a6468b8643130d01ce17d8d030e86343c3a44043808601cc0a68820808701cc06a8a2b144e010c45d88bd0a6216744e98a9e81ab07444324043916a010c54a83591536105c55084e1059e0eac5508a9b0b0631aa039c043152a0a42021ca2b145a289c5b488bd117610c427e85310086268456582d900e60a3c3d9825901aa0a4412c8a23152624ec0c988a708f21bd422183fd026103562ce8a23114e2a4c1b28b3e80e713f40218431117622f45658531145628b451380730d46181413d81d1158d01ce02189a104ea10c445d88bd159614c45508a2701aa12e40ba807281ab04fc02184fd086222ec45e8561159614c451381d102ea2a6406a877b095626f20c9c365167d05d609f865704f6099a039c4b906621fc2021c04315422a7c21888bb117a14c45158a2709fa10cc4e9859c808710c445d88bd0a6213f450f8a2b145a289c5b48043114e) (ReplayFast.packedGroup 6 0x2f8c71e8e51153e3a641ed83610f5a0cf41fa8e5914fe28bc7588789104a020c165803f01820fd419e81d107c60d04212882d0fe1030618a8aff077e030203cca9b00f2064c54f4079953204cc54d8079153d021e1aa83590ef901e654982711542292c01c872b14ee257c19e8b0f019629dc3958a4b12be2a845878a9304e200e41fc803b0ff21ff4043807902b6274c2ce40cb87b6180c4e986af0d622684355859b17f614c40648863041222dc01e840514a21e64065808702b70cf44af8271027e292c3ed86af0d621eb43c889a106d620d42cd85310ffe20140e3815b0c3e141c3f7809b084a15ea0adcb7d17e104ce09f8a9315362a545508417067a03a414880e5153e02f641a872b14ee291c4af808515ca2c3c2e283b4814313945e8408f9baa37a419a4079882e0cf430340578c6e2d7201cc72b14ee01540478351014213c45838aa102b600e40c8805712be2a7a02bc08f06a21cac53b80a1160e02f42788079007201545508133059e104c253832502b6204454f833d15320b3c25383230826291c4e98b0f122a319c1d68057078e11bc04d86e900061ca41e94191851214aa099c08f06a200e4550832302662a7a03cc08f06a21cac53b80a1160e2a6401c8aa102b613c402a827100f202f41a88aa1011e00e419181e1071501e603c872d09c216bc54f4079859e104c253832507ea0cf4408891500ae0f1c0278197006e033403c85fe817b256401cca9b011e0d4453b872b01422c1c0ad8aa100aa00e40c88a9e8073023c1a88a9b017a00e4550871902662a7a0b7c33d082e2caa01cc3f10886023c1a88a9b14ee1cac0508b0702b62a8402a803903222a7a01cc08f06a22a6c05e8039060a2a7c099ca990266155c2eb8a770e56028458387bb148e084430189d3128a21ac42284d307a60dac40187b6807309ac53b808f06a21cac0508a33160e056c54d80bd02660c3418783110072029c0b8820f0c1d04ce3dd872b014229dc2eb8b070d5e04cc2d289a102de1eec3958a77014204cc2eb8b070d5e26842d28a4b060a1d9c49e838f08ae18ac304858d11fe2fe44ae882b089207720b7c3e1074218242c68bf903ba0b6c54f40bd817a0fd422140bd811e0d4454d81e10e56028453b8b0702b62a8402a8305074a29dc04783510e5602845198b0702b609c454d81e100760cf4186830f017a083c0b743a58716064454f438b87ea2a7c108ca99067a155c53b872b01422c1c0ad8aa113a62b94301886b07a613944048803111614c42d984fb152e1fcc37441e18e560d44050808f14ee09c4583815b03c20d443dd872b14ee0284099808f160e1abc4d08a4b166a166c0048bdd04210d460588a9e862b3b2477985ab1cb228c2108c6a9153e2a845e28719126a08445fd408f811e2a8402a8a77153e257c4e98656811f023c3548055152a1cac53b814515420d6420b8b37153e291c4af8b0f123e1fbc148851c854b12ac43b408f95422a5402a872b14ee105c09f8a9f067a291c4af8b7511e20e9404782a50fde20d440e82910a390a965508350853f34bc1208d2c8047008c01089e0824f04940938af681db04ac0968af68037006400d89e081bb0fd414f40b1827e03b405880dd054a0154551836514ee257c25a88cd06b2151c1828595126a12ac2ed42a586ca0d6433b40dd81ba2a8214fc08315da145206ec0ed00aa037454d856315be02c45518a7701da047454d860305121bba083c63717c503b60768a93067a041a076c29f1cb212f454d85631992155c6ef8a990fb602c45518a470e563bcc549805506ca29dc4af84b506b22a8424e8811071603b44af855d101a268432f84de81db0fd45f68c431276372c31b89d301da024c5b240ed9c62144c70e8c2f0bda1a8c68b8a990c861d2c6688c4d0da603543aa875d0a1a1d8475489050fb632d431e8bcd1a42311c5a68be31c7a394453f83770f062a643218d17185e2a4c74c8a2f1d623b044978ebd1d5a3a7453482a517ae37a46e98b0101da1c3a14fce59185e17b425e8a9b0ac633246688c4d0da603542ab8ddf120a2a643ed86a31a2e190c3a580b115461cac7798ec903260d9453b84b5196a2a847548e310c7a2f346908c4706ce131c70e85130c6e2b94301875d071614343b0896f1b960a7c71e8e5114fe0ddc18a8e99145d131e54d88bb117a14c41ed44bd95262a54560431395461cac5c68312896b2a8c39584dc87170e2c54c445d93de29a2206ce1d0a262d421d2ca9b15420d742ba439f868630a21c5cbb912ee068c37480f6869f29dc37042f39d723aec4c48977131a18ba172c03d0ff902c60e880b085b7010c301859b10f21dc207bc76d05b5036e4fc80da81db316407680f70c1206f440d42b18cbe2cea0a3c147152905464ea815083ff127421981fe852b21cc43e89c6816302c455041bf996a1c8a099c13502661eca0a8c7b90d3e28e209cc151027102c605881bf1525099e493881a837f20bc54c40b1952602c40df8536844f105455641bf94ee296c4af89f306b2230c46083f50a62273456a83e315360f6c27083a5073e0a54514834e81632a4c113853712be099c4068af314ee1cac2708355081a25744e9843d00861c6452c82b10a6e0154172850509c20d545c981bf152a1f6c2ab80b085632d9c04289c3026a08443b8859b152a06fa113c82f1531))))) (q (q (q (ReplayFast.packedGroup 6 0x17ca105c1230b6d08261a3829c83ff08ac54c415182a215520f0c48b04f10766084833283af076402f4151863619820a7c26d0d6d02860508a9e80731f6c2eb8038828f053c5b640b18056065a050c0a112be2a8455181d10a6d0286050802d096a2732050c02d096a20bc05880a1153600b425a8aa11532051c0e88536828f0f6c074c8a10d5e1ac422040b1805a12d44178a9b014231044f389ed005a12d41a48aa10dae2a640e98a4f149a20d44e983f507c6109420b8a950fb616e45da80b10bde051c2ef862f05c203a20a3ca950b721862074c3ed0e620eac5ad8b4881cb372c0f040dd851e1872055c1db102d028624880ab1536028454c802d15822a5406e8ac115362a8421981ff106a274c0498349005a2a544a68a990fb61c7c2f78147175e02c431285f10a42317c42740dd862615742ef85ee815700b44e684b4814329dc5508aa315aa0c2c1848a2a80e31f741c840398aae189c311402d807201c40168481171101c6016803915422e643768071012610cc05580a1154502ae0a08a9881432a7c52389d303ad01c60168039154210dc54a8417013a16f43de402d807202ac03880ab0072024c5508a9f005a02843958159067a257c53b87a101ba171c407407180e22a62055caa1005a2a4c2a280390126127454f80a1148e1cac016815912be29dc0a8880f161e069c14786df0b8a1aec10d8ae31531028601c88f9154100b601c8aa1093a00b424681b2805b050419e8a9f00722a8426282430e562a64133802d016202843ed827101260564560860b11520fd421288990c2e1e543bc809b154212744af8a7708f22c3c31887ef04c605dc08a80ab0821028655082511536127454a8291082e0394074895f14ee141419e8b0f14a60822016c33d00722a7c54c825115360284133803902b20a440168221118d02860498a950fb62a84133827113a62f9410580830c1622a41fa877701360e5425c89bd152e17d4050426780722a7c54c82511542274c12184c50126099c54a81d782522a4c3dd8a9b12be29dc41a81d70f9e0ce44d5859711ae0dac31385711742206a133c039082e088404e830b0a0509461808413067a0f72121caa111f200e2110c30906a5086e10d816e84230a6c385420f9312287c17082f2841b372c54d8ddf0c6e2fca105c7db0bae139c0f28b4e8413098c164855a83c3374c15441dd884e22220ebc803123620cc0d583d2838f25141f888331555066662a897882532a4c2eb81290959056e718815a832325842a6415b8f4e041c71e41579c621d8428941078eae18ec3bd40c197ae29fc3ab88ac817b262450f8aae816f1aa44f889c0807300e45518aa109c21d42048c41707c501e675c8ebb131224345708977131e263448783bf0aae288412886f0808b011428e405f9bbe2a6c6088106807304fc02f803900f21cac53b809102ae02da048c079051200e456b8091154102de54a80530bb1026629284ab0c95024620984a7059e19ca02fc03900f22a7c18b843f14ee2a4c395805f08261b341fa8a4701820f9202fc039028a1aa403c8aa1023a13b448a8289109100e604c8079154213b408e8039017a13c42eb813f05120cf454f8a4712be274c5728199006617143f9816f02b60244378842500be02da0adca9f15420ed43f78425000a0b243188459013611ac30c8b1f0cf502f654d883514ee02f45b38a9e817b2a4c1fa833d153620d45508079007202f41438091077e2c7403f86f101921094343868f03220f0c4cc8a9f1192291c5908388817b051435886a90d5e2a4c1fa833d153601e455084ed023a29dc54f895f15ca02f41448078817b066401987ef0fe602f406784150816020c0ad41bd8fb62d220c8c9a3135e1a3a02fc62d1132017a0adc38d07122c5c355409980f22a5404c82991542047454d8a77067a105c37887f3153e20d45b38ae50a0a05140cc40cb8826107203cc07912be2a7a03cc33d00722a6403c81c708262a8416784a70e5629dc3b380cb0fb613c42eb815b12122a7c52389d3161e24dc04d8ab70c3e189c315881b04ce06f422c8571023e2614121415b859e129c029829102b5032e09f833d08262a8453b8a9516120a4454f8191064e032a0e3ca9300f20cf41fa8886832323541488c6b0b2a2b220adcb6b151a04ce08f83b281830d341a2407980f2257c54f4079953e00e403c80c108622a6c0998a770e562a643ed8b070d5e175c19388351542291c4e9815b03ca06442128b4910060f4c48d83c28323291c19e8a9b0f762a641f1894512aa19941b58597122d056e19e813f082e0a44065413395360c9c5508a95067a105c09f8291153e032e59b8ae5043602f2060c0cb018229dc395807915321f6c58386b10d5e175c01c8133153e291c1b285af02b610941838b490a0e0834102820b0c561a1c322866f10d20884510415b81960fc454f860d06c904ce1f88417153e18341b240cb95322a8403c80c114ee1cac3ed8b07180e0cf435886af07e200e43038425089e2d2404d83df00020bdc0ea81d7049d030654a8c07153e1be41b24079953601e40c98a9e80f301e44af8a9e80f32a4c1388aa1185e17b465a831b0da6035448280790a26387454c81330fb6190c68b86a30e963aa46ef8a9b007238c44b78dcb106a18dc19387550eba3324286863d0ec22f346908c47169a) (q (ReplayFast.packedGroup 6 0x49c2004539969614e22aac1e5120d15461e2813e8a9b068c02481968a8f2a4c54a897b188630b468581468a8706444da422f803208ba29fc4470882164a117ca99004208bc5738a3e89431c044e242118942084229eca930bae1efc29f44c596a6131229ac1c504d629942a8435f94ee288c2eb881906be124c2ce88ff0b3225b2274ca911531126620988dd0139062649e8a77117a22ec298859d05ae20d40c4849883bb127427481dc8a570cf420b85bd10b914a6500886d10ad0d762eb835c8477189c11d451d8c4e2fa21aec7db03c908ee2ab823a86070c141ee41bb837602aa171c1430522231c185809c847b07541ae824e82f309ac09f817880a32a6c253805106060b8a11bc4ed038a0a2408e823d046d139e09f82eb00a21af2200cd0317ae256c00d8bc30cfd066e2c0819a86bf175c35885310926139a17fc8ab083631b449140239886378454d84db00450a9e6f086f50c260a9a146cd03181213ea145c2d305c1034602a80d0820f041c06d421b9c4a086a077c30101dd0226272808911b20e12077c41b013903b620983dc8047340c6168a93150a008c076828d153a0bfa011cd03150a008c00d89e1173a03ba118cc2d15262a54621840081df03bc1af408d95320a2c0e2801f004208c4575808c8a3730b44ba8a928a2f012c3d582548a2b20d405b45099a0624145e58b0111ca265c57044fb988e269418e44f784961b62278c41711cd139e2cc85b489bb29fc7188b5106673a7c18a815706ee0cca263cea9068d117e41a88e2887b20344f18c56825730b4549812b179506e662389970371109e19e87ec8373311c18e88e503722f2a202c33d05d110064bd835e82571c3434186e5025616fa1f6cd03120a25dc5e588a506850f965378e99066b3a7418a836b07160cd202bcddf00ae2a6a1b5cea90f0d0cce75483ec85cb0cf404842d9853a3af426e42b794c60ada10dcdd31c62055c0ad851316e638e43998a7f04350ade68b8d2115322ccc61389ba84372d4c537821a81ab237420983e48143028406a813f1829086e7608e9d1d5a086a138cead05423b0c19940d581aa0fd419e888684370c4c22f4045834601120d6c13f0522171410d40458522011206ac0d509e1036e718851306d5035605081ad08022a8c54c8725027e035452580db087e02ec3108a9f13a6203421e89a104ea2b0a06dc401153203545518a4b09ee2a840d6830515361c94138813f01b62a7c470895f1502274c4068b0f15e624842d4843d022a26843da8c23050e238c1e1840505ca220a06dc0a1098d035627b82b70142350c4968c43033a13dc65a81010da603545ec8e1d09f608342008305035a396419e8dcb07ea04fc2fb8aa315321c9454f8e9912be09844e98e3101b60c2c1848ac281b710045518a4715422a643928b0f0142350c4968c43033a32d408082d906ca38742868513153618dc7548ddf04e204fc48284271d723aec4a781f909ce036c281c4e50b5113ee05084c689ef100427b8aa30f422a7a27bc0a107ea04fc2fb840115462a7c3338a4718a2139427341ad8142100455188d3051e04fc2fb892d152a2dc45358a71060a2a6c54c872504e213dc27d81ad01760adc54f8bb113a62034088865f03ee2b0c3a78275006226840bc853b07ea069c49480cd07a618b4003842e856f02ec050813f0bee09c419e83f503f207dc0fa8ac3070e00c448541ad89ee02842008aa311a60a3c4968a95060a0adc19e8a9f16e22ec432f89d315e6292c4708a9b15321c940058a17134222040d6855d11c6220c21085350a361a1a15bc0a108022a8c469828f027e17dc4968a9516e22a64392833d07ea182c0058a0b142e22040fc81f709ce27241c384e5056e2a7c3978b4689f710045518b7109f61e8454f44fb81421004551813f0bee0fd427384e50a2913de05084c680ff01fc1df838881572a6c4a680aa89e30cf445444eb890222a2273c08303f20e0226fc29713d113762e0829b0641134e18182e6899b1a8434d89a086a31d8c5eb87330f0638941548b8306a1131e331897e898b3b0474e829d1d5a0c8475e85c1053512f646188c11696255a256c8f10f690dae3b0836a891729d4551446f91ee3b0a08acaa1022a11b42084351854229fc1a8445785360a82213c8ad14fe040476480850766332471c8c0f1c4a2f3456542ad855a26c2200c0a10cd10fb63c3851687672d4c76085cf0ec629bc3998e9d062e3ab427b43ad8faa1b1a1d5cec90b9d0e963ea87e5155d0e8e5dc83a316290e864c48a1f041e2abc3ea84b8872320d42a1438f8b823af4191890d18e50e3631b875687173aa45508ec11d863ae475d890d1d5a11b429e436b8e660daa1a9c5130ec62e0c1b0835286f324145ab4147920a051a1a2c78706890cd6154833486a32d4c1a8436b915a0d4a1b4c29b06410d966ef8a9b0c6e1d721a9c78314fe0aa45a982a106a33b0419943478e6629fc3c18b53068b0aa4760833586420cce2e7829a864b39341b443238f263afa18bc5090f090c562848eb2862728bc3c2430f9c7a1d92183c6a30e950bce3a3874a85c31a8c3a442db8de61d22154cef30e350a76779872685373bcc38e429987fa0f8a04ccc6f013109e62608a450801099e3968b7884a30034600412d825a0de2108c4eb042103de07b8a9884871a5c294422b8242) (ReplayFast.packedGroup 6 0x4a4103873501122a7c4af8a7713a606f45498983171a2a1c0738531025e12ac1ed86cd0132235455040998e6a29dc52d8c87152a1f6c135813f01a202642f084e9023e153412681b0813302642fc40d1952a1f6c2eb80050ae6104c0684207953205020fecdcb1bd217ac6f0867f0fd632d2044ca9f011107ee5498a950bae0d7450f898912ee08b4346894912a216120e3ca950fb6175c5518a4514ee257c2aa8731017d02265508089082e0884171412595c204941f64089838e04a40168089025200e455186ed0a0a2a6a0eeca9515c225dc1df8627133d022604486ed153600e45518a45152624f409481dd152a0d7422f41519482277c1684089838e38c472c8a93152a25ec0448c43185a0abc37680e5165a387409481dd15360d742898dcb0bda32d418d86d31a0623b40a888cb063a374c25088ad05c21d54382850d0ec229fc1bb87db0bae0cf401c8aa31d522fac3c38a770a2201e4760829d05420a6c2e08ebd1d5a3a6474e4079952a3ae475d890d00f2263c4a8890082273a7418a836b05523aa413840ed822603b20eec1411531071e0e381dc819f1e3406741dd82522a540ee80391526175c3768a9b0bde157407741dd9532050c13583ea838f0a442a740ef952a16e43ed835d129a2a8c53e8a7713a62e344f583390a62082c2418406811304a4044803915461bb42828a9a819f04ec09c8a7f06ee0f92044caa1019e077424e812901de2a6c549833d082e0c0c17281c707e60ed41488ac702b214ac141881f023226d410388650111033e094803915462a4c54a80cf10162a62067caa115261bb454d8a95025210f401c849d02b208445518b3d04de202c06741a996de1932067ca991542259408e8289067a13b45b182370ff606a40fe81fb019e0e12198c94306e50c0674e838b1d5a0a74190838f05350ac62098301013909ce29f8254846729fc1bb8e3116a624143c3823305522e441398320842f056c53f8b2d056106c65538217021e06c2163c15d0f1a0cd215aca7f05630ddc5f5834484e70a6c2e78b2d08dd00262098b96800f2a643928835067a24e44a1894507c6108428088b9001216b444885a7107e0f0c52a84490e121f0c487800681c3012c52389a10a2e231407083c111dd024e4af8a7d012508d654f895f13a62a64523891b0cb216cc18f422d8a3a2a520dfcdcb1ba6377c5a680e502b629fc74c8a9b0c6e2a643218c2d0bda345c18383630e0a30c40ab8733152625ec7188b53120a0dac15483210536173c7618ead1d3a2cb422e822d037d072e7188e99153e2a8c48688c91d521e0c59684c483832f8c1a841bb95420b3c2538458836f012c51a419b85122d8a0cac59f0c4a1742094c26b0db903ae54f8bb10cbe2682074c11d09da066a05fc93d15461df424385391341015645c83e6807300e402a8a770a6e2a82049c2b504b101565f0813e80732a7c1a580bf15360b1c2828aa1007203a421984e3039500e655082c701d60d2c07480bf153200b43958a9300aa2a5462f803880ab127411a83490766050c016872b01260a441988ac7081e09cc0d28861032a047c02a843105ae2a7c52382b108c503a60a080eb017e0b1c1a5802d153620d454c8a9f148e03a45b340399532296c54d883515261d9c39581290fb600e40dd826909d207040db4403868630a40ae43b5928a0b921d9c4c909b22e4a1a5c0bf153620d41638a9f13a6257c4918be08677258c52e4045827e01120f3ce310a26079a163caa10a6d02fe37680bf027e0f1205fc0eb005a03ac19d8a93058e2a4c075833b017e2a7a163ca9f058e274c4af81bd0946291c3e7834b08c62a5421480530522107a163ca99051204fc41040bf828a1ac435784410d52274c4af8a4713e6280c3968a991542129c05f811d0a4a2a5425782890a6217746058803058e099c521434b8f7630343528542867714dc55042419a5a34bc32082ab0f021d1211eca37114629220dec6b1107a26fa0aec78d12d504ee2898b828273144c3b140ed821e04ea075c14115322a7c4e98aa10aa2372c61685ed1a060a2c1698a93069214dc4af851114ee155c76480eb1536377c31b88350c220d3c620882b103a24147548a5d196a0b5435889ed199218f468588ed18120a343aa8759169a30c43a08a9518860d744bd85d70fb60abc72c8dd301ca0e340768e3102b601e42898a7f1d320ecc71c8e251c3a24f44ff40ed952a1f6c2eb846306f62eba075c5570aa22a8429b8a77153e257c1a48a9913a62a4c0ea80eb106a0d3c620829514ba1ac443d886d07a6200c298815d04fe237462440eb95262a7c2a88aa10a6e155c5728a77069213444e9826b037a2a8429b8a93153e15442ab855b15321cd40758a950fb604fc2eb81d515ca29dc26889d314b616e427489030a9a03b418288dd0d9a09fc03d8531042e200c09c877281db0d2407641bd89c20d042098051059e319c3f88c6d04fe01ec5b3853101520ed4401804907a60cec194415d837a2a5209cc1390c4e187a075c53703aa2b9453b895f069213444e980eb08062d9c52e823d0d62100c5008053153214dc39a895f13a6296c2208c4911ba09fc03d834b0a62085c04d88030d861b2c0ae8815048108f6028823c8ab729dc4af84bb1909155e55084330681090612088f481132a4c2a287bf109602242fe440197ae))) (q (ReplayFast.packedGroup 6 0x2d3414583630e0a2a6c31b8c310072071468b8d0b1a422a4c28d88b30dea03941c68139004607445518b7114e229ac54f8e5903a63b2402d8159137226a424e8565148a28f470e8e25027629fc1bb8e9901ce2a5454d8835129a076c56c8a990b72274c5518a7d14b6151415c8ea900f22d4c02980ab0f0e095447285190686047c614878d02ba0e2c74e829d1d5a0c8414d85c11d7a0e8c05e80330eea2af2073ccb51d522a7c6e58d43185a17b468182d319920de44768bd9017e377c5a68a9b0072071468b8d0b1a422a4c54a897b0a36310c45986f501ca0e34712813b05160d8c3828637186204e472c8a7f06ee2a6448284db1852057474e831506d61e3441a894d004626a40ed89b915b2274c0e88aa301ce0c0408b820b0bce229405540e79cb230b42f68d030516372c6a1836305a633241bc88ed17b21c1401c81c51a2e342c6908a93152a25ec28d8c4311661bd46e9870713ae055409c87331532241426d87171c4a04ec53f8b530f0e25340e88aa3153e29f42c58273045a25dc760829d06420a6c2e08ebd1d5a3a740ae8c03053e170c15540d1920a04a45518a451c3a389409d8e9914fe0ddc5518a451c3a2a6c68b8a990072074c54980e7154628f454a883513a62a642a282b91d520d1c75d898912e20e9406883d28253159445a8e1d1c4a04ec74c812794fe0ddc55188b51c3a2a6c68b8a990072074c54980e71546230c54a883513a629f454c854502ea0a5c15c84411d5219741a38a1f131202f41d287c509d207a463140e7996a136c61482c681a3092c27440bf807207340e7849880f32a643e887d5074a10bc1d881a080a72a544a685450ba6164c1168b848047396461685ed1a060a2c6e58d4306c60b4c664837911da2f643828039038a345c6858d2103a22a8c54c8a5b153e074c549895f13a624643288e1d1182016c461850d00462a6c1068835027201e461685ed1a060a2c6e58d4306c60b4c664837911da2f64382803903a6071454c81d115462a7c48c8e1d0a1a008c1068139153620d452d895f0ca2230c02d88c10f9229044e98e591a2e342c6908a93117e146c45986f501ca389409d80530a8a137c15c89e713da2924201809880f3180c0f1874d13da090465a8b33120a18f40728bcb1c4a0d0c09d8c2902ba0262029cd43185a17b468182d319920de44768bd9041a00e40e28d171a16348445f851b11661bd40728e2502760a2c6e583630e0a143409c8e591532074465a890509b630a40294023807207445518a9f12be274c17f86ed007230b42f68d030516372c6a1836305a633241bc88ed17b21c140e981c5153207445518a9f123238742868a5b12be1944461805b1182274c72c8d171a16348428d88b30dea055409c8023052e12f4251859d0a3237841538ea9023e389409d809902ba04fc2a680891d320d4a011cc2d0bda340c1458dcb1a860d8c1698cc906f223b45ec87050072074c0e28a9903a22a8c54f89191c3a143468b8d0b1a42146c45986f502aa04e46e986ed14b6257c328805b1cb232d448284db0e2e389409d80231b96350c61685ed1a060b4c664837911da2f6401c81c51a2e342c6908a93152a25ec28d8c4311661bd40aa8dd31532241465a84db0e2e389409d828b06c61c142868139153e274c0e88aa312be20d430181e313da090403c40238046057404c408997722bfc09389970e2901e604c8c0302b9014e0ae8098807304a4029802d00a600e409484b5153d014e094808900a600e45518a9f14ee02142828a9b082631b2029c08900722a8c54f895f025229dc4e981bd185a17b4681828b05a63b246e58a9319920de468588ed0eaa014c54d8ddf0c6e31041a787eb106a078c4f6875d154212ac3578cb5120a18f41468c09169a30c405f824113d601e40678e1d17c6034203cca9f011204a405f80391546274c0298a9b069e1abc53b895f037a27ac19e8e310c6e377c6e58c2d0bda340c14582d319920de447687550eba342c3f58905196a18f41468b4d18623aa45508e59152605447648a9518860d740e3897b0bae1f6c1578dd301ca055c03c821681a338c44828e590a261d844568099165a03945808bcb1a2e13b40d640cf93a62a8c53b81891501026653f8098817f014c54d86371bbe372c61685ed1a060a2c1698cc906f223b43aa875d1a16022401c8aa3153e257c0948a770fd6241465a863d051a2d346188c091542396454c8d190a462f2c580864901ca372c6e98ddf169a022401c8aa3153e257c0948a7715361fac65a8d031d9230b45498a95188625ec33f8c29017e38c40ab815b08ba0dc404cc377013102fe0728e2715360e344e98aa31d920d7c70e8513019d026674c811280a72a7c04c80890252081c19e80bf00722a8c39a89d312be29dc550813f0522014c20982cf0cae2aec546879d026502fe5508129152600e40448a9f040e026454a8aa3101625ec6168c43055e372c6e985ed1a060b4c664837911da342c28d8905051a1c1c14587550e0a275c0ab81411a2e32d419e84131c6239644e9895f14ee3b241678e990e6602fc2898129152a1f6c54985d712f6310c0448a9f13a600e4551895f1a0629dc7648c2d0c6e310414a887103c627b41ae81c71d5207741208e1d03fa070205fcde11bd210040ad8a7f02262cb452280bf18da297204cc0391546) (q (ReplayFast.packedGroup 6 0x27465a831b0da60b74414849b17b2083445686371bbe372c17083630eba14343b080791cb229fc1bb833d001200e40e981c51d32053454a8aa31536274c72c804b106a1d9c2b18d431532213435287e30ed603947548235165a2fac4aa8e9d0c4a16b40f288811d5a12c40ca844f0b160924761809907ba089429380bd08f215242f180ab0759014676482590a2638c402b8e1d1a8630b42f6831b0da62a4c16e882909362f6410688ad153618dc6ef8dcb05c20d8c3ae850d0ec2396401c8051038a2a54004803903a62a643f180f70dc502ae38886da80f300e40e2805715362a4c7188e1d185a2a544bd809d196a310c4828d431992058c0728e251c72144c54c8d1709b630a43c583250bda0c6c36982dd1052126c5ec820d115a18dc6ef8dcb05c20d8c3ae850d0ec2079c1bb8e59017e3a6474f831506d63aa403c409d807207140048a9915460274549803903a615144ed87c70d2e04b454f866712be291c51c8c890e060e9a04ecc2d0bda33241bc89051a86396458c8aa300122a7c523866718a213942898e3100ae387461685ed0da628b45ec820d115a29fc54d86371bbe372c68b8a990c860c1c1b1875d0a1a1d8474c836113b60cf401c8a93152a146c5e681f903ee21341c180e5128a10b40e5859f080d026618b82d880b7121c02582d70d4a038419e4057807207340e7849880a33a6454f8977098d012671885131159008e02d8aa280132a8401c81cd039e002401c81cf039a1ef40118ea9007201240e88aa3153e141402840239536104c19e83dc80130cf402b8a9f0046012401c81c515320cf40e88aa312be29dc4e98ec91a2e073c0e68e591c6230b42f68d0305160b4c6e58a930326033c6208505106a32d416a8e1d13ce27b466489051a1623b428982410c7a0a34690875517961c14580850d02ae05544568099165a039446e8009029614a202bc8f3153501564068a45168d014601c81cd039e1ef402884170139014631b8dcb0072071454c8c2d0bda340c14582d319920de447687551a2e342c6908a93153e008c02481d1039e07343de86ed0eb2377c54a897b1886146c459831d169a30c4221894503f62a8c72c8a77038e202c70e82af1d32039410d4049809200e454d81cd039e1262024caa10c6e30b42f68d030516372c6a18363153e00e40e88aa3009201446ef875d038a345c54c802305a62a4c4e9895f106a27c40688a9f00720744551804902b220d44af89d315f62a4c02a893d101a10f45228a8b10a22ce42a4817902e22bcc0bf81a308ee015a02acea90072071468b8d03153e012402888bf188630b45498a9512f6051c6858d21039a073c3de883513a62a646a18e59067a3a6405580e516660a7c45282ab03560152055cc2d0bda340c1698a9312f6051c4768bd91c3a08340118e310a2622b431b828b1b960d8c6ef875d169a30c43b18a7f06ee2d4c3c38835153e00e40e88aa312be274c0e28d1715322cb40558e9d0d063ab465a8ec30a8a090c14e82b914d629c4190829b0b823af475c8ebb143e243410780bd131e125c3e283ad04761dd413440d19d92142c4a98b19196a310c2a382dd0256126c69081b9056e2d3461880d10d5a257c4e9893d101a29145458b390a9205e40c284f281a33aa40684057970e2852028c039039a073c46e8413067a0f72024c04900722a8454d81cd039e2374028800880933aa402b8ec9106a2a7c4e98637185a17b4681828b1b96350c1b182d319920de44768bd90e0a01246ef8b4d1862342c01c81c51a2e2a640e88e59004638c4549890516322a54621851b12f622cc5308dd301ca056c53f80d1127a038c1558cb5046229cc22e833281a3372c6ef8b4d1ba603940ad81571cb238c470e8b2d0a26137415a8c290112006409240579b96350c61685ed1a060b4c664837911da2f640248ddf169a008c01c81c51a2e342c69088bf0a362a4c54a897b188622cc37a8dd301ca056c31b828b06c61c1461881571cb229fc1bb8835153e274c54c81d11c623aa44828e9916a61e1c055893d01c60aac65a805714e6172422e8e9f00f102fe718840c8157387459685131d3a3ab4761829d06420a6c2e08ebd06463ae475d836f131e28343c58c1f073d01265508905027e00e420981cd039e237472c8a930b7622ac1588ec91d52350c61685ed1a060b4c664837911da2f6401c81c51a2e342c690883515322a4c54f89d305562ccc6e58dd30e0e008c28d8a9512f6310c45983430e2e056c14583630e0a275c0ab8541094e0b3c0e88e31015620d42a089d3094e0b3c2a2843d10ae2cb444a82b5065e01245dc40ab996a08c422e82b517723a640248233065e225445b40799d5a3b0c14e832105361704191836f0a25016e27a80510fe1008e5498039153e008c0e881c500b62a6c03c8aa314fa2a640e68a77171a14c429583da80f32a6454a85d70bde1574077405b838a073c0e681d111ba2a645518a77150e104c27c4053954606a43284023804600e40e28a991526014c54d8b191551014e01c81cd039e2374209809c80472a8458c80bf15362a7c011803903a22a8c5388a6b1b96350c61685ed1a060b4c664837911da2f646ef8b4d05160d8c3828637186239640e28d171a16348428d88b30dea03941c6813901a2372c6a18c2d0bda340c1698cc906f223b45ec80bf1bbe) (ReplayFast.packedGroup 6 0x29dc00383f10e6a2a7c4af8a4512ba12dc0238a5914aa2644323809b176a25043e0804a80a3244437f880700f2123c03d82ac80972744151404780060d5400384250c0d00e60018aa103a214da01ac36706c900ce13d8364805b000c603800680072a8c01a8a77000e014454d8039000600d454f802d00661aa4551895f05f2012c20d805515422a6454d841b008e02342b78ae50c3501564138a8680a300d4019802d0d522a8c54f895f04b1012e0168a9f006600d400180071526012c4ac8a9a80972a543ef85d70d522a8c4af80b707b20d3c2b1894d1082210c4e5850709260dec3e4402d80962a840cc804b153e2a8c01a8735000624644af8a5b190e001c1f88aa113922444016404b806a00cc0018a9f00962a6c549805102822a62028ca950bae2a8c4af8735171a1f6c2dc898300e22ebc3e489470a6218a451e89ad069d012e4ac80068067000c01a8007153e012c019865a8097050c5854039806a000c25a8a9e806b09ac00383f1067a0f7c33186dc80670d641744003953e000c00384170ab1000e0018aa3006a00e40258a9b12be29dc00386a905f200cc4d387d70e7e1cf452f404b952a000c55180350072257c0038a770d5200cc4be8843148a210429988bd00962a640a0404b8fc6257c4f885630096181439b86790bf61bf40d388388073001c02882f105ee00e2028c00707e2110a025c9f10d2e1a442b0858e807304fc56140359732001a019c00700660fc41724033954600cc53b8039152a00cc0018aa1009600cc001803915362a7c28a8aa115262a8c0198003152a175c349803480972a6454d85630fbe2a4c2eb800700961014003404b8d5227c41f88a9f009627044098305067a2dda025ca99038a1da201cc959000d00ce003813f00660bc417b8ac280670cf400383f107bd000e0018007067a2f22016c423084e064c544804504c5000e01c8aa314ee3a6401c8a9f00062a540168aa11546001c549853d0f7e014454c8289038a00cc54c8aa1038a04745228a930bae001c24e82f502b2257c4c0804b05920f8422c85a1124e0152019c4ed1652064c261830509560b12016c007154200e4016826b00b62a6414481c5158e3b2461685ed19920de43698d0311da342c28d8905051a310c5498a9512f60abc65a8d1914da375438382e106ce1d0c4eb8601012e08dc08e813f1d5203a46ef808f1cb2041c75c8aff00f200cc166844d0411016e01c8aa1153e2a8c0018a45000e257c4c08a89067a016c0038b9880b7016c5498a9515461cd424381d90a620f6a02dca9b059e319c195405195461cd462d848703b2063a001c039154629dc74c805b007200b4550800707e20cf448880930a2638c470e8c43007200b45498a9512f630b402d82af0bda33241bc86d31a0623b41708d0b0a36241414683670e8614343b080071542014402f804906c2377c54d83f1122201847648a89196a2a7c754835d0102023c045800312ee396406d4093953213b408e8289038a14d40ff8a3f0336025c03c820304020aea045cb9d04c619fc11b8d16810338747188e2503ce044c72c8b2c80f304fc532810d049e01041284061806a2a8202bc43700ad00d6003848d144e127454481e105ea0fc419e81b313660fa437582630dfe10541e781a50aee20e401a81f300ea10d202dcaa300722a7c4af8a951542001c549869f1016275454c84ed0512071402d8b29032612a418282c480b72e640034057823207340a4405187e224441358a89059e129c175841309ce313c1df8081151e0cfc0458061049e236c4994039807204fc135825c80972a640cd811d051208dc1964039800e198c1f8833d07bd002631589490d15001e00381d10071001e004804b000e12d454f404b800e002401640078072074401c81c5009600240038a791531012e01c81c5152600e40e9800900ae2a6c003807900a2012c54a8aa1153e2a6441a8aa30ece292c2d2893d101a021445b89d312be09643528c2314e2169c4d0876f0a762314278850f0f86026c3e9831f0872241c36a818a809700e40e28a931546001c03c803903a6002454c8aa10096105c02d8a9e8097015c54d8a93154600245508a99090e012c01c81d31496169449e8a9f00b61a940db8bfd1636268428b8a3b013623c406483c1075d014602b8a9b00122a4c01c800700a22a7a03ccaa30012001c525803900f222d42b240798072071409f88ab00f239644828ea900123b2402b8d43185a17b466483790da628b45ec8a951886146c5e6884d037d01e654f80571536001c00480391526014621e880d154624f441a885313a6257c5458c230a922a8424e8a4b03a607d40bc81ef1192244c07581a3033e11dc14384ac800f2c6454f8039038a387402b8a9b0c6e377c6a18dcb185a17b46218a93152a25ec0288aa30012001c2578093028e1b4c17083630eba1434664851b1052126c5ec820d0272241401c81d304c229c45238e590ece3b2454c884d09160394712813b1d32049a028c051038a00e2028c007152600e40e9800900ae2a5454c8a9f153620d42dc894d1546098452389b91352122c56c81db11d204bc0ca89dc800f2c6454f8a9300a2015c03c80090072071454a8aa315362a643f1800680a3015c04e8cb515262a6c551807912be20d42a0805100ae2a6c54985131c6238746a18c2d0bda)))) (q (q (ReplayFast.packedGroup 6 0x87468b806d00d2023e4c38417188604044428c4706ce0d9403d803b11f901ee4e782d3130e04044428c471b9618dc41a8c85169a332403d8c0f0e662f2c04e8b010181016602e8a5b0e5a00f419e8003014209b45508451010e023c5508003014209b401e8a5b010e0174229844d16aa38c408c80570112016454f895f027e09b401b81a3106a32140cb802b01060fd4066408f849e0434046826300fa27d2046c037034605e2043c10f015e2a9a02ecb5514b638c408c805701121cb401e8a9f067a257c09f800304da2a842b3824f059a22c402e800304da15ac15280a480bb016400c81a301f6229c02382790a061fda023c1a3000600dc00c8a9f12be3a6401e8e5916aa296c718811900ae022465a89cf0142340c16982e1120a04fc7548aa114b2372c41a86031056321403083d719920b540228e1d1a2e23b44428c430a260b2c3aa8c0f04822f2c27d8b010e0a055459288ad0e6629fc04e8ae1008e25fa02ccaa114b60b3419e803d00060284136872d04c60164205841500ba1cb45508a5b059a2a7c19e86e712be021c26b405d94ce01741d74087820604fc001826d034a020414082468103040c260800304da2a84556846501fe2e040bb403d800600f41fa40618db605e454f88a717fd00f601e895f153d00f601e825700ae04fc1938061153e000c550833d15ca020c31c85c5018e0f1a030c0030142340c65a89cf05a6015c52d80f1007a0c9c16a88ed039a041c6e582e10eaa071468b88850eb2332441a8e5916aa38c408c8089120a3aa455080870c4202441f18c43084a303c27d8a9f13a62d9c19d81bd0f5a268470e8513164a08344568e9906c201c475c8ebb121a14244c78c3b009100f60018a5b16aa38c408c805701121cb46a1892d11a6310c04683591436281c54f80030142340c65a89cf05a604044768bd9106a071468b8905010a274c6648c0f1796034400180f10c6e02840e681071bbe32d44e78d0305a60b846e583630eba2d34309836d0102180c2558443039e39647548aa11d320184399803d006e00c446d809f059a02cc0528ba3115a29fc04e8bb915fe224c441807e811b000c469828f14b6110c0788835039a2d54718811900ae022454f895f067a1df40058083168618e405d80a30776112c16182be8113000c0508d03196a273c1698905027e09b43968a77142e2dc450280511a862a54621887f132a234c3fa8101106a1f2c68b81cd11da09ec5ec8a9f01e2372c4e9870507ea110c09c8089006205e40c28cc9181e2f2c0688003106a07343e588d31a860fd4221806100620226173809f0015018674c81cd1cb204fc7548443020e04e40bc817d030602e46ef8c11033e068c0c08ba3009602fc6e587330c6e184c1b688ad14fe2d4c3c3808b06420a6c046808f0112018447b40b98172236a09cc11103e207cc59c841918f903c61fc8b9a815b0fd41c04095839e01dc1ab8094814702ec2224057953e000c41a814d04da2d5419e8141152a1fd402b8a77142e13ac0054057867a000c1fa808312be20d4051811915422d543968057007a274c01d803702720f1c54b863909ca21a442c81ab11520a1c240847d0159015e001826d029a050454a87f5067a0fd402b88a906160c243de812b0d29015e550805681af02840e68466815b03c413140a38006028c0e681cf07ea035a051caa100060284087814d04da1cb455380a3015a02bc0a4817b006228545918481086a116423f839d1239052623b8473082103c655082c901e211820a3cc43152a340c0688b330df60a7c3534099981e02620a0c33d07ea0242063c003006e09dc550804d0199019e4d087d680930fd40418e1d04ee25bc01f80c71b9605540248a7f013a3ae475d858715fe11a44fc806701ea03cc26b82268273274c3eb88cf10a904ce5508c7913a62482092c83513b60492097c30705c2190c68182d2825709b40068acf00ee04aa096caad034a123c36d412b813626f2094c14516cd049e5898c78824b143c44141198006028413681d11432282450e8087153e274c08c8003014228745048a9f13a6203459c8ab48233045c04184d107ea08541c3411787ea225a089c08304fa135c10c40b7964a02da033c92b0de2019c03580c68183184c0604107910e134c22140f78a0a03dc3568ac481ef257c4f8850505be1622038cb2500e1038614d80e1011d03be0e987a50bed03ae5d480e481d32b4c44140e78c5e0eb2072ce310a262f0205fcddf182202fa070ce9911ed036e17d82da81a3037c53188370de9033e26a81a480c3018453740b7915a02da05fca9b0c6e01ea05ecb3300bd01c63998070816f1ccc53f809c80c3018471c40ab85ee0f7a04ecb530626022c046845680e322b43c18a7f01162d4c0468368805b1fc43f0400380062a640a040078a2601c2001c003000e2a84219898a800f001c558802c8133037c27d407586ae073c03a40978bda0de2049c19d0b21023e76183aa811b3b041d5408b9d920aa2040cc31061d01ee618876080e31d7c3b1406197ae389a02dc689152501561d08a9480a329dc455404b801e0942023c35d152900e61948a9a805b00b4001813f078900b6550800300722a7c54d819303aa04fc1aa8a7712be001c1fb84d107e2074454483410876208441a82810526078c0288003154207441a0802d1526) (q (ReplayFast.packedGroup 6 0x3a646e584450c6e142c1b1844b19921d74161809311da2f6410680711d723aec4a5846b09ae0afc05640199d32000c0098b5500362b440028057153e27544af859d0d7e020c05684e50cfa20d45508a9f12be00144ea801300060cf4041811900361df41fa863907762d5456880ad1392248400c8003006e00c400e8262803339645508005153e27544af892100ae078c00180a11a06064c43f8d170b3a1a5c664872d14b6004c00c8c430126221454a833d0106046400d877d07ea18e41dd8b5515a202b427289c914821ae436085131c3a350c09f826d1c623aa452c8a55059603341bd801f19920bec4768bd90efe00cc010802b009a012c147849510b21d1412581de80432bfc5ce80bd016d007e00e83c7009a25fc14788db016a002a00ec003014209b40548115016a236a00dc00500ae2a7c4ea895f0b3a1a5c52d8aa10e5a006c41a80030142340c0028057153e27544af859d0d2e332417d81930d3621fc68b8a070d7e087c52d801307ea0d6462884e5152e0eec60f898701b6350c5ec83670d42081412a816102ca01fc74c8e590106144c70e813f04da04647188ea915421cb449081ad1886024c4428b330e862c943998049003a00ec4ac80cd00be18b405b84b915fe0a3c026401d800a015c54f89d512be16743608a5b0026144c70e81191c623aa452c8dcb05720cc40aa8055016d006e54a8019906a24840d64013800a2a7c4ea895f00ae04645aa8013000a015c54f8003148a27544af813f04da296452a8a6b00a2265441a8a9501e20e444708b3f0da21b1436786bf0a4204942d1877501cd004e2ce84cd0fad001654f833d12be00140098003027e00642bc801b07f20af442d8b3e8037001400180a1027e00642bc80130042007457f8b5514b638c408c805701120cf44af8e591a0632d44e782d3120a3aa4550872d106a274c642841919920b54476891f008a310c60780de8033007c0098021003a2bfc5aa8a5b1c62046402b8089067a257c55082c9007a396400180a11a0632d44e782d3120a04fc1368ea90e5a00ec4e981690b3a2c1441a8c850efa248466482d5003223b40228631154e006c442401f8026008400e8aff16aa296c718811900ae022419e895f000a396400180a11a0632d44e782d3120a04fc1368ea915421cb45ea81770222274c41a8c850832248466482d50d7623b468b8885008900160098003027e0cf400f8a9f000a00ec1fc80610579001641a801f0e5a2d5452d80571c6204640448013067a229c0028021003a396400180a11a0632d44e782d3120a3aa45508a5512be2bfc5b38c8503c6248466482d50d7623b468b8885008a291440687d90832238457981af05da264c238866a808b372c4e78d0305a60b843aa83c91c62387448f83bb1d32310c48a8c0f0eb213ec10680b6803f1cb45aa8a5b00ae38c408c8089007a004c19e88a707922a84010801d0006396465a8905014209b46818ea914b205b40b58a9f1d32257c57f801f12be0464001826d02d62c143be8057114e16745aa83f9057a076445e8aee803f247c31883bb05962a9c621891500b2006e1118d1680332a7c4af81d9117a2bcc298826702fa0992009c003002600c401e813f014209b452d872d01060fd419e80cd0036007c00180a1153e257c74c801300620b2c1fa808314b6144c3bf8011001a39645aa8e310232015c0448cb5120a04fc1368d031d522a8452c8019034600bc0208079162603ec182857d1886229c49086bb032e345c02c8eb908aa114c023401f807a000c0508a9f12be3a6413680130062020c1fa80cd0596296c19e85130efe39645aa8e310232015c0448cb5120a04fc6818ea91542296439688a7003e000c0508a9f12be0cf409f826d010e098c03480f5144a03cc0328aa7022610540b58080803f3ae400f810f04c605bc11b806901ea289407980651886345c089841509aa04b402c401b8db6029c32a806901ea28940328113082a033a009c03d00060284136833d003601d404a8013010e098c01b83f500ba25fa009c01b0026000c1fa8095067a00f401b805d12fd004e3968a5b00ae2d547188119011200f454f833d0036004c00a8003012a01d43f780770d02026c09f80fb114e0114131810f003d017654a80150fb604aa02ccddf020222144e782d311da0b846e5883510561d543ac824100f501164af813f15420a54253806d106a180c642887b04b60a3c227825280372a7c74c8003027e017402c8eb900fa00640d1808d01f6043412780bb0036104c20e401b914e000c0d180370036257c72c8b5514b638c408c8057011232d44e780a11a060b4c17089051d522a8452c8ddf008a0cf45ac40459b9620d44158c8512420b5402286bb11da310c28982cb1a2e1d54120875d00f501f602c8eb916aa296c718811900ae02243968a9f067a257c74c80031cb232d44e780a11a060b4c170890504da3aa45508b9d00da377c00f810f021a2e8c131824f00fa08dc1668d1700c61b9c047406d9542319c25981ba803f2a7c4af811916aa296c71880570112000c050803d027e274c5ce8eb9067a3a6472c8cb5139e340c16982e1120a3aa4550872d1bbe01b400f8a8901da372c68b8637106a32144c3892118f21d54621875d00f6144a036cddf01422e744e78d0305a60b84482826d1c622e8c131807d046e) (ReplayFast.packedGroup 6 0x9540b08165024e2a5425c83a5111e24e4004402d800a00b2065c27703462f7a012c025070502860508002818f031c13140a7912e029a04bc097028d012604180491545030626880c0818b09b406640c3904601d2032c34d00c9006e00d800280e7015c2b740678aa621a4176406589ca234454b406182b21fd202dccc9003201ca02cccc90032340c17d40578142000a00fcaa3004229dc06186b114ee09dc0108a9f12be274c00f8059153e257c358869f14ee00640108057153e274c4af86b10d5e1a7c53b8145003209dc0108af300ce29144068a7b03a61cfc24985a9167225cc5fd806501922a8423d806080af020c02d80570e4208fc2408b8880af124c2998ad103c2020c1fa8211067a2724024863904c61fbc02b40598c062a84255811d00b2074c3d484930f2e1c840f580c910ea21e40b38831045e116439789d881872a6400f8a9e807b00f4551401380262a8a025c04b154503061d48aa280a301445514005800a2a8a05fc129154502f60338aa2817713a455140b987b62a8a05ac193154502be55c8aa2815b147c55140ab8cea2a8a053c3cd154502160428aa2814b2d8455140a38c062a8a04fcae5154502765d58aa281332d9c55140958c722a8a048c9171545023e4d08aa2811b2654551408b8f562a8a044c4411545021e2238aa281032304551407d96e22a8a03dca11154501e639b8aa280ef1cec551407592be2a8a038ca41154501be5358aa280bb29c455140598956257c53b8145003209dc01087d70c42130404183f50426016c086833d0a5e272402482630fde14b4020824f00ba1b2202bc3b9077a016402b406d815230e2034c30b0eb50096054802480cb259c11f822a80c30474133405f89262a8a02ec4c10a3e02d40e4405b84ee043c2b487e7042501660d182770912157c142823901f1015e13b81430ada2d0200fcaa312be007a01fc3d3007d015614787db1335014600284470ca500f602888bb117a00f4298805515360f6c54f4055917622f401e853114ee226c3668a9e8087024c58c8c42807b233c021800312fe2a7c4af803d14e229ac3e58359039a160c54d81c51532001407881d316d2117c45b824b125a234c6108abc80a30d6400188a9000609b4021830b0612236c54f86dd167a2a6439a800514ee257c2bf400b9d52002a025ca771565012631c80d90a3d011e0658a9a808b28f4551403f80b6216201ecaa303a607142bf8005153100b65518735003a23ac31c40299546193c31081d30e5a00141174025870e00fc533899c804709b41bf80c28043008401e800309762a7c1aa8823004a011c4e989c30956074409f89b705260a0401189f1030a063454d8aa1110e0b3c27084bf07de0fec04084588047000c010813f136e0a4c3a08a9504da1fd41aa81d1007a12ec54f8823004a132c02389d3138600a440680230f6200b449f8a010532110c54d840b00962a8427084bf141e133c59c81a5058203a2016c04700461ec401e80030e822a54136813f0fea12ec54f8355104600944e989c3005220340e88bd1005a012c55082b306b607541fc812b168900b60018029153e203425d89d300422f4409f89b705260d540e88823004a132c1368a9b110e0fbc1fd81a517e2130425f8aa0804712ec54f8355104600940e88023098212fc55040238e82000c05081d1007a00a40238355004212ec54f882313a6009454a826d027e1fd452e89bf0f4a011459f88df05da19ac215802300060284010803d06aa2a7c411802911be011c4e984bb14ba2cfc176866b0856203459c874103a200944178a9504da04fc3fa89bf0f4a01144db829309962a8417784bf021618540c384cf0136312c0168b450062070c0bc893f113a069407e83e280470d5455082ef004618d462540458e5a1292012c047005200f4001826d14ee29140948b670d321e9454c811912b90086024803d0976011c1aa802903a22a7c4118b290042014426084bf15410086023803d0d3e000c25d8355153e208c63087b1004200a402480e303a22ca44ed874104da2a54443844307c62a6c212869d07222a8427084f506b6283c49888df0cba0094136827f00ee14bc1ea825500b62a64022849e804b00b40a980250d32031454c80450da21482028c9db153e0ff442a86d1167d012e54f8867111a21ac550815f09c2283c46f4049807a000c25d80470d3e0d540e8874107f22ecc54d8a9f07b6208c6308aa1004213d41ad844301561fc4188812a808f000c3344029800602840e8826d069213441fa808307a2045c1c38a6701b2098c023800307ea0284136808307a207442688349070e299c08b80d904c600fc2728ab5007a1d0454a862d15aa27341f18305153610941ca83930c8e295c22d8029087e01bc3a987f5168a2a7c2eb8a770a0e274c49a886b07a5011e01b80cc808b2a542d68632807b2dcc5504021851e1e8c1e5401f954600142d8401d95460014581401b81962c4430540198142000a009c2fb012623b45ec8d43165232d44828098800b001454d84130006182a005cbeb0f0e022c0708320800b015c00180a104da340c08c8a5b1c623aa45508b55027e001454f81931a86004c70e85130106006450b80511cb22a54621887f07ea0cf44ca88d30fea067412f88350c1622a468b8887039a03c4149800b05a604bc20580bb1bbe))) (q (ReplayFast.packedGroup 6 0x74c0078ab2803b000c1858b88802f005c000802c802f00b4001835900d2004446d88a915822a5454f8003153209b4030805701060fd400280c308f212145598029001e0074643802b139202a40128a330ca900460018011002e0c241be402f80422b32016c02100790076010801c8057008402440298042012a002c0210009009e01080bc80470084029401f804202d200dc021013d0066010808a802b00843b740138042017a007c021081100360108074801700845414009953e2a844e9800100422b3403a8a83037a2604004883510762a6c02f82cf08260cf43e480628013274c03a8acd037a0004541833b011e00a2003c97f000500060108a9f00122a54000833d00062b34454886f1622377c54d8425060a0284681826d120a350c03e806f00ba274c0068cc9011a21fc3318a991a2e372c00a8043110a053c00386131666025c14f88a5185e2e1420385e90459001e19e800100ba01bc5668d431cb2000c136886f01420fd4454830501062c4454d8ddf0012274c03e8425152a0034046887f027e1c4c33187f5002a33240218d031a2e22140078c430026372c5a6819d05a60b841b187051c3a083431b8007178e04ec53f83770015003e6e58a99152a18dc70e80191b962a5431b8e1d09ca0e0c0f68d2d1666184c5e3800e803300fc1db824b112208f405d8b3301d50056000833d00062b34454826d00ba01bc03e830510de10945888009152a003404686631b96028443f813f0fea1c4c66489d31a06310c0ce82d3153618dc6ef808307ea241472c8d431c3a32d408088ed00662f6460780d1041a30443098bc7027629fc00383770016003e54c80e50176092c1cb8c81007d003654d800304da27c412c800d004203dc551400d8d0a1ab454c824b08ea03bc002883e8013000c56040018006387402b8d03000200dc01d8dcb001238c42898a9f00ea3a6400683bf07760f1c57f8b9d003601cc54d8d17106a0bcc04280bf1d5204cc66480591886261c00987550e0a083472c80b6801b0cf400183f5153e01d44e9800900ae020c04a8387152e13942a9866f0032029404c8085035e1afc033866b0ce2172c27f866d0d6a00343d2801d0182091411484ee801b21fc3598a99020a04241ba877c80132a7c19e800d0006020c1fa80950982035c13b8057000200dc024806d001202b446d80b3072e18fa006c0750f92007c00181d3001a09dc132800f00ea1f2400f887e801f2a643be807700f202045a58255013204dc09a88fb09f9003654f8019017d0006001833d153e000405f830511510006006800305960fd454f807513a6002413b8083067a0004006800301060fd41658a9f00120cf400a800301060fd40068a9f00ea002419e8017001e0e5c31f401591b6009c055824f07361bda000c095152e1f2401380b303a6007c00080170c7e0ffc2128a9500460052013c8db000601d413b87c9003e21fc54c83ff00ea1f2403b8003152a008c54a80750f92000c02a877d0e7202045a5858b04aa026409a885e803f01d44e981bd0f4a064402f4015800609dc3e480150f92074c54a85b9003a014413285d501b9005654c887f037a017a007c00104ee02bc17e80b3153602b43e487af03a604dc43f83ff04ca2a6454a828f00462eba006c00301060fd40628e591d322a7c02b8d03067a38747188513001e310c0ce82d305c2006404280bf001a332400a80170026024c06a88ed006a2a84754801f05e202cc1068383071201fc05b84d509ae0ee42c38aff066e013200fc33d000622a200cc003060a20d4023400d867a000c4548057001e2a7c05f800911b6000c04183f5152a008c06282cb00ea0cf400f828f05122a640028027000a2a7c05284ab017e021454a800307ea01d44e980830222043c086824f04fe1bdc04d800d00f200641e3804f073200ac01c84b90baa17a42f2858b0122149c18680ac801b043c3288635001a047c3f980b1078d009e63d809d190d007e54f80bf118d006600680950ef9003e0018ac0801b02540328b3880132a7c03a89d300061dfc54d88350146167404284ab008a000c3bf8a9b106a021403a89d30b3a0064018808304ee0fd40668275067a00240918121100600b4035800910060484091807513a6000c3bf8a9b0b3a0044006813d006209d413b833d0fe6016c001808304ee0fd4008800d027a1dfc54d8835010a028c25589d315420eec09387f3000a01d42ce801f00e2200c00289d300061dfc54d8aa1014612ac41a808513da0044006813d0062020c13b83f5019a2094007807b005e000c1fa8811004e0f7a017c263009a00bc020828f132214b40cb83d3023e13da00fc01f00a6074c559405b97e21afc048402d87ea025401680910d7e1acc5fb8066808b2a6443f86110676000c3bf805b00b204c454c85231a32006468182d5110a311c01a8cb501063a64550811d10fe33247548a9b106a377c008800d027a24141fa8275067a3874289819909da310c00f80d3181e022472c8bcb1c622c040eb80b71d723aec2368289046e031a004c00513a6000c3bf8a9b1542028c2558835010a27b403a859d03c60044006813d0062020c13b83f5019a209413a833d010e014c0538c870ca60e1c6468049008a01c43f983c10a96002427288350d5e1a6c0da887f02e605e418c810f07a6031c12589e48013) (q (ReplayFast.packedGroup 3 0xa000c013001200040648016800f004454f800f000e008405c4009801a002400587d880330044550800f00362a7a000c01900010096358800e802f005c22c400595420474002402393a62a7a00fc6af001d005e00b8aa0803b004454f800f003e001a004c0110012003a00bc4ed00090056000880d153d00360068a9e8027003c0008a9f005e004c013401180061244002400b953e002c000caa1000a000c19e8001023622a2007c87f0009001e54d80030826182a002c01100022a640028017000e00540058a9e800f2a6400781d3000d0046001814d004a2a7c00b8a99000a008c00e801111b600a2012c0031532) (ReplayFast.packedGroup 0 0x1400a8007004600640a2801f004a0004006800b16710006000801d0196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400400200000000000000000000400001008a000000820a00004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400400200000000000000000000400001008a000000820a00004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400400200000000000000000000400001008a000000820a00004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 47, 53, 59, 85, 87, 91, 100, 122, 205, 218, 230, 235] 0x8400400200000000000000000000400001008a000000820a00004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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

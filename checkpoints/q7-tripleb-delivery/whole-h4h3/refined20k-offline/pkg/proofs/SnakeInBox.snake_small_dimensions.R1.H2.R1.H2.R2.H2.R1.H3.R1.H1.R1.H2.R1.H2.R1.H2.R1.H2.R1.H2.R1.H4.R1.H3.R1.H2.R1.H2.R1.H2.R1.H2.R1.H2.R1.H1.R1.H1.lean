import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1546a128e)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xb615c29843) (leaf 0x85))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e42c839) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1822f45689d)) (.fork (leaf 0x101163) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1776e75cc)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b61742d84b) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11518d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1d636c6584b)) (.fork (leaf 0x10a16f) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x164ec2298)) (leaf 0x1762d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3785f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2bd)) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d857) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 56 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15deb4566)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xea1742a815) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1121bf)) (.fork (leaf 0x1d21a432829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1857032aa)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d855) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d639c728e3)) (.fork (leaf 0x16224446889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61dc39853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x16ced229c)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xb215c2a849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0x122814))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842f85d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x10813d) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635c69853)) (.fork (leaf 0x10c175) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 49 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 30 1 2 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1498e2)) (leaf 0x1da2b45582d)) (.fork (leaf 0xe616c29813) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d432825) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x17e6f52a6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xb614c2581b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11018f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12589a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e899) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x168eca29a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6985b)) (.fork (leaf 0x14624c41803) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x109147) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2844f897) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16e2644b893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1616bb574)) (leaf 0x1e22c456891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b899)) (.fork (leaf 0x10c17b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c631461883)) (.fork (leaf 0xde1ac3184b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ba2844e895) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x18bf102ae)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742a84d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e6394718a3)) (.fork (leaf 0x16626c49883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x172ede2a0)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1b21642b819) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2444688b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b235469855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 50 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 55 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x156ea6290)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xe615c29843) (leaf 0x5602c))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xca18c22825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17aeee2a4)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xf617c2d84b) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de3446788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x165ec4586)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae15c29847) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x20220438841) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 47 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15eeb656a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a899)) (.fork (leaf 0x102a03) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023045f8a1)) (.fork (leaf 0xda1ac3184b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ba2744d895) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1887092ac)) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15629451883) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xc21642b849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23746d89d)) (.fork (leaf 0x15623c45883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e27c4781f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e821) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc39857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x102151) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15b6af292)) (leaf 0x1da2b44682d)) (.fork (leaf 0xea1642a845) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21c434865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023846c8d1)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x19e31c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e891) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x14e86c)) (leaf 0x1722d4598a5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b43584d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2fc5089f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762cc5583b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d239452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d432855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10d1a7) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1626bd578)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe1642b847) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f42e83d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2b5)) (leaf 0x1822e45a839)) (.fork (leaf 0xba1542681d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d639c71863)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c234467851)) (.fork (leaf 0x1e61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1518f2)) (leaf 0x17e2e45b897)) (.fork (leaf 0xf21642a819) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d633c6588b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba35462855)) (.fork (leaf 0x1021e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc70881)) (.fork (leaf 0x1762b45582b) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1488e0)) (leaf 0x1161ab)) (.fork (leaf 0xb615c29813) (leaf 0x87))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10c163) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1528f4)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1b61742d81b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c437831) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1656c3584)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf61ac2582b) (leaf 0x120810))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x63e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(finish h)⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15e6b5568)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xea15422815) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023045f8b9)) (.fork (leaf 0xf61bc3686b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x15687c)) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16228448889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1141a1) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14f8ee)) (leaf 0x1722d452895)) (.fork (leaf 0xb215c2a819) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13623445883) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e859) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ca31452865)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39837) (leaf 0x129822))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 49 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15a6ad292)) (leaf 0x15a2944682d)) (.fork (leaf 0xea1742c855) (leaf 0x79072))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1548f8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x102139) (leaf 0x2023846f8d1)) (.fork (leaf 0x11318f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xf61d439833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744c821) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1696cb29a)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e31c61847)) (.fork (leaf 0xfa1b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d439855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x161ebc576)) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43d83d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c634c61883)) (.fork (leaf 0xf61bc3584b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x18ff1862e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742681d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c64851)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x173ee02a0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642a849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021e43b875) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762b45588b) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 55 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x157ea8290)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1a61cc2b853) (leaf 0x5a034))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca19431825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1538f6)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1d439863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba13425845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1686c929a)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c698cb)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec598ab)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x160eba296)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b899)) (.fork (leaf 0x10617b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf61b43582b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17a2744d81d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15787e)) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x150870)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xf21642b849) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1962ac45883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822f45d89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x10d1d3)) (.fork (leaf 0xee1cc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15d6b3294)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xea1642a815) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21e434865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1558fa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x202384688a1)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1de37c6784f)) (.fork (leaf 0xea1cc29833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844e821) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x16bed029c)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15226444809) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43284d) (leaf 0xced96242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1be17c2781f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15229c52889) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 49 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14c8e8)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe1642b817) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2b9)) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x176ee65ca)) (leaf 0x17e2e45b837)) (.fork (leaf 0xba16c2981b) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c6789f)) (.fork (leaf 0x10e18d) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d636c658c3)) (.fork (leaf 0x10716f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f460881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x148860)) (leaf 0x3542e8570ac1562884502a)) (.fork (leaf 0xe616c2b853) (leaf 0x7))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0x103163) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x152874)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021c437851) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1656c3298)) (leaf 0x1762d459893)) (.fork (leaf 0xee1642b817) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2bf)) (leaf 0x1f22e45a839)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x10e1d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 47 0 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15e6b5294)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1aa1d42e855) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1141bf)) (.fork (leaf 0xde1b435863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x185703604)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a224446889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10e1a1) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14f86e)) (leaf 0x17a2e45a895)) (.fork (leaf 0xf21642b855) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f897) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f851) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1da39452865)) (.fork (leaf 0x16e27c4b817) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x159eac292)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1aa15429845) (leaf 0x6a054))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca19422825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x154878)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b616c2984b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x116a2b)) (.fork (leaf 0x11218f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf61d439863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e899) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x168eca592)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4b81f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1111f7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 48 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x161ebc296)) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43d875) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x18c7112ae)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742a81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1736df2a0)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21642a849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1de1bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea354698c5)) (.fork (leaf 0x106a0b) (leaf 0x12a824))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 55 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1576a7290)) (leaf 0x1622b45582d)) (.fork (leaf 0xe615c29813) (leaf 0x5702e))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca19431845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x153876)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b617c2d84b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14d86a)) (leaf 0x1e62d459893)) (.fork (leaf 0x1ae15c29817) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b43584d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4d897) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2744a815) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 47 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14b866)) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x104a07) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3b47586b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x188f0a2ac)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1706d929e)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc21642b819) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15626c45883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021842c851) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfe1dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x109151) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14a864)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xb215422815) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21a432829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b616c2581b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023846c8a1)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x14e8ec)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda19416825))) (.fork (.fork (leaf 0x103133) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21b42682d) (leaf 0xce595242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1131a7) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14c868)) (leaf 0x16e2d459893)) (.fork (leaf 0xee17c2c857) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744681d) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2b7)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x176ee62a2)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b617c2e85b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d633c6584b)) (.fork (leaf 0x10616f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021e43a839) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62b45588b) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 56 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1566a5290)) (leaf 0x1622b45588d)) (.fork (leaf 0x1a616c2b853) (leaf 0x4f01e))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ca1b432863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a6ed2a4)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c436851) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x165ec4298)) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1642b817) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be3746d85b)) (.fork (leaf 0x20220438861) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x10e1c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 47 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15eeb6294)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10117b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1422744d895) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1568fc)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16f6d729e)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15623445883) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842e851) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x110197) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15aeae292)) (leaf 0x1da2f45688d)) (.fork (leaf 0xba1642a815) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21a432829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1816fb2a8)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x10a139) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e891) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1696cb594)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227c4781f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1762cc5589b)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239462865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 48 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1626bd296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf61bc3582b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ba2744a88d) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2b3)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c234467891)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x151872)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b21642a849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2744888d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b633c6588b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023c4768b1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba35462895)) (.fork (leaf 0x1021e43b869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc78881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(start h 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x149862)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe616c29843) (leaf 0x5b036))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea19422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17def42a6)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b617c2d81b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10d18f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be33c6588f)) (.fork (leaf 0xee1d439833) (leaf 0x12581a))) (.fork (.fork (leaf 0xda13425845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1686c9590)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae15c23817) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6989b)) (.fork (leaf 0x18622c41803) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2ec5989b)) (.fork (leaf 0xbe16c2781f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3a472865)) (.fork (leaf 0x13e2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 52 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1616bb296)) (leaf 0x1822c456831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15222414809))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c64859)) (.fork (leaf 0x10817b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1422744a88d) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1578fe)) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a625c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1662ac51883) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1b21642b849) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15deb4294)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1aa1d42c855) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d21a432849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224446889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x16c6d129c)) (leaf 0x1ea2d459895)) (.fork (leaf 0xc21642b855) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19226444809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x10613d) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b635c69893)) (.fork (leaf 0x105175) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 49 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1646c1298)) (leaf 0x16e2d459833)) (.fork (leaf 0xee1642b847) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca31461845)) (.fork (leaf 0x1d61ec35863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x102145) (leaf 0x1d632c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2bb)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1776e72a2)) (leaf 0x1722dc53897)) (.fork (leaf 0x1b61742d853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10f18d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d636c6588b)) (.fork (leaf 0x108a0f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 56 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x227460742af89de16fa156cc110e1e2392149c29321310a9e1499096852f0a5c60942a196262c44610429d8fee2d2214dc5d30b810a663e18170852f10cc63d8434852b302c2b882748527424c0c5909485231fdc5a4428f8e121cfa110c22118150a3607b811702e10a2e07c817085130af4608428785723042142c9e910a61c2435a428393ce05b2140c18b0c0509fe1b5836502d509a61ba826884fb2e945c6427b82f21eec3f987b284f30b0c63882bc84ef1194230816e84eb086c605427380122db45df8bf284e3269c66589aa84df2e4c60a426d95762af40b641db9822187412981db057109ae53c8a81184109a61b7816a8117022c4354267828a051c0b74265976e2e942e24263881610240b54135982627fc09a8a0284c31754435425f87fe0ff40b541e7938a079a12ed0b52189077e0ef8f0c84b7077c785425983be3c2212bc1df1e0d09460ef8f048327064c70e424f8326386a126c1931c31092e0c98e168493064c70a41a5834a383a123c1a51c19090e0d28e0a84830694704423d834a381a0d3c1a71be108ee0d38dee846f069c6f64235834e37aa118c1a71bd108be0058de0844706c46c5421d8362362210ac1b11b0d084e0d88d84841b068c6b441a983523562104c1a91aad06ae0d58d4a836706ac6a4419d9a7606cc0ce8d2c83f306cc69441f7980a1a320facc010cf506165ff818483e3296c6678a5e83df256458141e989aa04da0f3ca7f14b107960ba86c113a61ad209dc13b180d078e78f895b1e41077e78080011e05077610b8c0a8337300c0d0819a80530e6c01483a2839f2d9c58641b79ac2358c0d6c6cb1819069e6f281791bcd06967018e0503431f5460741999be631746fa41979c3e38840cac1d51815064e708817f1c2503be38880ef182102de6e88dcf18ae3692005c00b1b9636ea005c1b7016e06c46c681af1afe06b46b781a91abe065c0ca8199034206940c9800b21864304677400b801633f20c9c1931a1506960d28d14834306846914199833234ca0cac1951a85065e0d38d50816f06c40d781a3035206ac6d08da31b1e36446c58d7b1afa35c46b58d591a96073c0ce81971a5634b46938d1b016e34620e7cd3b1a6a04a460341b7836206bc0d18db51b6e36940da8d9d1b1635f46b48d611886358a0dacda51b1e313c6c841b38366345c0b98d188367065c68d41b19b0205ec6c141af834606b46b641a3835e06c40d1819d032e34f469f8d371a5634b46938d1b016a34620d8c1ab1a9906be0d48d5a835b06b40d581a71a9d06b60d48d5c835735140018d468353354c0ba8d54834f06540d18d40832b06640ca8d30833306840cc8d20834306940d08d12834b06940d390c1217e33b20d3c00b19f506960c98d08834706540ce8d2e832b06640ca8d1e833306840cc8d10834306840d190bf217a33aa0d1c00b19f106860c98d06833b06540cb8d1c832b06640ca8d0e833306640ce90bd217633a20cec00b19ed06660c98d04832f06546868197033242e485b8ce48333002c6794197832634020cac195032e42ec85c8ce6832f002c67a41959a06064e6018cfe80172ffc67840098012326c005418d80123264005418b8012325c00541878012325400541818012322c0054007801231d40054005800a30c4003417f800a30bc003417b800a30b40034003800a30ac0034001800230a400141798002309c00141758002309400141738002308c0014171980a300460e416f98062ffc60d416d9802301460c416b97fe300c60b416997e2002a0b3cbef001505965ef800a82c72f5c005416196f2002a0afcb770015057654e800a82b72a5c005415992d6001a0aac969000d050e4b38006826b2594003413392c2001a098c95f000d04be49980028257249c0054127924a002a092c7ed000d048e3f58006823f1fa4003411b8fce001a08bc7e5000d04463f18006821b1f8400341078fba001a082c7af000504063d6800281ff1ea400140f98dee001a07bc6f5000d03d6379800681e71bbc00340f18dda001a071c6eb000d037e354800681b71a9c00340d78d4a001a065c6a3000d03263508006818f1a7c00340c58d3a001a061c69b000d030634c8006817f1a5c00340bd8cd6000a05dc669000502e63338002816f199400140b58cc6000a059c0070cc20012057c0070cbe0012056c0070cba0012054c0070cb60012053c0070cb20012051c0070cae001204fc0030caa000204dc0030ca6000204cc0030ca2000204bc0030c9e000204ac0030c9a0002049c0030c960002048c6370011023e2fa8008810b161c00440818b06002203fc4e7001101f6271800880f70d84002407986be001203bc35d000901ce1ad800480e30d64002406f86ae0012036c355000901ae18f800080d30c740004067862e0002032c1ad0009018e0d3800480c30694002405f82e2000202ec1650001016e065800480b303240024057818a0012025c0c30009011e0608004808b02ec00240418172001201dc07b000100c603c8000805b01cc002402b80de0012014c06d0009009e0348004804b0194002402380c20012010c02b0001007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xe5482f43ad85b641ca1c2c38520ce0e5482e438585b641c212dc25b072e400212dc2bd2019096612c83971ffd096615e900a84af095c1cb8ffa84af0af4803424d849a095c0f18f2a84af0e9c79c424d874a3d1a125c24b049a078c794424d874e3cda125c3a51e89090e121824b03c63c9a125c3a71e69090e1d28f428483090412181e31e49090e1d38f3284830e947a041df83be09041e38ef084830ea477f423584b608d41e38eee846b0ea477e421384b2084c1e38eec84270ea477d420984ae08241e38eea84130ea477c41f983f209340d58dfb048507e60cb8e26836f06dc1258241046a37e20dbc1971c4906ce1098385036e08240d981f9075912ce3e58c0c895f136460343c59f863f141a083c4895300044b88953126d129e0ba86bb0d69128643d887716050d86000836085b330542e982d8853730541f885d3053631c42e343118536305216ec17905b90c3e5888b1306220c3a17cc70705f10a160ba8284839f0d2c0e7449988b6311422a44978e82328c3a34495981a21cc6528870892730542e38c710b8103360bd80cc8923171460a448f8b7a3052246c5c71829122e44d8c0e8913225c607448790de3032241c86d181911fe4398c0c88fb2264607442f885e304a23cc001126d062e0c58be288ef00144b7418d831a18ea22fc8e5182111764708c10889f2814609444b9402304a139ca8504e50c960008324888f280c609444580061aaa0bbc17902ed10b62168c12886310c460944338866304a21bc437182506060c084ec886b10d4609444182fe1fba041c175010510f60b9802e86c700141b14187830e162210cc219181508161028c0883ff07fc6044075800601d20fdc1fb181108061008c088407080c604443982f21eca18ac007062910ae40d8c088853208c6044421903a302220fc18d17d510765c98c1488332e2c60a441791ce304220ac86b181910465ca8c14881f2e4460a440d971a305209cc139180d04de09b8c06881716fc60a42bf857e3042160c2c1182109e613c8c10880f05d435a423791c6304210ac0090c8906ae11b82151bb202dc6ed8c071b7636fc6d481ab1b1e03bc6c84215842a36ea0fec1fd18111016536870f03e10dee1bd838102d5100647886c90e850ff6279816a827b04f460343ad875a34e210ac2151b850e461c8908887f70e4484341b7836e35921c2c3851ae90fde01e802d07390fce60686c707d73034452886e87d3418c5b4906487cf3dc41eb8f7287b33aa44548eaa87a73f0c5158fc487a33aa44568eaa8797087426c813880ef0e6c03b839c879300140b743c79dce087477243c5947230821dfc893181d0ef61d18c35073d0ee619c842e80ab015460343b396aa0d721d8c0ed0c3e0b1210fc21f18150ebe2b881bf0a910c163f987fb02d908be5f2867c843b301c1828c0a841b0954129816a836b1ff43ff816c836305cc33741af981a21cc65b886e834f30345d181a58f7e21aa0d1c9d3139e05b20a0cc07027631140a0419988c6117c60f419394ba334c52c400b83320ebc0c981a5035238040d3821d041a002c0d181af036237846f181b5045e36446e887271ac508be6b48d7d045e363c6e78d710242301a117cd8b1af236246cf8db11b76371a106c20d1b3208bc05b8dac843b08bc05b821d1b6237240058de2875f065c71541999c7e38f41d78e2d033238ba1d7c1a91bfa091c127823b832e38a20d4c23b075e08546e481a9043a36ca1d7cddf042a370c6dd4215835236bc6d681b5035706746ca41a9833a08346cd419d842a0ebc1d881a903560eb40ce43b1836e359a1d7c3851aed0eb66038d3500aa34da1d4cef3000e3bd21d3cf2d000a3cba1d2cf3b13023cf21cbcc071ff213647fb4395872a41645ae905a872b302482c856720b50e46842831f21050e3e852818d214d088e8568009215d08761068d9f04460e140d78d7a841b08741c781b704190e3e1c28d78832f387c0cb8c11100238821c6cc0d17460e2e3e3886a8713302c114804904e90e166b880b11ae50e0e6e78dd10f361e540b8437f9ed63dfc7c08f711ee63d946418f5c8437304c1f7832d086d085e605821700c6086a1bcc17102f605ba1bbcc15174620f45c94361868e0dec192435f863e2dec2e3435d969233445a1435b8d8621d21acc87118190d5e3e3887086ab2d545a3435395da3324577435193fa304a1a7c86918190d361f283dd02dd0d067e18fc505a22904609433f8b863052038c45100e2115a19ecc090392155c0ff432395562ab40b64321832a1fe4608431f976a303218ec97312f205b202ac0551815036606c80dd02d50c6e27d84f902d50c666098a031992281218bc9ff18250c4e2e984ef0b910c463cb879918410c3e58b8b1316222c540b887910f263082186d03b163240f2185ca3d148605c2184cab916810c0660882f7037609e214dc3f105350bfe53d8a8518410bf64f4872314b10bee3ce879f18410be635f873e85eb20c44168c2085e7018c0b7428393d20a0a178c70913d2296a177cb1b163e3082175cab7156a05b2172ce5b1ce104fe09f8c0685c7281c60942bb85763042170cb0719962c2a16fcc0705ee050216ec7bd0f650b6e836818720dd0b6627785c685a33f0c2338fc4816302c460342c39f2a3eaa15ed00303024012153d08f054d0ae664385c48567)) (q (ReplayFast.packedGroup 6 0x3fb425d8fea8c8b428c1114643835606a2320cc1101a60bdc2f8463f982a2f0c559826e8c7b2e1c5c18b028067071c019455f844a157a2dfcc1101a616fa14bc2970b2205ba31dcbc315662e5a230c461093104ce0998b0a8c730134603427b82da0bac3e9827a8c6f2aa45cb4033806610f231ac1ad0d9210d2319cca10e8118c6364831685c7328c171415995662d9c5e1894d161a05644d6462f8c5a32842c0cc0d11461602316cc0d11461f141ac462b92b22c3a314cc111216240c14481bb1811045e20a8117090d12ee25d8a771825189e01b843c8c4b254c0b6413382662c0a311c2f7180d18667c885d59f523eec2ea4617a08a40ac81742399caa08e472b46139d5222bc755460f9c860e9a0dbcfa31f6e3f320cecc0d090632cc24340b7833a02dc0db460d82c23082305c08d0aa9181e7a88f648c0b39544158e56852f304c0468465052d180e72a822d1cad18067e184711f8917fe604816f0aaa00e42c945fd98121f0441584288bf7407c81745f98476093a2fbce7f1d0d17d675488b11d550c2e7e1830b1f8917ce3dd816c8be3304416581bb051117be2668c068bab147427485231fc6149412c85d48bcf22842f345ed92a62c2208dc11b06b117ae60382f7026d179e4538c208bcb3eec7e845df9e1e0cec78845db98220bdc0e9828686930d2419240c98842032421445d7860a2d0a2eac52b202e170c2e7d0230b8f40cc82145c592b22d9c4d645c38a6a137c14984e304760a9c12745bf8b7e30422e0c7c7085516fe16583008b7b22940b845b59d0e3a722d9c833085516c635e8406857f30441438c63057d04460928111091516be2a883ae8b5b1b24481873e8593304416482e704f116ae06d80cb0e8103d620a80f506b116a64de89b918411616477858511d10cee4a1833b182516965348a71054116865b78571134516765b08b4f1695166649f84a88b2f2bbc2be80c701ae10aa2cac557007e0e6a2bcc5d30af1164e60481ff18b608122c8cc13066e118421b41c5838a05aa2c4c30f0afa19dc24b4587899a035424f45858fea1fc40b6434b864a0d841a589a2837306e40bb42dd8fe20b722c1c7c502e1050e577814315d116063e284828aff2a94553816c88fb23bc3fb88e885670acc65c847c89e32a94278457d962a15ee58b81708af30c7c20645778fee2d545a644f1927a12a21fec4f107f915ce5e18c0e8adb0cb4192455f8306080a2aec3310649156e112822904ed0b5e16582d708bd07ee0fd8c6103f91556112822902dd154e07684cd093d153619c85610735152e604803d045208021d9c7f70765151660a8ba1155210322a1c03503ae10f229fc95108f114de53784bb182513a67e88fd305a23edc7cc8fa2870b40fc1c244dda03a40b212bd0131fde095a26dcfc91fb513667cf8fb889a33e7c7d944cb9eee3e32262c1e31ec1130e7a68f6087533d347b343a587520e92260ceaf1d8912fe7578eca897b08f474c44b59d063a621f2ce831d3d08c61188e70878f38cc726402f805e391a1d3ce331c8d094612884dd1fb9094612884db1f95094612884d91f69094612884d11f41094612084cb1f1d090610483c71ef108260f183a71ec5078e0f182090482094478b41e383c63d3a104c3dd0412131476e43dd872a130c7634395849213047584249847a12fc74d423d847a12f4742423d846212d47394231832e092472e4197805e08f4724402f8462065c71a400f801e00340b9804f04fe00ba1bcc3e5136a26fc1ee837887232dc434a438f97ce1a42183cbe50f45063e183818e833f18ac0cf419d833a13a20dbc19d1b7e06dc1ca8dd684630674118838f1b810b6e16d839089c313841c844e585b6139229ac4e109c914c681c90488a5f40dc824452da072411a295d037208d14a680c90288a4b406481345239fce096a28ecfc11fad146e7df8fd68a333f047ea45179f7e3f52287cf951f5914367cb8faa8a173db47c145099ede3e0a283cf6d1f0914167b78f848a0709347ac41df9da2077a280ced303bd13fe7528eba89fb3a9c75e44f39cf23a3a276ce7b1d21002e0058e6889d7002c73344e99b7e08c20cec4e9033a365a274cd931b55088e84e8222849f426c1114247a13a428211dd09b214106a60d48e5083f306a4727400b8352002c72941ab83f238da0d4c4e90476093c12381ab035237fa274c1f91c75139e0fc8e388447427c1114293a1220a4a1c8d0810721139683f839087f741f41fd44e3a0f60fea16dd05705b5138682a82da875b414c1d644dfa0a20eb21c2d04f07090e5e826838484b73fd412d42599fe6096215ecff1057a0e5c7fe42bd857a402226ecfc709b73ec426ccf9d09a33e2c265cf75078f3d7c1d3c1e31e95093678e824c84973c6c12542439e32090a1d2cf150481078e12883a5074e3c4c0f18f22874f0e9c79843a5874a3cfa0efcee303bd08d6770823484273b7c10943a99db60822128c4c504a20ea476c83c71dd10ea61d48ef6898b3b0c261cead09833a5c25fce81097b39bc25ace590493391411ec1971c6108c66ea81b6832f0e540cb8249047a37dc6e98230832f065c71143959b7a0e3e6c98da68367349c0d9425d9a4a06ca111c25d04460e3c8554223844642ca12ec25d072a0e3c8544395844642c216dc2db20d60e5483042db85b641d21d6c3ad20d2) (q (ReplayFast.packedGroup 6 0x274412d45df98260b447cd83a91f023e4c7d38fbb1fa21d5c36690332086139414985f9054e138c1d69041205e407c39381b71f22175e7bd83e70d0114a660882bb18a20b0212dcba104b514965aa85d683172ea40c544fd89fa3a8474942bd8e62174c249425d981a2e8c07a425b982a1034663841084af096c12b424384b61492109c213048507e60fc8e62835306a473242578cde14a2128c66f2049093615e8fc91fc106ce12b85df03660974128424b8496177c1268f5a8eeb092c7ab467384963d5215ec2bd0ce509667f282588ee703bc603477181de301a3b7c90b18191d360778c068e2b029c3a6409b81361c5239cc09b0e711bce20186f28abf157c604462f8c5e3032314c8f10c51166655285988ac7153c2b0856318121fdc1ae476d906e303a2a1c3750a85177618f85dc84f7027c13d476b936a0d344df86188dcf1b9c608465f8cbe302a019c0dd00651ae641d86b90da2101a21cc8410f761fc421c44f1939e13c20cac643032a236414343c789ce0f1a3b4c93d14111bae41d86ea8ecf0a8418788ff0e851d964bf897d02d91d8e5e084108ec32e94207475f8102307a3aec84508191d6e60a861d08151d6618d83248eaf3f8c12c475595722acc205475383a20146028843c8ea302fc3a2474f8aba05aa3a6c57d0f8a2baa210cc090cea10823a5c7bf08711cee58a894f160d1ce604b89c712ae1c5239bcbb1083d1cd630f86ee8e6709ec0b6473189ea13dc0b546f5981a1bd420a472f8ce206c2375c6c10dd5133e267849e84f7026404a883904f51c4e07280e902d504fe603813d187604fa291c5230a490f8e38983e3183d1cb60cb823105ca180c720472b95422d9c2bb47299f9a1c9e3398fdf05791c860a98c068e3f1d0c64e8744885b14dc5368c13067210b238ec84f109a05b2091c12302e119666e88dcf02a6301a322d01b203e40d429885350526191415384e30cb2137a38dcbad083d1c6611b8cc508b91c5e4ba86ee87c73dc41f18f728e2b0c8c49e84788e273dcc1ef8f708e233dc46418f7289b7136c12b4617a042185a382c9d507e2304a381c97d03691c060298c0a892330542058c8909211aee60581d30d751bfe3fe8ab71681081660482051872080a37ec6ed02da25f452c45b190761b7c2d846fb8e26364405b8dba83df2d9c0f746f98e121af441d86ea8def1f1c5aa8ae88deb32fc1a746f387e2304c4ea840480f701ec0b746f1981e3a4c1ec8e9d1d65173e33785ce8ddf298c6568a588c6318c460946ed93b6277c0b646eb93be1b7c20343d19d523aac1e888b318411ba675c8e931d391b9e1608c4d050d1b962be8b0a8dc703a421e40d982d6036421e46138cea06c22fac6130bea05c2370c9d10dbb29b452d46db81ca1b4a334cea90cd23aaa36bcc09059607fa36ac39f18ee0e721dcc53714da0ee460946d38156020a367c0cf01a205aa1fbc07707ee05ba366c66f20451b2e1a2845a8d7715c40ee46b798ee10ca35ac90d122a1692359c7250e4605b2358c137189604e2357c95b09311ab64b8847912a2255424c46ab88ae31f422a46a9982610dc62084308d4f1f040b846a591e21b2439f46a39812155c34e46a190a22f0c5cb469f800611bc0b7469d807e07f234dc26702811a664ab84788d2f2e8c5cb46958d0e03d2349c4b90b291a4625c86488047008c0a046838d063032346caa317822e5a345c45f043a0882344c4b304011a1e47788f503fd1a0e422838c827704ec02281368d033d747be8f490985190e3218c0e848b2f0c20c423f9caa395c11f824502dd192619c854f0735052e19983a2829305240a58c1e884330243e38b5508410abe60a85d3055d191e609842d190a10ba23dc537095e11ec531461982fe05c2171cc1305c6112a1f4c3e90c8e19247c08f931ef618620d5c25d1c86302c6048e2f0c0606ac7258e5e8bab0fa432386490ba9170e1f485c289c30fa427045238c8e148a12bc6490c8e095a1c2c3e907090e5e1f48396857b191c15e44e784ba139a1d2c5df0749078e12e85df0366078c7b342438bbe090a1cac25d03660e54765424b8bbe092a281c5df0a0507e612e81f88cfb09740d541a984ba06a2104c25d0bbe06cc10444c5836609742ef84c4897b09740d984bc849309740d98248848306cc12e85df04823e32017c1b304ba00ba1eec25d03660f7233dc1b304ba0e54762423184ba06cc118419784ba06cc0cb40b784ba06cc05b423d84ba06cc11e8e9e89e7002c27944ed801613b229ac3e90a690b6e1f482da89cb0fa427243ad87d20eb226fc3e909bd14a632485288a4b192429242598c8e096212dc6471fd2096a339c649202919be32490168cdb07340e8816a8cd72d3c5a98c208cd3230445e81708ccf303441b8665914a06ba331c1710afa2534584466198120b2c0e481fc8cbf0864633822086f33dc41bc8f728cbb2cf422e463194da18c232dc36d06e605aa0dbcc131f360b440db4659861a410a32bcc090cea240c21046558366097472182308ca729b43868a5a8ca329fc532461787d240d430b853109ca137c327c29309c60a9c322464d836a2d02321c83f181913ae4778c0c80170974275864d1c82192c321800a8c9b07e4005464b8c0638b2324d00f1572404212ecdf3096637d20d9c649036619e412e46499812097402181b28c8f) (ReplayFast.packedGroup 6 0x22b6300816f11573f0c2378fc48ca32714328489f815202bc448489d85fe299244dd033203e17e6821902f0bf2193a34fcfc31f8a180434f830a9133029c0568890904325044104897927a254c23c48958342197a449c95313511cbe34281b50e5e05b2448c57d161a0b844a687d102e1223e44780ed180d223e6088c0d0ed9220e5e581ee90db1f441704497892e19e4423c86d0e8520ae48488ff18410b9e1738c10898b131426547cf910605b23afc4b3040516c638485b08ea32ecc31742e7858e0b9c160460d927a18c2251c9b502e10a2660882c705ce0a2223bc9c514fe298203ec4a3183e0e8c03e849e82bb057430643b5806e10f41da839e85df0b447cc41618a7614cc192895b12ea29b460686c9181e2d9c3e78a8514f611dc48488ff0ebe179c45288a30f520bbc0b08171135203043a847cf92ea29b452e47a992b62c2465c81ce88ef30340d784150e7e1d0c45088a511462ec44f989ef018e05c43d382ef08ed1e9e45288a30bce26cc0b8475f981a1b245d9848289c7138c153407f87360e7c03f875e8a1b1e9c423850c8e5b211c3e740ef905603bc3964617908e185a2efc8470f4e177a0d9c7a701de20ac0d941df8f4e211c0ef4645908e19121f4c7a7108e0fa232ac82b01de19522eac8470ba9170e42385c289971e9c26541e3905603bc3d481e2872b03bc41583948a1f1e9c28742c38f4e0b0a262c0ef1056131225ec0ef105612f2124c0ef10560922120c0ef0f4e20ac12043dd81de20ac1ee467b81de20ac33d423181de20ac118419781de065a05bc0ef016d0b9641582e4847b20ac077823c89e720ac279400b9056002c73c8e908527211c14942a7908e0a9a446c7a71f21222e4158e76911320ac73a48878f4e3e4a40ec81d074519464ba8650910b031c39f488385d621fe3e98b028b9730542e585e3091921f65e58aa112b22c32439c1351059207625d881c8b7b228c2de487194da21be3878a5a801f00dc007486d89760e6a435c17d02ed21a63b980ed08bd219e01b80ea8ca329b4387865090c71c3c474486191e229b438788348b2b12b42ca420990561e9c077820909962124120464f908e1394327485f9d6a39fc25a485d96aa1fdc5a1469d8ace2d5434e8c088a8b30544e8854490b725d452e402f905603bc01782e50c9608c242cc4b5097f12fc1094857981200fc42a475d982a2e8c3ae4855981205f4429c56103f91eae5aa8b48881f103c66f87aa88fb20dc23e47d784d21f5a269c4d30429212e2b083988ec330544e8876090931c447ae4847981e422c5e7908c89db20ac73b84ec8dd33a8c3744125982a2acc20e411b824a046a41fc8a9181d20d643284010e7e031c14648318c3e1172417c1c1181517ce33a85f2905b10541468486905739ac3218e6c90133054404848e90531b34819482592e225dc0b64823815e02a42be4821962a2bc20e2c1cb0389207e26083a48cf319e40218c08903b010c39f481b859a066240bc3390745205626884da902715540c18200902305b43768478900b2014077cd8f1b2203bc60347b79d123a743db480b8ce63da2404cc8f067d201e420884302d9112e609835119a6112a402c0b71b751d6e60886430eb5200e3b788c70a5120065848ccd161512ae3a287430e3e010c3b781fc8947128c255461988de28f430c428581620a1460747f99efe0dfc7b88f730f723d444da86690fe3084c7598ec88fdf3dc43b58f728057302401e81ff0056009409c44858ee214dc24281f08fdb114464284528fd70f041db839e846b29b411a45d78752175a3bfc3eb0efd013e02a804f13511e262178057086d08d63648a0884271ea410941b38f5206ca0efc7a909fa3a8c0ef8eb70a063b342858235058619cc28b8f690a463dfc2958f930f12170a1d2c7a907491fa63d482348a031ea428047e78f52077a104c7a9041113163d484c484831ea412047e580aa26a23f1cc1302de09dc19984348c3318640b747e18fc2228c60747e182e2229460747df87de1f761a183248fb72acc3eccb6716951f5e1fe854f0a91115622b8455095e256c4d647d580c6018410147cfa056094481985310b860c3482140eb81d61f36026843c8c1710dc21983330c151f2e2e685d10f2506362e8818c8f930fd44ea8c128b9f12941f6849e8a1b3d447b5837f0a0a3e4c2868fa70a2e3eec2918fd10a561d5c2e785c284fb30544e8827c8cc3302401f866087a70f4c7d745f79d6e1ba41ec85f68f87301c02981408f7b2e8c60647bb9caa20cc72b47b99ee226fc7b947b79d6a39f425a41238192048c21447b59606336c58247b3980e1dbc29447b18ede1052171cc13144a0b8a3d7c83d0c751eb62b08c088f57305433784188acf159c5aa8c0884b73054554825a8f533b5c3b78ed4835306a47218e4a8f4f3e247c383f513aa304a3d1cc0d174610523ccc70903c91e5e5738cdb15d11e4e1158227183d1e4635f84068f1f2d2c65e8b408f1b129419c80288f17083439881768f133e9c8218fbb20663f443ab86cc8f0f38bc1e38c091cbe39843018e41074d1b760d186dc8f0b0fc438286dd18251e0e5e1883d174618da3c0c3f30eff045c0b8477d979e2c0a3bdc771050629623bccfcd1f9e0f4c7d784d08eef06b43a3466f87ea274460942e392820b8a255c4ab183d17e682083ac84b7)))) (q (q (ReplayFast.packedGroup 6 0x3b343f486731ed2141428780b709463dec4468fa91f761474274875704ae1cb439382ef0996130c1d284c111be12d2251cf711ee61ee425143b58ac2094c12a827f076a102427a8778876b094c1068713076908fe131877881df3d247608c0d07b238bc33e81a9111639f47458c151822225c7498ea11d6e3b343f4867318e2094c12a864320f213b427e87e70a0640ac7d78c092096406c5d9830d180e175432d84cd01da14f42e78da51f3218c4317880512821e1c1c188891d0e1bc476482131ea20dfc7b588870a0a143c7d38fbb0a3a36ec07784b509820e942eb888d1f4613a47db82430a56170c82190330d9a09641778fcd0c0222ac11f8e43041117567ec830d181a406c7a48ec107b238bc33e81a9111639f47458c1518223a4c7508eb71d9a1fa43398c7120f213b427e87e70a0640ac7d7904b1b7602dc3c388891d0e1bc476482131ea20dfc7b588870a0a143c2ea888d0bae0e9426088df0969175e7a485d6817302e439f49118efe22c6458873e912f302460a8c11112e187c60380ed057e0bdc6054897980e30345d98aa1182a30243648a6d12ea194c52d87710e12225c0b0490f9816390c301824891bf38bc6048c0b1c86180c46f485398120b2c4294681911a1c44340490b9eca238a0a4c149180d2426339850c90a7302401f8852920f05fc0b749019d9a1fa247ed03b163240f247dc83711e2117a47ac02d00f5239e72f888891cb2d1466e8b40879f0f3c0a548e39ef62232470c03f0dad237e1d382e4876b0dac1da48db841e07fa46bc7090db9235641d81e486c70f3c1b148d18fa22c5c3e288a30881233e38e80b10f2123261728e888c330b9425a43fb9f863f143008618872f0e5c153c3fb054d231e26187ef099523167a98f648c33290c30c48c3896a207a460cf7b111a3e8a0efce2f0cfa06a444588050f0e222474686e91d9a1fa43398f6909da13f43f385030a160b0c7d78c0903be0fa430088ab1eca08fc7a8823d0fe1217e7448e930de23a7442f48bf9f6e1ca245ecec9042522ee1728e891d3922e67dd851d09d2148c45bc7570a561b3481988b5a086137c32740a18142020a3bcc34706490e8e5508cb91792171a1d0c3a318720e822e3cb530cd60a845de8b0a87bb0f741d240e781ce02ac09b45218a561b342e385c28a3f147c290816e85df3e947db877905de3f32459c7d30e95227e052813e8a87013406885428ebf121c241876f0ebd223e1c7867e910b1f0424a47af974a1eba256c403095a038424f48818986132a427c403095a154a3c2c0bf02e11b7e41c883b02d91ac64a08af28c771ac4603438b981a2ecc1c545a99d5220fc755459597861f3a235c15108d603322c0cf710b523dca2bbc13502e114f620184ad0b0d149e60880ed0bb5125e42786de8087010c60484971206303224bc043181e302460686c9011d0d2e60887f708b9023e0478c0c8687100c3c2425b954215da0a4c1490281023e5d9807f8f8e1bd203ec1790ec9010e0218ba113a2303c2ca863a808730540218c0f00fa274c4e7807f0e1e1c346038c0d0d922ecc0b0407f9816010c6078c15011e304429c8c070bb60c0432086430ede01fa047c07d139e274c24b8c0e80fb303c0218c1500fa30343648bb3080a023c384870d180e13c40b0cc0d02da302c41c87bf0f620c02047c07d14da07c2021cc0b0a7214ec299807d011e30544ea8773181e274c4e78c07181a1b2412d8497182203a455080d312ea2ecc293853d16ce15bc0b08c110d9230544ea8a6d0c86200c294848f05ce010a0b0c58100fe1dbc47f8909120614a41068161064a12cc3df87a90686080c0d18b1516222c4c2aa82ff02f60d2c342817080ff2a846068bb314da149c29d8b67110201fc3c0ccb9113d010e39f82cd0bc6010a24bcc0d0d9229b40da876d11e206bc474845d10ee220212dc5330a4e14ec29c83af1815023e03e8a6d0ee607c203fcc0d0d92125c39f80c70f01010e021807e80fb01f44e88c0f04b6302c60686c9111e01f46078c070a7214f42ca888518222e8455485330a4e14ec5b385db05ee19042dd8629178629b41f9808f0e7e2244458c0c70e8522165d08aa90d41165641e8c0c80fb3054201807c85131b240d2cbb3034901f66058c0f0b2a0a2460a888f0a66149c29d853d0a721c3c03e808f0ede0c04603408f96ce1c3c6068bb30d923044550841509661f1c047820d064a1ea46038ad50aa6129452b86308b2b30542018595181522065508c0d176618bc36485270a7a2d9c20a83eb09661f1c3318661110a12aa2cac88f182a1654440876f0602301a440cb670a7214ec2938533111e305414485950a7a30345d9807d1542303c3648c11082a0fac25987c70cc2023c24b820d064a1ea42be80c7106b29b439f408f806e189c108820080fb102c247808f00f91b7e36f87908b2b0a246078c0d0d922ecc4788aa1035e105429d8b6714da13c4440889f0b2a20d2440c8f110f622044748799036922be106877d091d0a261448c0a8a7f24f429f489b8a561b3444d4289982a100c60685270a6614ec29e85390c86223c205848f011e1db403ec56f0ad2304415d8289059a01f2447cc0d1766223c5508c0f115e03b460348af981a1b243b98b67182222bc478894d08be12840d748af981a1b2460888f10dea06bc60380d510c1) (q (ReplayFast.packedGroup 6 0x201446f88b70c0638bc1e388e71d261edc45e8f53181e19f40d48e8d1d4217dc480877506fe3dac00584fd049614142878aa10f0219041db83e71fb20f644e89079182a27147d789d5182215847a485d507520efc471880911122f3c7dd88990a3a13a41c1875704ae1cb439381c7041236ea1f4d01b07d23d241d44033981e3a4c6058043128a3b04604880511be22dc82586031c5e0f1c47387b7117a3d4c33e81a91d1a3a842fb89010eea0dfc7b5800b09fa092c282850f0c820f9c1868fd92056274483c8c15138a3ebc019901b07d23d241d446419fb2247c6048641180d247e6068da51d8230243018e2f100a0f1c47388df0f6e22f47a98f5d1eca2a843c0867d03523a3475085f712021dd41bf800b09fa092c7b585050a1e39f425a83d91c86274483c89c51f5e412c7a484c30cd222247dd851d09d21d5c12b872d0e4e071c1208dba81e718bc48f4033987e30242b08c1110ae03cc12a827f0065251602180bc91c303b447040c7981230440dd80c691c30bdc0ca40f3981203cc60847b191c23022245c5930d121ec205cccd30172068a11fc61d13a23052019c033047d0efe129825504fe08fa078c3bf01e2122a4a1cc1104aa039415f4111863e18ba078c0f102211e9e4d887a68a7b0dc429e494181460c2a2eac36b0ba904ce74386f082232c2c099811102e122de74988b7181d091e0d686f48447091c111493f91e2218a2d0c0550b4124ee10688f88f17190c422848e842712fc3c58212927323c40d749378bce0d6247cc0d311f124d63ba8f68926713ec18d86d384c61b4a48ec243123924c62be857f161524be5d087e6925b0c7c5d084909257083416582c492531b2447886f4924f0f9420849258e4a1c8c359857f127a1a62491c8370b7a21d2127c7c5051508ee11d824e92431a2420a47818f02170a48fc379044a1d7a48ec2590a41212e389884a922f0f9c7ae48fb8de222f2267c367099d0a26606884111e20a2229fcaab0a7d23e616581bb109523b605b83a691873dfc43348b9841a0ec2334c8e3111a1ee42618669103d22de6068e7d07b2230a445c5390179221e1f8819908ad1f9e55186a08e5f2f2c4ac87b48e17222445c47079f7a3f4224bc707092d18de5e286368c171c2c049872e8a03304c25c860a8133024c04c424b8a02092a281c7e704950a4e2808502848f0a4c123423b852608ea287c8870a1d22264438fa890cf221c7d341f983f2222a0d4c1a911151fa676787e8909f3984444484d979e303a41cc8391821200e30f884e8ebf06743af44558d56115215ec2bd18291f7e47d8c1081cf039c603473991f6304229fc9c70a7d103e2078c148e2b02b438a409b812e026a077caa701dd0ca6321880285df0ca43ef42dd909a2a9c3e982dc830b12cc0c241c785de06da007c1c7001d0f063b782cb08b909ae1e08738817b09ac32880bc837b0dcc0de41a5834a303233dc7d311050e9633d83a4837b06f4433489d91f223b4150481d8a463f4445b47eb92ea2d021cfc81d073d1ce61db881d0fd5171675984be882322743db439584a2185a109c395042509ae1358c15156602f45e08c0d174a1042135caa104d516c653f85c484d730345b380bd1816245c48e8c0917661b246078c110c3e06ec53685b1180e0bdc14386290c861bd40d787bf114e22843b28b4b0e722d3c5a983b504d6299248ec917182203b4603491b8e121c340b64919817605b248bc7170179244e2e984908e2f29fc38b4521a056406c186852085cb0b941f24235976608d2485c14d0281236e1018c33040106ae0d588888f0f1e1c444488d9efa223246bc21d082d22d62aa820091672b8c5638b4a90af302416581c310ad22ae7a8890a913b1e2c759476b9ba2055c6e742418482132c6e88dcf0cb23dc47b987950ed5026604c88d689db07fc34484ec801f03a4007489794ce29ec531484b85ee0b1241cc70f11f51fe62de887b10ee04ca3c5c3d91d291b5e07280e90e2605f43c540bd817a303a318c1a1161517c601e884a8baf2c544a68b0c8bab00dc1cf45c3816602a405786628a6340cc298830d116913064ba88e487e70944819420f8cf21cfa0fbc05503ed038616382c4817b303436480bd11e220dc0d788a711422a845b38a6d0e1e25d45a5859d16a6227205ecc0d0f5e02f2063c0e1007e17c410786d6817b305405e8c0916ce301c06385bf1815031e6048c110c3e03b42788c0d17661b241da8a6d1542302c17b82bf0c52190c39f87430c5a0fcc06386631972224205ec975017a2d9c260423f84aa094c1068731047d13b63b786f4898329b45a08a5b0ca61c2417543b58ee21c24386816081e706ec01f82cb11b61b9a077c839116502f660a8c111812225c12a825318e203bc05e865b180e133407685cf182203b460686c9176618c457286f50ede0c0460540bd9e923b046068c151822225c73e8c09180e20bc07783b51b7602dc3c388891d0e1bc476482131ea23d747ec8e9318e2190c83c8faf017a16fc60540bd9eca29b460686c91e920f64717867d0352222c73e8e8b1d423adc76687e90ce63da405b878711123a1c74e87f9110e30242b0882f20962ecc31784f109820fcc452876f090612cc57280ff03fa08d433c80f901e61d143cc80bd02d91306717867d035213b44458e8b09fa1f9c2818ea11d6e) (ReplayFast.packedGroup 6 0x12b2305c0970c1513ae27586828eb720f441b875a9117222c60843af86d20eba396c5570e590ae660a82b9091d26de60a841d19b210320a2c08d028924be4978c0886c310241b0491f843a247a38cc7191821125e4e584968ec71d8c60a42338ffe30340da88070d7a098200ec01f003a08ca4d3caa90eb921ce458887283f707ec604435f909a0d7a48ec54f005124664d38c1289d3406c7d784e9036e247214ccb5505310c9e19387dc8b5f13bc2d745f9a03617e2080c101123126c619d842e8bf3407c2fc49ab908a2e8c20e439d8cf20e722fcd02b061a17e24d3c32d085d26666068ba30c5d0c5618a8c0c87d7302c17b8388862b1b0c1f542ed8aae1b520a7c2ed029e0c524c9cb6715421e3a012c21f004a07724a5c94b168925ee21e821998c208624bcc465086525de04486da8f6330242ab87b092df2aa442e48f58f1223d421b496d9822083438985da84bb30344228c0d0f8e23bc12e47598eb205aa341c1ad0d0525ae3e38ba315dd205e2a7881692d3277c38b4495892a30322f8cb6712ea1e3a2ecc4af099a29721eac3d50be109be60a883d178609ba26ecc13096e176419c8436870b13741c24411882230324b3c929117925967e787268d2f211434b472580c2019432f439f980e1b3c0b5804d02810e6e1cd8c0c851722c414542f3877a0e7a016c02d05e51c8e392872312c1258e3ea827692c309b40b682830951257e4e8840492bb156c280492f837e24ba4aac2830f050e6e30e8c11108a222c4aa89e713d206d2107c42f073606b410749558c3a30445d187e7181d1a365d189dd0d19253e60888eb121a117a139c91504e5046e07a811b02e1252e6708b4288af0cb413f877886c313e41b040598ede0b2c39f405780ae010422b404580b2011422b494982d609fc028c66d00a11ade60986b70861183e2738c0b1c86392c30749479d0e303c75185f6802f007400b80a504ee115a03fcc0d120601fa3a1c6c914da1d0a02dca7f12ea25644d1404b80b6012c21847ab86421eaa4a2c76f0c860a7c22e414588ca02940a280cc925f15442af4929900a139c72588e71d1208f42088c0c924f410c327c4df0c9d236e0da87188beb17d43f442138492084a44fcc07028a227a1d2ce950749129e46d8c0881c7038c2534923982a0a0c2064239981a1b0404742339caa395c60582390465247e0588136848b305442882448d23150434848dd860a2d32419cc0d1746120a38dca6b0e351116419844491af17ac46b45fd8bfa09d245cc2f7117110f610e88dc81a3034421e491793a224ba484c2c30a2d1eee35f871e8c0b0c0c10a44958d820e2a214c6050f7605c208fcc0d0f8210a408f849491ff1b241c542998afa2bbc410829891c3048c577427d982a211413e4233846605ba40ecf5106fe3dac43385051f76143c28e881c91af235c09b441783a6105a375c7230dd5079e41281e691bb06840ee460f8c1e232e32588e68d8b26744cb86408b13162418786c50e3d22de4ba872a89a717a460f44278bd2134a209c4270826102a1d7c557075d183e1e3860f109d1326264849e911f39f474389271819222e478870f08b91ede4948c0c8beb237c3db45079eba142c2838f711ee61ee47b489b50ce617d4404ceb30fd11cb62b38aa116951c2e05b8dba8c832c3465c8b088bff223c0fb45d58c1605b2290c8cb168102f605387c5124500ce5b38033017a010c1e244cb95421e021f4c8dd16810f164e789d3077f06d426042b38566303a1dbc7e912110e5655387d3161509ae60a885117860492120c0ef0eca2392019c0bd13a63034607803301de1d9402188e48033006400b801b0bfd071e7bf850e836729fc4d1418b903e0f6460640bd808602f2079cc0d097a03ca019c0331822222c4e88c150c3e3b046078c0d07b23a4c717867d035239f47458ea11d6e24046048c0b0c0600cc4458e431c96239c74386f1117a1dd440288df116e3d4c1bf800b09fe092c7b585050a1e12d429c8fd913a241e44e28faf181a412c760902b061a2a843c08395181215845508c0d17663f644e89079182a27147d789cf07b239f48258c1103763b043018e2f12ea16743c08241169636947a48b5315c62b3c36483a90dea301c6dd876f11fe0ed42af819314f62a1417f85e707460f140c58899161a145c4f883790706265c7cc88e304123d7443381b31f46071c26c8fbb0e4e3f4c1354395a0363d2438583a911c6245c334426b8eae095c1ca4241981216fc60340f387b2207a063c225040900ce7608c091816180c7178805078e239c6078e930cfa06a47468ea10bee24044a288df0f6e22f43ba88b71ea60dfc00584fd04963dac282850f1cfa12d46068e4313a241e460a89c51f5e010c825803314aa295c5508bb316963d242b383a9018e369436480f3182a302457186f50ede0edc60340f381e609ac3b783b7180d03ce80d8c0d07b239f46048c1103763b043018e2f1eba1e04261866911123eec28e84e90486148412c81c7099609043dc8db90b7a238407943b7982203b41804033981e3a4c6058043128a3b04604880511be22dc82586031c5e0f1c47387b7117a3d4c33e81a91d1a3a842fb89010eea0dfc7b5800b09fa092c282850f0c820f9c1868fd92056274483c89c51f5e0fa460680331b4a010c82589451c8639f47608c091816))) (q (ReplayFast.packedGroup 6 0xff62008c14850b1d341428c13092e0ff41448c12892f03b4603441991ee125a142caa105090cc63808330850b2d9c142440b94d23082142c2b1056e0a143b1840b12b22c32205cc0714fe03b4205874d083230322aec0c51359106637c80ef0dfa1d9404b83ef0d6a106224bc7f710c51216478866688331be40da893e881720dc60641118222102a1feca6d092e1d941f743f5981a21141ac43b7836a07f2142cc0d076e2ae414288d903f90fbe52e8cd714b50ede1428845182a13ec27c8713180d0e4e3e38826850b0a141db87fd0ffe0e4a1dbcc071572021c07480e5063607f21c9c6ed0e2d03be3fe80ee850b03b46034087810e30520fecb670fd500866078c0701d200840728731182a0ff455c824513d2279c0da81cf92ea14fa035cc090ac201aa092c1ad0d6d01ae1f78c088057304c13b86b68043301c07680d3039e260415b82b505621d341518c0d0056008460940398eb60eda015c8f114da1b8404c86c914b61a944ea89cf0cf2102c18f876d03f9008660380ed056e0ac41d8895f039e260460380ed0e9a0ac415b83b1181a211419c80e500420ad415582a30056073c4c083f4805730242b08b67005630242b088450672260442a886b007a0e4c3ea8ba304ee12142b98124805705ac134800100d6106437f8ab302da302c3bd828300721af4142855f095e21bc0158276890b174c1a1843687eb2d9c12d43ef8abe156c13b803d0b250ec64898c14839f0ec460981cf0ba60c7c1358c0e839f073c60a8c0701ca03a41d88c13056e0ad415882a306722acc2b188b718120fbc60380ed039e30545598b6712ea12ec24282f113ce06d45a68c15181e214456e863e87df0e841f78c0918260ce40be886b040a1f5447a83f50eba30321f7c16b07de157410d843f181a1e2c3268ba30249073e1d88c13180e03b41f882b7056225d4205875516ce172442680e501d20ce42b189790976121417889e7036a14fc45b8c09039e068431e8b0b12b614540be8758839f0ac415b83b11826301c07683f1081625d44bc848513ce12ec1788b7d0eaa158c19c82b516ce303c42885c9109a1b5c2b681cf12b610fc28a88230efa1f3c21884b30fa6182c0d684830fc230324bccc070762304c1f882b705621d542b183390b920ad415184370f12164421f855d005222dc0b78c090faa1b5a2a6c4b9007e1532216c1ad0859211e2a785710a911eb60328061136d17ce04088468763303415882b513960aac1518c0707620adc607897914da1d3447886c90d4a20dc33c895f03e212444e789d3063e07f620a84b30be61eb40fe47dd8a9e010c2a4432b86561f724e6c6750cf207f24e5cc15180e03b44af497981a6301a28ac5d306722c6428a41b192fe06c2086c093012a209453f89a2820f041c086408d982602344bc410d821a0d621eac33907a925764ae81fe93930cec19c857d15462baa4e3c84911c50f867b288e307c23dca4e1ce7d07ca1c2c46f45f9a06617e240ecc131f360b4440e49c19816156c4db47798e6205ac1318627865e1de20e5c1cb06ea189a4decc1515461d7237bcaa10ded26e65e58c0e81bb1b645148a228023037401a8010936f302c10f8c3f044126d655a897d169525ce18282eb169125ae10685c892cf06b43234133981a39f4099492982da254440840879552021a470cb670bad21ce60487c716aa050c18288e090b3094c4354763909a2f1415c475b981a39f4206cc0f1d260f6442c42af87e2103204ecc15041a0aba043cba3136d020e043809d01051c8e18f8b7d09191aee0d681ae8d2315a42b78c1e8ccf303436186668c9b2f0c607457982d60ff4435441d978610720a1c7c716aa050a12ec6850361048e12e87c7024625aa00ec01d06f114fe55984d396ce2d0222fc9dd181a1e0c607439d934626bc0d883d70739106604b809315662d9c326440197821d8c661841887c3238c33489b51ee10cc60d086ba86071c9c1688fcc85af25cc29f42d3981220bc2c9855b1815033639080cc852f0a240d14147909a1ed208ecc130e1e29b447886c910e6100207dc6bd02d9020633c8746803300646068837181d006659e8c1300320fd41f8875d181900663fb8c0b181220bc2a8845d1826006459e87ff0ffa00e425c829680eb178c2694039863e174c491401988be00640a38c0680331fdc6058c0d01f62114604882f0aa208a4253817d1826006459e87ff0ffa00e41f887ff0ffa0a0c59e8245181d00e601c8c0b045201d460982830af20b4c16a8081043a0b5c60383030e46304c19d86a907c20662040cc13181609d4040856f03321aa419d833112c205d41cf40fb81f6051c60340fb981603ec0248c0681f71fdc6048c0b105e006408e87f71812304c01c8691181a1d6c6098c150ba61fdc604882f0aa2302c11484a702fa006460380fb0282087438782d68eb730542e983f10eb6303a07dcc1301f61b3c198864688bf302c0248c0688bb30240c18225094d0c8622e845f1816087402981dd06420704604486f886e14dc252886e924b1c4c445431387360c4a15dc76f11e20aea2e7c4cd0b9d07e60fc8e55035219f47178e2d18d6395a0fac67903e9171e66e85c68427084c6064231938a2492028c23112510046008805091b708c44b3468391b6304208fc11f181102f605980bc8c6f277431b44ad8c3e) (q (ReplayFast.packedGroup 6 0xe1632c876b07920e0a10ac56f042907160e28578854f0e14153459b9f5e06da2aecc0d0d121a520bbc17703421cba264c55d1345023e60686c7011d130e34088e2827f3054201861b0919009e60380a5008a04fa011c027004512fe382866f18290d563b8870f050d0aee471888d1092130a01bc16b006e25220d3caa106a900ee0d6803b034e0aec606449786e2186c2a44427804a132210fcc0b0442168410f441d86d2074c42343d180a60a5212ec67104b90ede38786a484fb305413e8ce30ec10d5e3198744862f37446e786590f2a1fba174cc07099a04f215bc5590aae302448185c0856b30344818356843308640ee42aba066249a14bd02b0a5617e20a7c9750fb1012e025814e84d7304c021833b062d09164a3890083ff1c3c41a414b812e024c1db40e185d20382012cc0d181e0adc1588025018a052c01781ff106e2a844788a7b05222a142ce86c516a62b3449b41ff932200ba0a5c2b7004a302c1d788b71811031618f8ba30921009660588b71c5e19f40d4800b1b7602dc3c38e8d09fa009460a8c0701d2039418d904b18120a140768fd901a636947a48603181e41e455c8021061a40ac80d8faf005e390c46f8e890dd20a4c0628025182a301c07480e5063603b40a5802e818b223c3f48673103a26744c88a7b0d8a0a4454284cb0b3a2c5c5a9838307a2031425f414b933a0f1420240c798121eb406340c59cfa0922034c575084d00960128c0e80bf07fc6044025804a2d9c55c802f00be2f0c15182b5056e0aac24b8285122e304c14b802516ce2ae401784af0b4e166c60585710296302403481a1136e2704114822508b60d142864069932e1ed202fc24513d229344f3805f0ae2302a02fc1b5168100960628069004a1c4c603402595720ad415182ab056e1ef401284fb181e125c20e40258f7a017c14280c5068a0ad401782ab157212bc60589b7004a303c13586a1122e169c2cd8a4d182614344b7822518110316062884d1572169c4d58c0c818b0a1415a802f0556301c6078ab91786245c60980c503ba06844cb899d1605177e4ab88108acb2a8c34b418d859a18242b2818c8a130fc40b5820d12ed1416282850910923da2206cdbb016e1e1c46f840c874f20141d340bd91e21b245d980bc822b04540a045738e1e1f7a099cec1026622f22b1c6590ed6241c1c1453f9c96239a206cc0d1cfa223c206451d94da1c243dd450d87e2015a192c36f0649048e0b889bf102d007e3448c0d17661eda00dc01f0036048a24bc64310a20b0211aca0d04690bf61d482fc881f29b423b433d9d423ada17ec9c70cd1063e0c785e0852f19bc1f8840e80730c6c1d7402f981e00bc0778c0c805f00bc01c8ba3181900e6607802f10a22f0c5518039172e27a4141894d104a182c60688f10c5e199c0b84111981208a401e833c805f00e415b8021050a305414b82fd180e03b407280e906360ac46058c0f129a3a4c7ec80d31b4a1bec307902b20f2390c7d7901b092e29b47a48111181a39f41c183d91d0e1bc40178dba892f1d3460380ed12ea2972208ca6d182609a42b6430983220882017c02f06111006536837f8d921d22184c1f91d1a3a2437487e90ce639f425a800b09fa092c7cd830d097e3d441bf8f6b116e219c2828c091c5e3eec16186030a3a0f74291852b0bbd044660781110eda303217ecc150e9a100c1f88c130f9229b452f4297852e3e6c14282fd05a22d9c0108aa1209640ac83c830d1c8607e40058faf20360adc6038dbb01da02dc7ec860f02b63a347a488df09fa3a243748293111e1fa4339850d0eb50a5e14b8c0685fb304c60382978e9a03b414482fc847b30344228938818b04a409687ec807300e455c82851f5e008480d874d018a30546038dbb01a603b407480e51b4a0c6c7a480b709ce06a4005902b2096303c6058e430c1e2d9c746815b0c8213f46048e2f11be2c5c58a86031d120e0c11e86e908220a4c3f486731812180c7178f491fb241e41868c0d01de0bf414b881c85fb064c536897f0346297a14ec57d0c810a5e73e821285232d9c4ba8b4a82b72d5414840c5818a2f0c60740c596ce1ed4603897500722d9c155874d01da296417e89e7036a0314198830882972d5414e4057982609dc0b780570d6d048e13b833306c500e66058f4902b61bec7ec814b050a3ebc010901b056e1d3414b8975032629647cd803915520bf44f381b502460ebc29f403989ce06a40058e7d1d1613f47498ea1181a303c1ec8eb705260b4483c902b061a22dc6048787075e3a1c46f904b00710a5e60682b705621d34609892d032625f44bf8807023a034c603411d9826303414b811c824730345d18c0916aa050c477812282b703b4603414b829603b46034159896607ea0a5c28505560ac415a82b70042406c7d78fd90df61d344ba819314ba14dc0a580c592ea0bf43a68a5913ce06d452e8c0d12ea2d9c4d6815b155225d45b38b4d181e2e8c4228b5312ea2d9c4d689a3018a2aa40ac82730c820a8456688eb0235052e7a484e70352002c609897520f20ae46078e93181a39f481583d91d160c3455088b716ce1df427f8ea118121e1c46f89a3135a19040d085f70e5a217c3ad8055018a15f40ee822105261fa43ba817b044a20741a68555209614ec0a540398de200e20ffc03d045207fa142c285181d) (ReplayFast.packedGroup 6 0x301a0a8c0bb02da01544128b370cc6178422c413f80aa087424380bb11e204ac00381c10a6609d2095cc15137a0a0c07f83f4800f087424380bb0e1e155c0e08c1311e206bc0d686c30d7a10bc2bf815100aa087424380bb0e1e23c40d786bd0afe06b421786c30aae070460984630ab6197c14a827503422d9c2b78569000e2464323833b056a04ac00180c104ee301c3928191181e243448a8599027e29a42d282e107462bb209fc741007e1b3c10382d5029104ae2bf85c3126205c42be884d02ce1f1438a8b0908822bb409f8ba9175e26344ca812b02be102c52e4151890210cc19d8333063e0d6438a80ff0b82155405d816d182617342e8857f104a05441d789a11316162c22a85f682a3254c11381c100aa1aa45b38691181e0a746038459014a05441e546a9843a015421e8b370cc6051c26485e1895e01122e0c4b3017615fc02a865f052a06845b386630182166640680ff094e05b441287410b32291422c42b587ea03fc4b04007817606bc35e857f0d860c7c2e88359056a066425980ff0f8a001c253816d104a198c4a980c109922c243a081690b49164635d8432890f121c2c88c15157213dc5e18c0e8b23121c55c888b03fa133e478805509f613e40d781ad099e072c1068933180d133e3898c068143072c050816a890f121c55081fc885f304c19c85d3085d127e5b3815a890f127c44584870e1e133c4ba870f012e23c45b38aa307ea1f1447883f5047a1efc36186bd02da09740b88781181d133e7d78c1305a23e6c30e85c11d5617840d58e7d1d0e3a4c74e88090c06390c7178c0f1b7623b430c85c50a0a0b0c28b8c0720f223c402a83af1eba24d42c88c1306720a6c267843b090116460d78667035a16440bf862d063e031401589450221164630e83af1eba3ebc7cd84a311863eec24688e31eca3d247a8449f982a2e8c551826f181d123680d8c1305a23f44121830d0b36096436682970e4e3f642f780ed06e2127a243c591111623c402a848d11e2121a2c8cc1511e21f1c1fa44cf98260874010829b0ba6164448f813b109a133a246c61d0f8e11fc1ac81ad063e1adc24684910876110c15888d6899f12242aa8894890f1f1c1facba307e9120647882f90c6a0c7c243419d8162247c2f5873880f306d4466879080db01b403c831282b330345d981af033a0564241401d882e207c7a48881003a082223dc9d717421da2236caa308d911be1fc84a5099d11763ad84d0829b0534200445992a61322218cebf1816302430181ab1192270c31342f9886e1aa421881ad097623c439f42f39812154422e405b96ce016a037c6f318260f1426087f718121ff43ff89751542053c27885670d6606d417c853708f612045328a7b150a1afc378846f181e1c7420380b100e21164426895b00de2c3444e82f285f3130460984f1036a1ff43598aa1029e159c1e287f718121ffc4ba876112b601bc1cc803f0cf229b453282f9181e29ec542889d0c811d8660984f10d6625d453686bf14ca1bc4257846f08b2233c6074481930214dc2408a5a8c67178c2e68492890b3d44319437f91e20dfa229c48518190c4e2298c8908b10c461f884ef06260c423aecc110c3e1ad23adc3a70c32207c7ae8881062e082218acf530751027e18a8890812f303c04f809705061e0c606474d8ba625aa3a4c9d513a2123a031c06300c208023a2c61b14b11c2e2ab84968e0b0dc42a64701838e1c042874669918619a4380c8491ec91bf6008816a885b19e4040842d06ad1bee30e84ef0a911bc660981a306310c7618e878e878f0f1c4278e43074d1ad660880ed05ee0a1a358c8a9035d086610c8c0a8c4f39f460687f10c4e0f6474a86188d0f1a1c490448b9812158424541598ede056208fc11f01ea05c42be86b08d2b302c02982f7042d1a06473864b007514c6128853080cb1ec403286a288db2e844e886a088d31554234846d0f250c861908c068ce70e9c30c4671834610120f4c05303d119be3d385bc89e730343648bb300fd0cd619a8362807700ec4278e4311d9074627981d0848b12d427384fd067a0912286c50d182519a67c088668cab3e04444450f9f02143a282c7750a0919363ba8f6a8c7f19cc28246338ce63daa313ceb5117907e60fc8e8c801707e400541a983523a2a273c1a91d1912d60d4800a87cb19541f244178caa12d2208c6551d110f1e40283c6816f2014273403b816e0f1a018c0310075004e009841085a71fdc16941d983b2105a22bc01308ad031e0638c0a8c1f2094494421384fe1de2028c0510425182e47f8c0c8bf327443d743d187a2302a2b9c573182117de0528c0689ef26ac60a436586ca189a1b5c4f710b100461b58010812b025430545a1934e30520c6c4b70319006e1a2801a8a7b186c29e4503954609ba075cebf1c8607e46078e930b421c2c281860f01d517d61b885ce8bc306ac72181f90bee17e446f45c19c8607e40d58e8d0bc23a4c19e85f90bea092a0e8c4fd03a10916480850283a3091428140eb8b82240201ac03503a20dcc0754609816e139a2fcc0b71b7517de7468e890dd10cf66078e9307b20cf22f0c00b1d1a13f22e0ce8d1d4217da2d0ce93181e002c27f84fd07b239fc74543a58eca2d32022cc07014a011409c424984920e922bcc08302dd0f26605821d034225ea1d2c18b0749))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc05d8282808f297452d89950c79010605f8746802f305455184f68013070400b4007801208941148007017e23c4020831f008e0c7c5b380bf02f6303c31784cb02e1011e2aa87e3000a06b43bf8c0e8083304c004855b000e02fc05a870f043a23c402a8433086e0ccc2aa8041008e301c0fb814107961a3c017822f069607d2048c2690a91023643b813e80c7304c19c85d3086d002600380bf016a00245b38aa102b607d433f838f03ed018641780178376222a004c007017e19e405a8c13043a01540df85570cbe068400b8c15137a2e8c551828302f21efc21c80630d0e15740d689c9086a0024323405d858e206a00bc017035a087402a8b670cbe068400380bf11e2303c09f81ae807b187460983390ba613bc01082d9086e072c21f83390c3a0c9404e4017843a015432f81bf0aae001c33c80b5017e09d45b3856f0ad2005c407820100ba018c21781850312067c0cd40298bfe07d200bc1a1037e19e4478888b0142005c18f80290d861af42be816d0afe17b2014c42f0aae304c49088190f8e1e5c13089b0802f1874609818d0aae06fc219891903320b1c1038c0700ba249442581cb0419001e0038c1517463054551826f181d0026231827700be152c0488511030a063c2ee4007800e304c387821d11e2015400b8295005202ec00481ad04c200f407e81090281002600b8c130ab6089411480070e1e23c43f1883f019a01840148c13002e0a5411482250fc6156c003883f019a10d419d80bb0ba60c7c09386bd10ca0c8c575870f11e20022030c747028a301a01ec1ad024e1cfc3a38a69018203dc183828c805305440148aa1007900a64458c13002e0a54003870f11e2015403081ad04c21f1c01480c1051a301c00285550082011c1e5802f05bd01866098017052a156c112822902a2001c3f1843506762a842ad883f019a174c18f81270e1e23c424f802910ca0024575403d8ace0d72014c2610e8e12cc01f83c103f5005e0038c130e1e08744788055056a07043fb822116ce0684014831f1542005c0d68261022e12cc10281190e8e030407b8662802f304c0038151056a00a400b81c1154200f42b3814e807b015410e8aa1063e08840d08b670fee23c40308277000600f4344855d046615f42f640179542005c2b3814e802f015410e81c11826174c550831f086a0cec11081a116ce1ff43fb80bb024e1c3c030808d0d861af44328765036a2ba45758b53169e05942be80030fc6183c4a982ff180e051c22c84d5002d023618f8177007a1a1a014c21d00aa0ad40e0822103422d9c0a887f7000e304c5508359011a2a840148567029d00a620d81ad00aa08745b38aa104420684093870f11e2017c030811904ee1cfc3a38003007a00a453480f70dca24844c0816702c60b52046c43706660fd4550808d02be303a1fac3f50ace053a1facaa116ce01840b780030ff2303a1acc2b502a2001c55083590ace053a1acc1c115422d9c3fb80610056000c3fc8c0e85ab19ac5a54061843a015411081a116ce018460784a702bd0ad60a88b67098105de60987e3107e0ad20a8c1bf000e049c609870f11e205dc14a831f02a202ec16a81ad04c212cc406835885ab05446098177052a174c18f855b044a08a4003870f0fc610d441f833b056a219416a439181a605021acc3590e7e1d1c53480c101ee20b4183c1f7000a1a3c2aa8307008e1e821acc1190d450b5659a8796856b03344788747028a301a0a8cc1302ee0a5418f85570e1e08744788055111605440d682d5056905464458c1302ee0a542ad82250452155c003870f11e21f8c21a883f0676033415a86bd10ca054216ac0c1105a301c00285550082011c1e5802f028105462e9831f0f2e156c41f80cd024e00245758b2b12ea303c43b81508013301c052814508d61d043e580090b490ad6130874709661f1c33040cd819a029460342959826156c00381270e1e08744788055086610dc28081ad06661cfc3a3855514d2030407b87210082301c1e581410f4200bc3d2888b072202ec0fb41779542015410e865f0342001c5b38c0f10f6301c58581270e1e2454250815f0b4a26344ca853d14b9057e093870f11e2245443d87f9161603042d2874080bf017c4b141518afe303c12e813f90f616f44a687b481432a9c3a540078142001c609870f043a23c402a813f038202ec3fe86ed154205442ad8481067606bc35e87030d3206d20a8caa10e1e08845b381a1100204ac35e8407143e2884581413f81422a840fe412b95421c0c0da8b4b15961a6207fc6bd035d0286003808711e2304c07f855b0e1e12042c8831f0676001c0d783590d7a1efc05080bb0dda05b42bf87030d3102864788c1301fe156c38784810666164418f8359096610942aa832d037e001c02a888b050a133c0e5820d01422d9c0bb8c0e81ff001c10e805516ce197c0d0872f181d001e02a84870176234c00387fd038223c40d781ad0d7a05b4381832301fe08a4112802b063e0d645b38b4b159a254c3208c0e81ff23c4387868b16ce06845a580ff159a254c58440ff86b22b244a98b08800f0154478821d0e1e121c05d812b000e13bc55c8c13035e06b436186bd027e08a411282270ab61f8c0158481063e16342e885cd06760d6438a80ff02a21a4460384c7008905460e0821d00aa10f40a886ab014a) (ReplayFast.packedGroup 6 0xa4c603806b018602fc15b8e57014e02a41c187b90176304c16883f1030a23c441b81d91f361c3c02a818f0e7225d420c81df10b61bbc376802f05ee3024717819f20f212ec7d7814111da3a7401e8e7d0c3220242e2863f1ea205141618fbb0a3212344718f6507523d741ee857106d21a541e782671b4903ee0b3814d017606140358c0f031e2cf441b84cb01f6114c2c141f585062e8c3f341df981e06140a680bb031e25520b3c14d166e01aa0a6c185181e20dc49f40fb91e21e0408785bd12a603ec23f40f1908a1a32035c185031e03c45b3806b078a1012035c1850e1e01ac39c8c0e81e33054422893f01760a0c2d0406b83ea3d74609816705a23ebc7cd81851c86002c387818f20963f647a48c0f1d260f6441b847d09fe24fc0d580bb03f20cf41498047203601ac5b38f730f7226140ef406b8a160b0c28b852303361d5c7e88fbb1186202c404819f1d39011e5b38c130de6174c0108c13067206146078837127e0754387847d181223c402a8c07016a0bdc17c814100d6156c0148047054a0a7c110814d0eaa0cfc0d08bc301e107d6387818503ea1c3c4cf885b097625d43778c1302ce0b447d78f9b0de606140c7904b1e9201546078e9307b220dc23e893f1c8606ac6048e2f0176002c0fc819f050613fc19e8e9d1cfa0a4c404863f0586145c30183d9004a304c1688f9b1fb23d246038dbb05ee003c0f488ed015618642e28f51022e3eec7e8875704ae066c0318029057907d639c8c0e83e3304c03183d504ed077e550810e82cf2d9c0b3401587e2005427a8456833740ac0cd419f9cfa3a1a0cdd01b061a2554366852b20f20aaa0c7c8410ffa24fa0c4c37d0c3616ba0c2c007106e303a09bcc130ba604da0bbc35b02e105a6471865480f7129419c815100c61e3403d83a082cf1c5c4b489db077d05963bb83b882c712f42e240619cfa3a1c47d8f511eca23c403088e30c5a2ea42c0415fa0963e6c7d18fb71f9a1c9c1288645085e22cc56e824682b72e8c31b41518672174c3c44089982612e4044842e829b03040208741035a0ee20a2cf51022d04fe5b3831c827310f4581413798260ce40318817123a1e2403d412791920b92020c0c10081043e229829c8213030c05f842a808f304c0238113021e0424169843282333024609817d00c6152c13b40cd980e02943908138816b02d406641178c9a19a208ac2250611040e2bf86670539001e00388b7181103f621f821a814300a435b406191e239f43338e87094623ec455404586e212942a940298876110c09b401f96ce1bfa003c975003e001c38783430a89007e47880070d92015410e801f008e07fc05a870f14da01140fb868f045e07d436488f10715007e003897504fa301c00f870f000e29b4022821d00aa176401480fd06e60db4073849b02d605040bc8061016a02840fb81a30d1e2994117899b03ea203c5a240fd980e007c387800714da011410e8055013221c44e781b51116252c05083b700c20e42014c00714da301c38785d911e2015407e80291062127405d891f0ffa068c3cc807914ca0c8c49e899508f100a6603870f14da011436488f10aa6161c445834b03fe02ec01440fd800e007c04c8871139e06d46078b670481028605a881900510186536870f11e205341db4045818202fc1bf401f92ea301c0038a6d0d921c3c478827d003e0dc430d853d0aa607fc458834b00c1007e003827d14da301c38785d90aae23c4364800900aa1b840c98a5b0132273c00f8225181e01141fb836f06ea26544cd853b036a151c2a08aa1079222bc445401f800e06fc5b3855711e21b240048c0f04b6007a030c0b500510116603821d014a18ec1e587210e85002601f867903fd001e609800707e212fc2d040079826001c2528975008a001c60984b7096200242ad8227045612ec38783ef14ba05a46038061182a01d43578c0f16ce243453d8aa10c822d2c5a982a080c31c3c52e899b01410116478870f000e12ec0048c13096212dc0308975008901ce43d887705c10116113822b182a01d4609855b044a08a410e805507de29742578c0f08b601142aa8073020618443c987cb01fa00aa081c2270456305403a8c130ab6089411482150f261f2c01580fd850206b4358406192ea018460740cd817e00a2030c00709760bc43878a5b14ba304c25b8c77096200242ad82271336265406686911786018405a82f90b9a005a066c70f097629744ca899b00aa0f245548bc3160501865e1828304da21fa023c1030229002600384bb1826087402a84a5097200241108b670342018402a821d008e002429c827480c32a8438788f110b6170c0a78169132a29ec5a98b09061e2c5c3b387410d861e12023ce430c06001c05b8e4b11ce3d2410e805500c2087402a81bf0cbe09d40d0804680c301841108b6703422a840ad8e2f074e2324550815b061a40ac8258c13097236942528fd909763e6c38784c112ea216c2e1814f11a636ec1f780a102d2261c4ca8a7b133e2d4c75f90791ee62c247ae8b17159e0a841c1901b024e3aac0ef4047800e304c25284bb0e1e216c5b3870f000e12ec60984a5008e303c48a890d03e23054478899514f6051c29985c715421c8c20f82a11611011e0038c13094a12ec3878ba31552011c1378c0e808f07c4023898d0c7902865598a5b1682)) (q (ReplayFast.packedGroup 6 0x1862004cc0f0d9223c45b38837181225d400480790e5a056201ec9750079028e55083b280d715f444887c507460d4a030c8410ffa222a01ec88b0ffa07da00fc8b7003e0b447d780c31f3638bc33e8c0f0356139c19e80eb1e923a4c1ec84b509fe0a4c0c78c1500c2302401e8b671cfa3a1c74e85070586145c40484530982234c7218aa10296187c3018f5d20f2412c1d386190b8a3d440b38f651f7613a447180a30afa01aa075c141181d030e030803d1812303c603818f182a1c3c36488f116ce00d44ba8a6d001222c43968106807b007c6078e931812180c75f80c3007a38bc6dd8e4311da3d2401d88c911f63d441688faf0cfa139c19e89011f36059c7dd8fd1048a18fc16185172036090c7a480ef15423d748258faf1cfa18641f081b704b2052c0cd403d8186007c7cd8ebf1c5e19f46dd803b09ce0cf4480824505a23ebc7a4863f1c860b0c476803d0a2e23ec7a881671f763f447a4830d031e30540308403003e12940a88c091f360b443018c0f07b23a4c7ae907920963ebc73e84530c321fbc40f83e1110206dc2688259049a095c128852d0c9e410c81590328187303c36488f1106e06bc03ccb67106e1c3c445883909e20f1443c807880db301c02481570185007e4ba8c0f1812007c0dd8b6711ca1ffc5508b4b18262ecc364883700da12cc08e82cb0d39007e4ba801e81ab37446e7876b0f360fea059ce93181e3d740bb88e300df0c5c079401f96ce30243968c09181e01844788c130d9200246098837017a007c0ec406d95422ecc29086f4803f25d400f8c1318122d9c41b818f182a13042788bb303820efc3598c070d82079426680d509da02c444f855500da01ba030c9750e560182014cc0704ee012401440619c5e19f4607806101d606ac273833d1c8630240c782d11d260f6425a84ff0c063ebc02f8f491f360a4c1d388c91d3a202428382c30a2e3e6c7a488f1182a0fc41688fd9106e0f647ae907920963ebc73e84530c3217147a881671eca3eec7e8875704ae050480d86cd0c8a1c9c0db88e30166028c25187ef0b7a18bc3e2846508fe0c7c092415f9b7606720a0caa102960a444788975003e2d9c4598add159e1bd432086bd0c4903ae60980611812303c02fc97516ce1cb441b8aa109e20f140a085210b3a0fa41df805f14b21b0454280090bce0562030cb6718123afc717867d181e06ac273833d1202063c60a81f905a203ac72186031fb241e47d78aa103be0a447a48f9b0c7e0b0c28b85731b76243448a88ed119223ec0b38fbb1fa21d5c12b8fd905a23ebc33e84e7067a24047cd88ed119223ec0b38fbb1fa21d5c4788b5307e225d4607883707b23a4c7ae904b1cfa01840db815f0e4e12e412886171b4a117426d41f9981e25d400f8837182607de44588710ffe068a0efcb67078a10120eccc1317661b24478870f111629b43a187fd0ffe22c437880f9017215da00ecf5d003901de60480771241017e4ba889680bb0bdc26a8c131812158419c81df0aea15ac0ec8c091382017402f41d988b60be41dd83ab03b1077e26a8c1307d61a5413b86cb00ad076633c86d4833f12fc157418f831e303a0cec31707b9063e0778ab3029607d20bbcf531eca130a01ac2cb037600d4401836d1171029e6098c09007e2572051c0a3014e128a059c0af0166128a0b3cf490289021e60a8845010d005e60a8bc3002d053646583c68233304c7cd82d1102901de03b85548113304c1f884b901121924179811904d105064798b530e35033e4c1898911c9022e18d84fb019e022c3694107976620dc31784cb0b7a05c4363815882072d9c43e40fb837e1c2a07ac81f05f9030e60382f700420502035cc0f106e2d9c55080ef10fa19040358624817f1a542bc40b585763e8a054c0550342197a020c5bd02ed00be55082988017002c0c280550e1e303c0208c13005e235460384cd016900be0208c13181e00bc60a80a9001502d660388370e1e23c4434819c81531b2441b870f030a23c449f8739083206d430f8c090002301c05a81bd127620d2020c0a9001600bc60a8c0f0e1e061447887390c3e02fc35e80c30bde01046038035095a0db449d40c3830a002c6078837017e1be45b38aa100d502fe005802f182a303c38781850e72187c41b893f031e02a44788765036a00040618b6701ea030405f8459180e291c0de893b0e8103d60c28c0f106e24fc05d81b516ce254c47881028187187c25283f906ce109a054cc0f106e061420c8c0880d71e042de82b301621b4414e8891180e256c42684cd0fd9011e08380f502e100f673e8e86805f00bc6078bc3002d00be422818511e20ab438788e90176002c30f8c0f17862aa42368697182629545288283005e007c2fa8c06801723c40c2800b182a211438788e9017630540c782830b41002e0058185007a263c6078837127e02ec387818f0db900f6005870f14da216a005c06b030a303c005861d0ae5002e01e8a7f1f5e304c1688f9b01f61ee460783d91d26390c00584ff1e9236ec3048e4b0d02139c19e8293133e3d7428582c30a2e030c72b88370e1e3f640c287390832077c0238e2f20f2406c476830d0a46232474e88091016230c7dd8fd10eae1b3414b87270b36238c7b28f51081900f660783d91d260534721800b09fe3d2407d8dbb0c12392c34084e7067a) (q (ReplayFast.packedGroup 6 0x6601e8009002a008460a80050762094c12a8018807b22dc6044021981e0054004861d002d001638788f1181e20dc0028c0f12ea2d9c550878100422f0c44c80408043002400a854f181e015c02e897503a615245b3825b067200cc010400598262ecc364874314da22c41c5882d000a00f202ec97500ba2a8c5e18b671132175c020405d8012005402b8c150762094c12a826880530664014404197461f9c4f389e9154620dc47880ef036a07d41d2809515c6010202bc009002a187400b400793d22094387884513d2279c1418585000e1fd43094039878e3a1c74e8c1305a23e6c7d783a70c3217140a28f511f763d947e8875711361c9c0db88e302be130a01bcc0703d202ac01b40298962018a011c0ab03d1008660a8009002a074c60485510df6187460983b1053e24bc154829b07e2174c4ba870f11e20084603802900ae008c09d8039042210b42c9402380460cdc19582f9013a19e43e6405798260fc42ec8537026d008e604816f0aaa008a01ec8f10d9207fc33c8015001230243878a6d0e8625d42a881d318120084603806d05ee176401c881302dd00e660380a502a604f201ac39b002d005600a8c0f178621142b289e913ce06d44454015916e0052012c27116c60bfa00fc4d70c09005600a8c0e803309a42a640158032304c1688f9b002a0c3480d83d9003e3f64717867d096a36ec01d84e709fa302430190791d7e3ebc01a86e91202092c01c85050586145c2918e7d004a302400c9079003e3f6400a8c131c5e180c6dd803507b200e473e901b05a23ebc7cd8ebf0cfa00ec27386e9120212d427e824b0a0a0b0c28b8523061a0f9c7498e4311da186440f8f53022e3eec7e887570d9a0a5c39381b711c63d241d440259eba059c7dd8fd10eae390c36688ed052e1c9c0db8177103e18647494019906e007c01e40158012005401288370032222a01cce2f1b7600ec73e8e871d7e270c3f840358076232472188ec804b20dc01e801f8012301c60a853d002b005460a8845111626f44f489e70369005645b8009002a304c00f84f1004a303a00fcc0f001213bc00a88f10e1e1c6441b8c1314da23c438786c91812018401e80b901f62ecc1354015981e1c3c4788015012e2e8c55186a113d21a0a00acda51c86302471783a71d7e3d2401a801f002a10c46dd82d11f5e02dc725814d09ce180c1d388c90dd212d427e8901049618fc7cd82c30a2e406c7ae81671f763f441218f511eca41e41ec830d1d2602cc0db82590d9a0a5c12684d11cfa1d6a01ac01f001213c4607802591e21c3c41b8719017a29b4478870f0d9222c45d9874300c22a840da8b350172038c4108170803f303c0048c09002a2d9c00f80250ba60fc438788f1106e1c644a78573122a19740c280350672174c1f880090aae1c3c4788371094a01ec107878102fe291c333812304e100d601a81ad0d861af41dc81b514b604bc4d485ab053900d601a85a500e606ba01ac8b1011a06ba012cc09067200242778557037e010c24b803d106e303a00dc1e9180d005645b8015182a2114445806115661ffc5d18922802b018400a884511161ffc1418783181d005683c8c0f00c2369405b8e431c9605342738c090c0638bc1d388c90dd212d427e8ebf1202092c00481bf0ae21c3c4788faf07b220dc38c87390cba0c846038dbb166e1ffc59f821d0342014c1e883890686085c11688ad1d2623ec28280151812301c26a870f00122cfc1a181bf043a15c41c48053042e0f44113822b0ffe062436e8c130ba609dc26e8063096201d424c834500ad005680d830d11a2076413b801b002a03cc7a9864d0e02145c0128c0709aa014c30d81bd01ce00e2012cfd90dba148c7cd81171f763f443ab86cd052e1c9c0db84c31cfa078a00dcc0709aa014c10e813b0aaa0d1422d884d16162c6400d401f92fa25fc59f88071115005626a8dcf0cb204842aa834506250026051818f182a00d4609801f0012009460380150c3e11ba00acfd91c5e19f425a8c0f07b23a4c27f8dbb0076139c19e8c09006a304c0c780151e920a4c186901b05a23e6c301907920963ebc72188ed2056232474e88090c7e0b0c28b85230a56193c82190330d9a1d5c7e88fbb028a171473e86188047008c2c94015806a304c603801f09aa014c00480250bd602ac604818f00ba305400780150e6208341d8405d831e305401a8c130ba60fc4603801f09aa014c00480250bd602ac60481bb054a1c3c02e8443001e084c19c82f90cf2215201acc0f003e301c0048c09106e063c60a8035181e3024004818f182a187c02f403580be00945508bb3006a11bc0a5811c80f337443cd8dce801301e4717867d1b7600ec273833d1d7e24041228c090c06303c72188ed119223ec28280091f360b0c7d78c1305a2145c0c78c150de623c45b3801f180e135402983d91d2641e482581bd094a1c3c39c8719043a0704073902b061a132c7a48f51028a3eec7e880c3042604540f840c3a036090c295864f208640cc3668259036e03d473e861880f338bc33e8dbb0076139c19e8ebf120209146048603181e390c47688c911f614140048f9b05863ebc60982d10a2e007c1ec8e93031e41e46048fd90e22180c7178f49182640ac1688f9b1b7623b48258faf1ea205147dd8fd10eae095c2988727036e238c1d4881f1cfa) (ReplayFast.packedGroup 6 0x301c60880d305ee021413c86e704aa094c045840902260e7a045c08b180e002460882f7010a1b9c129854312da000412a8b670c86034c6078279059e1dbc16480270b7e30244ba85f9011e301c2a1831b04d2153c048832f0b9615a42b78759077a1a440a4895b07be1f92047cbb31542023c24a8872800f30243e38bb315422d54003408b8012301c2df8c09004e304406982f7010a09e43b786e70c8625d45b381a7092a13c418240858012304460385bf1812074c0ea8b6712ea069a01cc95914fe037201ac8a31109009e0458c07004e002460880d30c3a176c2cf85bb18260bdc0e9864304f21dbc2df8c09071a06b42a184b912320832013c08b0012304460380d318260bdc0ed861d0bb609540e98279006a0dec60380530ae20b3c30e81d305ee034c3e1806909aa042c01380d906360d1c2a48039079a02140a44035811600246088c0701a6304c17b81db0c3a176c12a81d3181e190c13c876f0b7e30243e383f10a8612e41348035041a2d545b3856d065a256c60487c712ea2a8426587a9014604244d4802581960092051c5bd023606bc18f8966812b268c08087b48123150c3eb408d8eca1492045c009180e16fc6048975132502261b1808788e611d460f40838c9614fa040c049044501ee02b90430476137c0244065a03e019203bcf490c7d01ce128852c80e3094481a406d8d9a14b2032c6cd2069018e7de8fd280c33eec28d405f9f763f4a02ec4b509f9015e83c8534809b41e42724049a0f2138a020c0e5017d00fe2ef816c806325c4018403d82a2304a01dc83d02b500e61f88632802f01846084015802a0f92008c1c306d500360068010802b0f1c2084009800a19446078005002e021c00a8c13180e00e400282850016002201cc70f11e22a845e586f90e3206d44ed895716ce04ac58640378586146200bcc07181e005429e8016806329fc4a889ae804f014c0eb838101a1005600a87ff000a1ff43768716802b25d400a8b6711c9005600280f1182a00c401b8c0f01de301c0138543037e0da4349832d00720052013cc130dd6009a01cc61d127500de45b8c0880630014005805a804f209411881e6804b037c2154015800a2f2c41b88f10e1e222c41c80150df2197459b81b50ae2014c4ab8138804301241104015800a002c02d40098c3e11bc5b3895912ea06ca002c8b7181e005c6078021000a00245d187e713d223c400a81d30736002c2dc84f909f616dc2d38c090e1e211455c8c0705ee1c4c4258557006e00640b5893304e602ac0d68031047a1e8c41284b3004e29a45388a450bce00944dd827080430084607403589f213ec2a18509041a304c5d9808a804322dc717867d096a00540048c090c0620dc1ec8005182a13bc18684f909f6324481581d3180e36ec17b8713007639f427389471d0e13f400c80371256083413189331eba36940d688f108a606bc45184a300422ecc6098f9b1d26011474e8fd91012092c28582c31e9200fa010cc09002a00140048c151922301c17b84f909f61c4c0e98019125623c41068933035a05ac0ba8263006e155c41b84150f7e1d940104025835e229c450877f0cde00943c04027980e302402c85d90cf2009c03888b480430014004801509f213ec41b88f1082a1efc0d788a71146228422981750e261c3c0e9800b157215045b384cb10c205c460988b1012a020c29b8a7102da01dc4a98459010219040098a8502b9001645b80048027269466789a8800b0014607897516ce114c5e18aa301de07d404a8890800b303c41b83d91c5e19f46dd803b09ce0cf47498c15096a13f460380210012302418680150e1e180c00281d3006a40ac1d785571eba004c06288f91b4a00e407682a31fb23d241498e7d08a618bc74384a31d3a142c404880b038e00fc536840505121edc35284f113a605b425989cc807300546038c09004230546078035002623e46d28009075e3d7481585e90bc61c3c4ba834307b238bc33e8dbb0076139c19e8e9320f212d427e82f7061a180c002901b03a63ebc16280e11cfa0b341f18e871d3a2024125850b007a29b46098f9b1e920b4402282c30a2e3f6401c403d8042302400483af002a301c60a8c0f006a004c22988f916ce2134387897511e2002c01e88b10b561af44d4895301de175201fd07920363ebc60982d10a2e00e62918e43007100f65b38aa11121004e004801503a630242ab8b67109a1c3c4ba834311e20a7c158825304aa163c00c816b04d2114c0008aa101de224404a816d0d7a00f429b8a6d01fa004a01ec5d9116212b433880a6806b00540048c090e1e00844ba8c150686303c0e98c0705ee123c14f82b104a6095401e8557003209a403287b10a9200d40b5403d802a0024387802112ea30541a1883709260c7c317848f04aa094c158845311e2002c60383af0aae006413480ef16ce132c0b58171000202540b6811d0d7a15b419685f312b6036c4d4403584220c9c34d40218012005430e8c15006a303a00cc04d0395001e064811e800b00640038c13000a002400a81d3181e005c23689750e56153c42b88530a22144c248803304aa024200cc00718260054004861d047e1682003cc0f00322e8c003801915462e8c6078837000a002400a81d30aa21c1425c803f12be09bc044819f0041001e60482dd000e1f9a010c4eb085d)))) (q (q (ReplayFast.packedGroup 6 0x303c1ec881f02ee3e640b38f5d118a018405c813d1f5e017c7ec875704ae02ac7db80870c8605341868dbb070a1a7c05281b109a201cc26d807a810f304c7218e2f074e020c05b84e718163024301815700ba3b04480824b0366305460881bb180e0bdc73e81270c4e14147498101181e0f6440f81771f32059c7ae88c500c225d401b8561128602e47ec8a6d0d920d54294828701c61dbc02c80e91f5e40ac45886790e62124418f84ed0dea089411483fb032a1f141bc4037836630540ac8c111812301c0db8f991d82390c71783a7010602dc2738c0b0c06055c48081bb05ee39f40938627181e0f647498101103e05dc1f388c31826190c0a68bb3025e1b241da901b00ba092c28280b91fb200dc7e18fc50d3e28f4095876f018d00de01b902b0a46021c3ab85e5027a3eba0dbcec11c8638bc1d38083016e139c6058c090c06055c48081b3182a301c73e81270c4e303c1ec8e930202207c0bb901b00ba092c28280b91fb23e646098f5d02ce04f44628faf00c2017c29187572056021a0acc1b3182a304c5d9812f1812302c60881bb180e1b2460783b52036390c71783a7010602dc273860302ae01747608901049639f409386270a0a02e47ec8a6d1f3214a43b788b1036e1bd47a489c50f8a05147d7830b006e179429187572056021a030c15907a6018205cc1b3182a302c6088c090376304c3648c0705ee03b40de86b50c52303c106864300022ecc0d281b7076a02e400d41b7982629b43648bb3063204d41da812a8367304c2fc8c0e836330243018e2f1d8239f47d7896509a216a405241af84f629b448d81230e6506ae0f081f30a51069e6098a6d0d92274c223813512061b2441d819f0f82228c43a419f94da1c24145851c833b094c12a821282d322fc055cf5d0155028e7cc8c130e5225047ae80a282c719e402c4087a0360c34043407b80e201ea06cc75701b220a40a9c5fb2082009e297802702c505467a4815281ab3d240a8408182d223040ce80d5010105d60b3819d0a4614ac02b823b00920624414875701aa3d2405a413b975e04ea0b1c17502c6088a0cec2d1006d021e2958086832b05dc46185e50eae095c46288c11f6e1ca41f9852f00ae065411d40818a461d5c040419b87e614bc02b8223032b0124186818883273edc031875711fa0206414806d009a0624040405180a209247a981e2810702dc0418c0a804f4114013404da08601320c7d04305b50626821802682ff408481741779ea619320bad04b072d015e825805682c7412c27040618a1e01820afc2c300c105760e3851682b7143c28b41598a1e14620abc8c90dd1054e15d865482a30aec7d240e181c2304208bc117181905363a88c0c817f187c05f4035806a3032045cb570115052e12580768293187c0c9411f97462aa41f889750d9229b4370811f076905063768a7f104a296209ec2d7176625d420786c9076904ee5388b53083d026e30f8765138a1cd4329816d127a08d404d41399b4a0f1c1d388c91d3a230c0b3831702c504de4bf8c1314da1d9435f86f0825f304c5d989cf0c1904ae5368c0d0d921bd43a188b1049d02f630f80bc80430084605401d9cfa36946078e93107a0f644cc801c81130ccc04441259236048a08ecc0912060472091c6750b59047e4e8893d08f6119c356401981d2006208ec7fb0841046e6078e9307b2131208cc7d117962c5c5b38aa10c55045e36186648203302c7218100822b406c18682a68227303c00185bd181e2f2c60581bb05ee08a45b389b70342122436c86e482171dcc3878300820f3ebc16885e48203180c33940fd9f5e046207dcb670c8103d6364883481e719e427640f18c460d52075cc151746140a073c0f90d4d038e60881bb05ee1d741aa847681c30bdc336828681bf037c608409f95462e8c41e8bc3013d037e38982f7057d037635e828e81b3136418140d585a21c1a069cb1710d9008611480208187187406140d18892113424940cb8426008e60382f701ca008a061c4ef083902fe076846e817b271438b40b385c605c2055c1771f45029e186904080bf36ec6038da50bca017c7db8fa302ee0354124404587da18840224071a04201c2052cf490411028e39489650c02231c268409993ba1c5a048cb5511b9001e6078007182a2f0c5598376811f30544ee8ab307f900e64e28038810f20a403dd04b00f500e65e58038810b2294419408381060f1a013d04b09bd006e4ba84d2801b410c1d64009810e05ba003c009180e16fc0428c1105ee034c60480070c3a003413c81130f8500365b38aa10f55001e0048c11010a003460380d305ee006c0558c0f004e16fc604808f04261bf400087c717662d545508b670f2e0cec1b087ab169209e40ca876f000d023e60881cd04a61b9a045ca6b120a1cda003cc0904720c140034085981e00246088c0705ee034c042861d0c3e25d401385bf1812026413c876f16ce09ec3c78ab50116274c0d18305011e293c048408b8012301c2df8c09004e0214608861d0c3e25d45b3878f156a022a04cc009180e16fc60489030012301c2df8c11010a0754604861f04f60bdc06980270132068c0478a4f012102660048c070b7e3044042861d1812187c4ba8b670f1e2ad404580268123301c33a81b108020154485408f92ea1c340c9408b8132194c39940858012) (q (ReplayFast.packedGroup 6 0x30440098023011e0bdc4ba902b017e3f640298ec11b4a02dc721808309ce251c48081d103760634607803b15420c3437c8bcb07b2256408c813d0e5e040c33d84cb0f9e3e6c0d08b1912360e0c4db8219044e08ac2ba83c3011215540bd857d04ba0c1471783a71e92049c31f87f100c209246dd4051981630440dd8aa10046023c60786f91796301c02d8b6712ea29fc4ac85b10992040c33d84cb112216f436180cf017600fc3768ad115aa1cd437a83290905008e55085f10045009e3e38b5516ce240c03f8aef0d861af42be8305004a04244494023981e03ac60783d91d82008c3f88e7d1c5e0f1c2da8e928047301c6088c0900ae003c013801307e201442b08c0b0046032c39882bd002205f4550884d034214545b38b0a80a3406c7608da5016e38bc1e384e71cfa07444a389010a0a30440098c0700ae02fc7ec83e7004e0fc46048dbb05a23ebc60783d91816390c815860300d609240bb815d0a4601bc3ab810702a2014474940579c5e0f1c6048c0f07b23b046058e430c060e9c73e80b90026301c1f88c0f00d6004c7ae8ec11812302c3018da51c5e0f1c05b84e71c860e9c0ab8901126a36ec73e824900be041c7d782d100ba052c0328c07182206ec0588fd90eae095c46280272056303c1ec830d0a56015c111804903120fcc3948fb701aa0294749406b9ba2373c3ca807916ce2a84265829d1122158c4ad884d08c101a65b384cb154237446e7807907061e743cf879500d501967ae815b1e92181a02fcf5d118a0542013cc09004e01946038c11001e303c3c189e91816032c03e805e80cb3b046048c0f181638bc1e38e43074e30446038027002640ac80d80bf1fb217e47cd883d1b760f640468e7d13321fc41688faf1812302c3018da51c5e0f1c05b84e71c860e9c0ab890100ba092c28289090a460c345b384cb1e920e0c0a28249020e0c5405a8e9304120362013cf4912ea1f6c0328ae30026301c60481cf105e2acc60580b11fb238bc72183a70c06303c5e1883d0bf20f1c6dd83d91d82023473e89990fe2009c3618084804f38bc1e380b709ce0e9c0ab89011f36059c08382d11f5e01740a589090eae095c7ae860716ce128c4608fb70e52009c7ae8da51102092403c8890804f03f4038902b004d01960098ec11812302c3018da51c5e0f1c05b84e71c860e9c0ab8901181e17e47cd8dbb07b2301c41e8065015a02bc1c188db02ce041c7ae8f490c0e22940e7882f01623f641688faf00ba052c484901b0a462e8c18689750fb6159c73e808704922304440902b01b101966048f49039e20bc6048c0b01623f641688faf1f3602dc71783c709ce01743018e43074e055c76089010296242480d85231eba02344cc87f10946059c303810711821d5c7db872900ca40ac03440a7814e0c1202fcc0f01d6301c608800f00be08340dd82f700262a845e18b6707e230445a58acf0c822c2c0d086d713820afc2d186ae8173049c3f840b198220bdc30f80ed0b9e1d744a182530cb5029e41d80fe811b180c73e8126811705941ab408786f2128c11286c30ebd01ee550827b011901ce721811a80df406c186806d1052015c0c480490445009e168872901fa05fc053802680d3406c186815280c30c540ba401b862a02d2009c01b181e09ec00987090e1a0bac09f405f89ea10241b24037982a03a4072873109220c7c09a86f501ce111a009cc130036303c13d8a6d12ea048c0d18a5b182629b400d85ad0cf2303c2fc8c151816304460382f7006e187c0768403099a004c01183670ea60674398836501c1004e609827b14da048c0d186c9120622c438f808b16ce25d43c78a65156a0bac54286df11aa069c35c803501622eac0b882e90bd6253417d80551366004a01bcc130116240c3648aa117662d543e3812f15de00dc384870d16ce25ca01bcb551542304c536871f116216240178b6501f22d243c787f3026d006e0d98c150036301c384870d0ee630246078c130d922ecc0978160803730440d98c15006e304c00d8061181d006e0d98c15006e304c608897502922a1453d861f1b7602f47d78b67016e390c04184e700ba38bc1d38c0b1812180c0ab8ec11202052c7ae801b1fb21b247cc8aa1176616740a78f4915c2202c2258c0f07b23a4c45d81390fe2057c303805f1f6e018c3ab82572056132c0cd812b0e520d04415401b836630546048c0b18261b24550812f180e01a4085891b0ede0694082801a80d3304460981b3182a00dc0348061181d01a66dd8c0b1822406c0d98c15006e187c7ec8ec11c8638bc1d38083016e139c604860302ae2404609805d1f323d740a580bd1f5e3d244058c0f07b23a4c45d81390fe2057c303852300be40ac0c94061954229b43648975029e05245a98a7b150a1d9c362405f9b4a02ac03788c0806f2a840d98c0b18261b2405c8037181e017c6088c0705ee302460a8943001e1cc40298561037629b426a8069033a084c1aa8529092205f400882cd00b20c7c255854b034219e406684ed08d215541a2833516ce147c58586c5109a1d2452f405f810e190c6078c09006e15840d98c15181630440dd8c07182629b43648bb3025e0ed402f82250abe058c245405f9826390c6d28e2f074e020c05b84e718163024301815700ba3b04480824b036630546038e7d024e189c2828e930202) (ReplayFast.packedGroup 6 0x1b242fc841301ea1bd445884910cf212cc344889108460e640dc87cb02f60f6c016403b9f3623047db87290bf64104006818f0476045403980fc80670054815830d203630246058009181a001460881d30042301c0588fd91d82369405b8e7d035238bc1e381d1128e240460783d91d2616d43f885050c3a00741d78f5d126a008c291852b0aae0b446448faf0a9201ac019800918123034605800518221874603801d075e008460783d91d8239f471783c71d2616d43f8864304a6015a019cdbb082e207c02f81070eae20a40198f9b01563edc39485fb208200340c7823b009201c408a4033801217e42098042804300547498c0f109a00246048c0b181a001460881d30c3a3ebc60986c91766301c17b8019003a250c5b3802106de09a410685290ede1bd402884b3034206e2010cec11b4a02dc73e81a91c5e0f1c0e88947120230341ec85b50fe214147cc80091812304430e801d075e059c0af81d30aae0bdc6098bb30d9204bc186901b20562a842a488e101a617e41da806900860cec225812b0c5203b47ec85230a5636ec20b881f01563edc03187571052013411d8049001a41042fd8f49014500566058009181a0014608861d002a30241d78c07003b002427d84f91822187400c896c802b30346078c0b0012001460881d30c3a0054277801d06ea0dbc10680f10622304c3a48064803b00246068c0b000a30440e98c090aae005460786fb003a0ce40198c0d1816001460880090622094c12a81d30c3a13bc14d809717860fc455083390ba6155c5b389750f0627a460382f700321d343ac82ef12b61ea43da8acf0a2a06845a6818300420254257850c803b0024604855703a61bec30e84ef182629b43648043065e00741068019180d007660982650075005600480790a82019c0048c0d18160014608861d00f20dbc1ba820d18122d9c60782b9180e40ac18683711fb2406c7608da5016e39f40d48e2f078e251c48081d100ee20f44cc8aa30f020e0c6dd80150c06065c3138f5d126a008c291852b05a23ebc08f8f9b1c86243c0b3818b020e02ac3ab8fb710521ca42fd9041001a063c11d811501fa007203cc067181a302c0028c0f1812002460880790c86103412a825300ae0c6c00c8c0680f300246048067181e01bc27c84fb001230246068c0b000a304430e80df180d015e6068c0b000a3b046d280b71cfa06a471783c7128e24040e880771eba24d40118e93001230242ab8c110c3a2a840e98b670f0240ac16883f1061a406c1ec8faf0a92015c1c18c07016200644b68fd9065a148c019852b1f36059c0838757105236ec20b881f01563edc39485fb208200340c7823b00920454038c0fd1c860072037cc0b181a00140048c1103a61874173855716ce06341f88975057215242e480970f0615a42b785cd13d2307c0cc84b1180e176c29484c70d5e1dbc4438595013e04843428181137e26a2033cc0d1816001460780091822074c30e8c1300ce0dd41b7820d01e201942a0874880cf30340048c0918160014608806f04aa094c033831b0032301a033c009181630340028c1103a630242ab861d16ce303c550878118262ecc3648a6d025e1524019826b067627541a88c0705ee00644b683b5064e019c09584990ede18a423881110aaa05bc1018725025a04a4228406f801230440e98c090aae18746068c1317661b24536803b09f213ec06f8c0680cb30346098bb30d9229b409a84470f6604aa01dcc1300761522027c0650d9229b4481819f01ba04c40aa8679009e1b8a032c2eb095206ba030ca6d139e04940d140578c5e0d7c0694051909a303460986c914da04bc5d981470dea25343df891b02560d445628ad505c100ee3a4826a80130024606403196ce1902011cfaf05a201941f3815c801300243878023181e1be4077803100761ffc0a0403d843a0bdc41c403b954207f2018c03d181600240118c0f180e20dc55086f901de1d9442e8c090076023c3878367094a02fc44587df0ffe06d40c2803f06760e841eb8b67006100f601180091816002c02d403b8012008c3288c12804b304c5d981190165008e00480051815004e608825501ca0a1a004cb67181e008c37c8009181204743998b55136900466048025021219dc22240098046303c01d80091542276c4be89570d322b5c07d400996ce008c04780130076174c19c8c0b182206ec0c68aa1180e0bdc60786f91796018430f861500a2003c0048c071822303c01186f900760184028800f011e31c40098bcb12fe1d9402b839507fe03945698161035a1b6a004cb4b159e0e54585809b123606841f78021002226dc29b825f044a089c115803d001210da030c01300760ce40118c0f1542301c6088c0b05ee023c37c8bcb12860144007873100ae017413f825f02d60d2407d8acf169501762b0817d0022145431840578e6226044bf87650f9e05e44ad825f0e9d01465508bcb12ea29fc4ac8103012a2b3c5a4403b8046303c550803b13b625f44ab869901f62b2c5b38aa1169500ee80d805716ce303c0118aa10cf63b0460783d91cfa369472180831816180c01186f900f638bc1d381270fe202dc273894712023d2424281d10a0a004c603808f00a240ac60880bf1fb20f9c01d830d01363e6c040811909960c541c182491b75015e5b3901b1816180c73e8051180e))) (q (ReplayFast.packedGroup 6 0x29fc4ac8b6709921be400780110c860054597800505d5005600089590c8207bc4118ad3008d004e004800309de0ce42e9800107e203443ac8019180d004600484ef0761003e000845e801b30340008009001a006c27c84fb181e1be46038713001e302448187c71816074c2b882f700a62d5419883d1002600045e58ab900121cec6068c091206047400a827b02da114c4ab8010801f002400d84f909f6301c3898003001a02fc0008c0d181e1be45e58ab906d2155c0e4800f0636083412f8c0b0ae20bdc07885db066220dc07787650e76044c1f780410a6e0f3a00dc00d180e00046068c0f0df200241b48aa11816074c2b883af05ee15241e88c09023a156448187c704f61ccc37680130eca255c23c801f15a200c200ac6e502e22cdc2fe4013981219dc2d940119816002455c85db0c86045c5b3829c801b002400681d3181500366078c0d001a240c004827b180e2d540008a7f12b225d45b384c9003e22dc55086f90206220c14e8c0b15a2068408b82f7007e087c32182c103da0472006cc0d181200340008c0b00b6002c00e8c06801b000453f800918122d9c4ac8c07181625d44d1805505ee303c006853b04320684397400d8002256453f8009181207245b38c07181625d44d684c9181e2a8414e817b05ee268c39780a9044a0d340878003001a00246048c0718160724607800114fe25645b389750992000c550810f053a05ec17b89a30e5e02a42aa80190ede14a4177820c801b045c176864303d614a2002c00112b2043405d865680070004001808f1819000e6038c0d18261b2400080090c3a302c17b8c0f1796000c5368331176613cc60483af1542007439d88f10e1e20dc4884003981e30346098001007229fc4e2895912ea2d9c26480248003303c60680eb001230346058005182218740e980150006301c17b8013001a002427781d3018618744ba825304d200445b38643181e0ce43ee801b053621342e983f1181a1f1c13d82f71206045c5aa8aa1112219dc000800904d2036c06b80c1135210ac4ad80190eb100060458cad0ee2246c39e8001035a083431c80a0801b302c60680051822301c004861d000613bc5b38975002a149c2ed8c0f00420ec404b8c0d001213bc1d883f10ba61d5400640218012074c30e80f112ea30344818c1314da1b24458874304f61b8403080368037303404b8ab3001900466078c0d04f6190c004861d09de2d9c4818c1314da1b243ee803500c20cec197844f041a05cc027400d84f625540498090800700246068c0b000a304430e80150046301c1f38021008a240c0088643181e045c3058f9b1d26000c71683c70266406c7608e7d1f5e0b4405b81a91c5a0f1c0e88947120214144848fd90a460c34815852b023a09ec4aa83d916ce132c2148e43074e186440f81771186041c3ab8829009a08ec024800d208217ec3948fb71e92006a011c30d2036005460689030022190c3058f9b1f5e00841688c0b000a3b0405b8e7d0352000c71683c703a2251c48081330a0a24240048c11180e01147ec852302ce041c3ab806d181e045c1ec8e930c3a09ec08e8b6712aa40ac265882908520134721823b074e012430c8027001900460018015181a1f1c48180091816001460881d30c3a301c17b80130bb603a418d80c5181e01fc361802316aa2a840084023981a002460580051822187460382f703a6004c2ed80e90636031400a8c0f0006008a008c01f0b2e00441e84027a082207c0b485fa804730343e3890316aa2a8400f8975004e032200fcaa1181a1f1c03f814315de1b0c2bd400380420fc460680151206002460580051822187460382f7003200744a18975075e2d9c001864304a608346078269000215b408b8b55154204ec4ad87a9053a2c4c5888677099229ec54282f50bce029c1c94003981a302c0028c07003a0024608861d018a00540108557031a0bdc4a181d305ce303c03f86c3035a13cc29481ed03560fc43e38b5515421bdc577833b163215f4001802304d214ec0dc8191005609dc2e68635070e12c40c38075003e307a011cc0d18160014603801d0012304430e80c5002a00842ab818d03a60b9c607807f075e0fc42a4806f0ad215bc03a8199096218d2010c015181a1f1c48180091816001460881d30c3a304c53686c90c162ecc321834f01e21c7c45880f7005d00560048c0b181a0014608861d1812005442685e30bd2322401084ef16ce00a460382f70032250c011836f04d20274551805c804700246088c090032063419c85d309de155c0e9861d0df61f74011822705ce0b1c10681110abe0bbc025816e805300246068c0b000a304430e81d3181200845b38015181e304c60382f70032250c014836f041a071429481a10ede0142014cc090012304430e82f7128600643648a6d09de155c0e986fb0fba17e4197820d038a03c429484910416016418f80f2804700242b480290d2100866038009181630340028c1103a61874604801900660dbc10685290042063400a85e30bd20b9c1f182f7128609a4815830d203602c47ec8ec11b4a02dc73e81a91c5e0f1c0e889471202303c1ec8e930b6a1fc4282801d075e3d7449a80230a4614ac1688c89109a180c7d7806b1b76105c40f805f118a041c3ab882900762a840048c090c3a1dbc60680c503a603c42ab8b6714da) (q (ReplayFast.packedGroup 3 0x304400380010016016a003c00700063042003c00d0022001c00080090c3a005c387800f0ffe2cfc3768a7f0e89003e00380090c3a302c000861b002e155c38788f106d208dc445818510861d941f7853712b22d9c0074011800200240068c0b037e0ebc55c8571181e301c01e805303ba0684441400f94fe0e740a0400d916e3022003c08f000100160038c0a800700040048c0d0006187404740038006303404780008007002400680030186302a001c001001a25d4607800313720014004800d0002000c007837106ea0dbc04c820d0021003e0068c0b0006003c008825504a6004a002cc0d001230243e389030002) (ReplayFast.packedGroup 0 0x303400280031816))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a008009000000040006000000000000040008020000050000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a008009000000040006000000000000040008020000050000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a008009000000040006000000000000040008020000050000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 54, 77, 87, 102, 157, 158, 174, 204, 207, 219, 229, 231, 235, 250] 0x40008a008009000000040006000000000000040008020000050000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc5a442af8e121cfa110c22118150ab63818a8714b90aa64818c0c854b03dc084815085431cfc655873c853703e40a84299857a304213ac27518250a5e15c8c10852b279c0a5429385863042148c5c118290a3e1b58365029109ce1ba8272851b2e945c6428b82ae1eec3f987b285130b0c63882bc850f1194230814c850b086c605428380122db45df8bf2850330545cd8bb904f909fe4d38ccb135509f65c98c1484f725ec5b389a284f3174c2df4277881e10440a442758236280c514815084e70dbc0a44147828a051c0a64271976e2e942e2426f92822c54575426d938e272c0a5426b881610240a4411b982627fc08d8a0284d31754435426787fe0ff40a44265879e0f540a64263a16a43120dac1b51e1909860da8f0a84bf06d4784425d836a3c1a128c1b51e0905be0b78e1c849f05bc70d424d82de3862125c16f1c2d09260b78e148327064c707424783263832122c1931c1509060c98e08847f064c70341a7834e37c211ec1a71bdd08ee0d38dec8447069c6f54213834e37a2105c00b1bc108260cb8d8a83f3065c6c441f7832e361a0fac1971b0907c60bc8d688317062c6ac41ef8316355a0c6c18d1a9506660c68d4882e734ec0cc81731a59079e0cc8d28830b2ffc0c240b5980602d20f2ca5b199e297a0f1c9591605077e4ee8a7f14b1076e3c5878d184107660aa86c113a61ad20dbcf1f12b63c820dacf0100023c0a0d9c2171815066e6018181033506c60448082804b0e6c01283a2835f2d9c58641ad9ac2358c0d5c6cb181906a63718c0e834f37940ab8de68327380c70281818faa303a0bfcdf318ba37d20bace1f1c4205c60ea8c0a82df38440ad8e1282db37446e78c571b4902c66dc81248017002c6e58db902d6002c0ca81971b9602c46bd8d8b1b3a002c0cb81791b9602c46e68db11b6636946cc8d89034e35e20b5cd8f18a63642058cdb91ae2311c6b9400b835202c40cb8d8d032a35fc0c98d6f0316357c0b7816d02e205d40bf816b0016430c8608cee8017002c67e416b82d6342a0bfc17f1a2905d60ba8d2282e305c4699416d82da350a0b7c1811aa102c60cb819502f2062c0c68da11b4636446c58d7b1afa35cc6b58d591a9606ac0b9816f1a5634b46938d1b016234620d5cd3b1a6e1d7a0d4c197032a05e46da8db71b4a06946ce8d8b1afa069e6b48d611886358a0d2cda51b1e313c6c841998332345c0a98d18833305bc68d41979b0205646c1419582f2064c6b64179832a065c0bc817302de34f469f8d371a5634b46938d1b015e34620cbc18d1a9906560c58d5a8327064c0c681811a9d064e0c58d5c831b35140018d468317354c0aa8d54830305b40bc8d4082db05c40b68d3082e305d40b88d2082eb05fc0ba8d1282ff05fc0c090c1217e33b20c0c00b19f505fe0b58d0882f305b40b98d2e82db05c40b68d1e82e305d40b88d1082eb05d40bc90bf217a33aa0bcc00b19f105d60b58d0682e705b40b78d1c82db05c40b68d0e82e305c40b990bd217633a20b9c00b19ed05c60b58d0482df05b4686816f02e242e485b8ce482e3002c679416f82d634020b6c16d02de42ec85c8ce682df002c67a416d9a0605ae6018cfe80172ffc67840098012326c00541698012326400541678012325c005416580123254005415d8012322c0054007801231d40054005800a30c4003415b800a30bc0034159800a30b40034003800a30ac0034001800230a400141578002309c00141558002309400141538002308c0014151980a300460e414d98062ffc60d414b9802301460c414997fe300c60b414180162ff4004413f80162fec004413d97ba002a09dcb79001504e65bb800a826f2dd4005412d953a002a094ca970015048e4b58006824325a4003411d92ce001a08dc965000d045e4b18006822b2584003411392be001a088c95d000d043e3f68006821b1fac003410b8fce001a084c7e5000d041e3f1800682031f8400340ff8fba001a07ec7af000503ee3d6800281f31bdc00340f78dea001a07ac6f3000d03be378800681cf1bac00340e38dd2001a06fc6af0005036e3568002819b1aa400340cb8d4e001a064c6a5000d031e3518006818b1a8400340c38d3e001a060c69d000d02fe34d8006817b1a6400340bb8d2e001a05cc669000502ce33380028163199400140af8cc6000a056c0070cc20012054c0070cbe0012053c0070cba0012051c0070cb6001204fc0070cb2001204dc0070cae001204cc0030caa000204bc0030ca6000204ac0030ca20002049c0030c9e0002048c0030c9a0002047c0030c960002045c6430011020631f800880ff17e4004407d8bee002203dc5f5001101e62c1800880ef139c004407389c60022038c361000901be1af800480db0d74002406b86b20012034c3550009019e190800080cb0c74000406386320002030c3170001017e184800880bb06b4002405b834e001202cc1a50009015e0ba800080ab05ac000404782d20002022c0cb0009010606280048063030c002402d81720012015c07f000100a603c8000804f01cc002402580da0012011c02b000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x228445288a711460e544a681510d0e269c1c8839686f700044b88953126d0de643d887716050dde000837a8697055437e837685af30541f885d305ae31c42e3431d85ae305218dc15306f10b6e5888b13063a0c6a041c15501120fcc04142d982aa0b62004c00905b506be1a581ae89871d046518746897f296c6588a62857f304417d8c65057d12d66068873194a21c20b4c4ab02d2154c305863a895f30542e38c710b81129e2e28c14894316f460a449d8b8e305224cc89b181d125644b8c0e892721bc606449190da3032246c8731819122e44c8c0e891322546074007800e24b2217c42f1825121e0008936890705a431d448191ca304223ec8e1182111ee0ac86fa88f3281460944779402304a141ca85050502d60d480b4864b0004192446f9406304a236c0030d5505de0ab8176886310c460944338866304a21bc437182511ae0ae84ec886b10d4609446982b61fba231c15501050d8e0a9802e843b08746054005800a0d8a0b2c1650b11086610c8c0a840b081460441ff83fe302203ac00300e907ee0fd8c088403080460442038406302222ec1570f650c560038314889f206c604444b90463022223c81d181111060b48bea887b2e4c60a443b80122fca21ccb8b182910b64358c0c88572e5460a4429971a3052212c5bf1829108615f8c1085830b0460842898512304220bc1550d6908ee4718c1083ef237c608418d8012191206bc23b01ae37646e78dd10f0505ae6c787211b21035e20b81f71b7205ac0fb8db9082e035c0c68dab1b2607d41d781ad03de06641e681e71a4a30dc693416b9b4a36a40b5818c81af363c06b8d9083fb07f460441e594da1c3c0f2441f91e21b243a1441d89e6052220dca37147e30821e6c3cd1a7107de0fb8dc2877b0ef48444419877a421a20bc1f71b8906b60d68d64875f0ebc6ba4415981a22944374413a0c62da483243d79ee20f5c7b944119d5222a4755440d981a303c451887301fe226a203cfc314563f12036c39b00da0e72202cee705763b92200c893181d0ffe1d18c35073d0ff619c842e87f72d541c543f798260a1c60983ed094a10da1f5c0ed0c3e0b1210fc21f18150fa62b881bf0a910f9e3f987fb02950aee607891c8417304416582fa83f3304416582bb03e309541298148834f1b843b641a58ffa1ffc0a5419782a619ba0cacc0d10e632dc43741938f7e21aa0bfcc0f0fa2228c44b417993a6273c0a5416f88c6117c60f40b194ba334c52c400b82fe0f9c0b78193031638040d381f903e2002c0bc8195032e37846e78de31b1e06940588d911ba21c9c6b140b19ad235f40588d911ba235cc3a540b19b1635e46c48d9f1b6202c46e341f183e23664105816d1b5907e6105816d03f236c46e4800b1bc50f9e0ba8e2a82ff38fc71e83e71c5a05fc71743e7831637f4123824f047b05d4714418b847a0f9c0fb8dc9031607e46d943e79bbe07dc6e18db91bba374462c8dce83ef062c6d78dad034a06360b98d94831705cc0f88d9a82e707dc1f383e9031606341e6817287d306b46b343e7875e35da1e6cd350d1634da1e5cef3000e3bd21e4cf2d000a3cba1e3cf3b13023cf21e2cff715223fe21dfc3bf20b22d7482d43bf981241642b3905a877b42141a49082877742940b490a6841342b400490ae83f307c46cf8209075e06546bd41f183f20eec0d681f087770ebc6bc41759c3e05d460888011c410ee614a814b12e229621d9cc0d17460ec63e3886a875f35c40d48d72875b373c6e8879b0f2a054210dcf6b1efe3e047b88f731eca320c7ae421798260fbc196843680b7302c10b805b04350ea60a8815902990e9e60a8ba3107a2e4a1bdc34706f60c921d2c34916f6171a1cbc9bb18410e564d189ad0d0e0e440a889b318410e4e4d689a7022a1a1c0a8439193620e021c5cb4919a22d0a1c4c6c310e90e164388c0c87071f1c4384381936e05421bfcb55168d0df6091811715d50de637f86750cdd0dde4ec86bf0d690d8637e86ff02950d7e6068ba510d90d76606810101fe21b21adcaed19922bba1acc9fd18250d5e4348c0c86ab0f941ee814c86a730545c58cd517250d462e18c1480d711440358456869f30240e4855703fd0d360b887f918210d265da8c0c86831dc4073833f8efa054219ec54b0aa6307a19ac97312f2052a198c0d901ba0522195c4fb09f20522191cc131406332450240e78ee2039c3b6426584ca0e72190c9ff18250c7e2e984ef0b910c763cb879918410c6e58b8b1316222c540a887910f26308218cd03b163240f2121c003048601e403a431795722d02189cc1105ee0c460dd828885af0fc416b430f94f62a14610430d93d21c8c52c430b906220b46104309905e20d4610429593d20a52182cab7156a052a180ce5b1ce10bfe64f877685fb281c60942fb8576304217acb0719962c2a077c74d0ebe1d02071c0e301de1dca179d06d02ca41ba178cfc308ce3f12177cf951f550bae801815d20090b8684782e085d3321c2e242e5913a303a171c4ef0b7d059e0b3909885c3059c84b42d585aa304a16fcb131622308216ec7030e81095e6078257181a228c44e42db977e245c5f942d98dfa1ad216bc5d30b81068e3e18150816f066c05b857f03450b562198c7b08690b0e605857105090af65188c2082cf424c0b3909485731db4655876e8567) (ReplayFast.packedGroup 6 0x30240a685ab007217aa32acc090f8220ac2254653a03e40ba328c23d049d193e73f8e868c9b0bdc14c464b9d5222c4755464989160404200464798220b2c0dd82988c8b2a4413f86868c5f154c2c385551fc6157c12f862e8c7b228431e45ef981e228c2f746438f8e30221c1c2cb18120b441c18c0c8c830c940f8410b82160e1231fc15303e118f64538c208c773eec7e84085810a118a31ccf0f06763c4231bcc1105ee074c14b463586da07c2062c447018a112a319cb5116ae3082318c3e7168518be2bb90170c4e18b6811862ba066410a314c95916ce26b2313c58309ca059c274823d05c2093a311c6231821189606080cb0edd188e16583128c3322940a84617914a11ea309ce871d391846419844e8c1f32843a2442198220a5c63184208c171dec36b87728c0f0d7412b46058dba105a301c77d0549180636489030e7d17fe60882c905ce0a2207ac42d01ea0e122fec77b0d861d0a278c4f1181d17ee47785e111d10cee4a1833b182517e65348a7105bd0e061c088bd118217e21c0c8b91182230c45e8381184117e64dd81508bef2dbc2b889a28beb2d845a78b4a8be72bbc2e180c30192113a2f8c557007e0e6a2f7c7d1093117b60d480ab0ed917ae60481ff18b608122f3cc13066e118421b41c5838a05222f2c4cd01aa127a2f0c7f50fe2052a2efc6d5115612220dcc1b902ed1776362877b0e85176e3e281508baf2bbc08e8ae88bab1f1424845c7954a2a9c0a545c591de1fdc47444f18daa2294172c2e51972122a11acaa509e108be1178235050d170e58a85c1962e05422dfc7f716aa2d32278c93d06f51076278841c8b7b2f0c60745bb865a0c922dbc1830405011e02a8047094116ce4748913181d16c601b85a28b5f0894114828683ef06ec0e081f683f707ec63081fc8b570894114814c8b5303b4266849e8b470ce42b0839a8b43302401e822904010fee3fb83fa8b3b30545d08aa90851165601a81d706c5162e4a884868b1329bc25d8c128b0f3f447e982f11f6e3e647d14397a07e0e5a2c2d01d206113ce80e902c84bb404c7f7825c89c73f247ed44e19f3e3ee226fcf9f1f6513767bb8f8c89b73d347b043cb9e9a3d9a1e3c3cb078d13667578ec489ab3abc76544d19d063a62202ce831d3d09261248e7082eb05d472643f39c6639321f2c1751c8d0f767198e46879b0f242718fca879309442708fb484a3094426f8fa084a3090426e8f8e848307bc2028f7883df06dc1e48f62836f06dc0f7824104a23c5a0dbc1b71e9d07be1df81ef09b63b721dfc3bd09b23b1a1dec3bb09aa3ac21ddc3a909a23a6a1d4c3a907e63a121d4c249079a39ca124c23f0492397211fc175047e39220d8c1550026099c0d84175842605d471a402f801e00340a9804f051e00ba183c3e5136a26fc1ee83a8831f0c1c0c741a18be606820cfc62b033d061e314818682e705cc27941ad82e636fc0d683bf1bad084e0b9821307763702179c2f30779139e27383bc89d70bcc275458389ce13aa2c0d039209115fe81b90488afb40e48234577a06e411a2b9d0192051157e80c90268aab3f9c13045539f823f5a2a3cfbf1fad15167e08fd48a873efc7ea453f9f2a3eb229bcf971f5514d67b68f828a5f3dbc7c1452d9eda3e12292cf6f1f09148e1268f58836b3b440da451d9da606d228dcea51d7514667538ebc8a2f39e4747400b801639a227ec00b1ccd13ce6df821282e713cc0b98d9689e7364c6d54209a13a0822127d09b0411091e84e90a0847b426c85040d781ae39420f3c0d71c9d002e06b800b1ca5062e0f38e3681af13cc11e824f048e035c0c58dfe89e7079c71d44ed83ce38e2104d09f0411059e8488166877b42041de44eba0fe0ef220cd07d083113a683d841885e7415c17944e7a0aa0bca1d7d053075d139682883ae872f413c1cb43c5a09a0e5a130cff504c1097e7f9825e85d73fc417583c51ff90bae175900889c73ec4270cf9d09bf3e2c26ecf75080b3d7c1e4c1b71e95093678e824c84973c6c12542459e3209121e3cf15048106de12883c707923c4c0db8f2287930f2479843c7878e3cfa0dacee30369088e770822283eb3b7c0fa43cb9db607ba128c4db04a20f2c76c84051dd10f2e1e58ef689b73b0c26ccead09ab3a5c268ce8107e739bc1e6ce590493391411fc1751c61084e6ea81ac82eb0efc0ba8249047e37dc6e9821282eb05d471143bf9b7a0eee6c98da68333349c0cc42639a4a0662104c26304120eec8554209841242ca131c263077e0eec85443bf841242c2179c2f320d60efc83042f385e641d21d7c3af20d20efc82f43af85e641ca1cbc39720ce0efc82e439785e641c2130c261078a4002130c2eb2019097e12f83c51ffd097e175900a84bb09741e28ffa84bb0bac803424d849a09740db8f2a84bb0f2479c424d878e3d1a125c24b049a06dc794424d87923cda125c3c71e890916122824b036e3c9a125c3c91e6909161e38f428483090412281b71e4909161e48f3284830f1c7a041b5836a09042028ef084830f2c77f422384c2088c2028eee84470f2c77e41f584be07d42028eec83eb0f2c77d41ef84ba07bc2028eea83df0f2c77c41e783ce093406b8dfb0489079e0ba8e26835b06b41258241044637e20d6c1751c4906660fa83af035a07bc0cc81e707990e563e58c0c8723))) (q (ReplayFast.packedGroup 6 0x30343d4842c85a3303448387c70f520b42267c671032d0a2e267849e812b0254048883905151fc607280e902911fbe2aa855e8fdb3d247a847d981a206f434e47d58faa1f6460f47eb95422d9c2df47e99f9a1f9e37f8fdf05d50c2672a83091cad1f963a18c9d0e891f8e48988e88fc3213c426814a8d9f27e44fd8ae8821b04340a846aba036407c81a85810b06059c35582e109d21b3c27247df92ea2a1c52c47dd975a11023edc9750f451f667b883e31ee51f5e2e3893b090d1f567b983df1ee1138e7b88c831ee50976271825c8f9727543e547cf81621f2e1f88c128f9325f40d247c380a6302a3decc15084a3224253478b9816074c3c547bb950e1db23dbc7fd156e2d023daca870f6729b453247b19812081461c82028f5f1e840a5897d14b11c4e3898d9102da36e436980d31b4a084a0f1cb6703c51e7e38486bd10761e7a3d6c1c3038e05223d5c7c716aa2ba23d4ccbf06ad01c6038814c8f4f303c74984111d3a3aca3d2c4e50c5b1bf431647a394c632b452c46938d26304a3d0c9db13be052a3cfc9df0dbe105a368cba30da107760ee800d06ea00d4336479d806a0e6a3cdceb91d263a723ccc2c1189a0a5a3cbc5c316151e5607483628cdb052419883628c9719b432581508f2727443c8ca6d14b51bce75486f31d551e3e60482cb03fd1d2e1cf8c77073909962a7826487fb162453683fd182502ae0558462819f033c06881488a3f147c0a68b230e951e3637e90228f1715c40d9478783521d8a3c1cc7708651dae36281508ecf243448a85f8866f304c19b875e8ecb0e54573476388ae31f422a475f982610dc62084308803244c200475d8f8205423adc8f10d921cfa3abcc090aae1d323a9caeb196a2bc23a7c85117862e5a3a6c03f03f909961b482648e97000c0a8474992ae121a3a0c4b90be1126615d84988e771cec606473d872a080239dc84507651c5e7ae8f7d1e92136a302c7170c091ad635a8c0e867f1dec19f47378672153c1cd472f83fa01740ff472d8ee2329c3ba472b86660e8a223cc090f8e2d54223472992ea1ab2171cc150ba60b8a393c7050e851c9601b81c703f91abe1cc8c8107411ab6543871d14b118be0ad815085fb304c17e84768827104c35686af1f023e4c7bd862e8317098c7218c0b181238bc32d818b1c96397a313c4130c4d139e20984e68aab1ab42aa425d8d5e1ab412e439788260e5a1e2c41307890bae35682ea89db098c27643c78c720f1a0dbc2630c7206640db8f66848b18e412243bd84c606641de8eca849718e412545238c72148a0f3c26303cd1c8e131818a82eb0664131817481af098c06b4251833218e413182511f6507be1318639033207ba1ddc26303320eea1e4c1990c72098c1e442418332098c31c82411f190f960cc826307c90efe1318199077d1c460cc8263077a3b12124c2630332092211fc263033208fa109c2630332084a0b6c263033205b21d4c26303320ea474f45178016145a2c1c4130b050bce20982f289d7104c27543af88260eba272c41309c915ce35785728abf1abc2af425f8d5a097a130c6ad1fd2098237fc6af20291bf635790168df71c5c4f48a588df307340e88148852730441608c5505251bde604856103fa00fc02182a08deb2d3c5a98c208de7230445e81508de3303441b86ef914a0652376c1510b86253458446eb98120b2c0e481fc8dd3275c4ec814a8dcf086463382208dcb3dc41838f728d2729b434946e387aa00ec1d046dd86da0dcc0a446d39ba21e0c6e7466998263e6c17886688da32a8c2e18aee8d9f0c6482146cd981219d448184468d9706641318e4304910f461e883d3183d1b1e53f8a648ce71a0c33981968d7700fc2b082068d73395432d882f18111ade0b384e905c21aaa244c489197e10020b9c913109e05ca35ac83f18191ace45286d509291aa64778c0c89fb24f4574400b84c613f43598e410d621aa400546b383ce002a358c65b1c591abe8078ab92021098e6f983951be9066635781990cf2098a357cc0904c6010c0cc46ad9fda12ec7f546aba1460822354c18b01ad1a9e38b86db082d190e60880d305ee191a168c2d10c8610b2311c1c70d3912ce25984bd183d16de11285b68983130424f45e79822034c31142d585aa179c0a646a583521b8422a46a397862acc5cb46a18e2e1c6c0a5428b82960c143e9828a8d3f2aa45cb469d80660d8a34dc773017a1db234cc1ab0d9210d234bcca10e811a563bf878118411a4e364832085fb328c17e469195662d9c5e1894d161a048c4d6460f8c1e32842ea434182a21a1c1a0468f8ef61b543b9467b981e2acc5e18b670fa219ec58542d98db60b622eacc0d11461752307cc0d11461f141c2413b96be04ec58640ef8e9a1d7c30780ee8d1b30444858903053206ec6044109885a042424944bb897629dc6094681806e0d8a050c9530295021605080848cff1e1c3c28c208c5f3e447d48fbb0c5d19f6370889e8cf7043c24c466f9272121a11cce550472395a336cea9115e3aaa335ce4307b915762ae85d9090519a67d186679f6e3f320d6cc0d092232cc24941738db610020b6c17302da06b2332c13b1841198e04685aa8c870b2c3218c0c8cc33d447b2465f9caa20ac72b465d981206ec32b42d59826023423282d48cb739541168e568cb33f0c2388fc48caf) (q (ReplayFast.packedGroup 6 0x5ac1f243bf82d624641df471182d62464388424982d62464124416d82d605b2180c91906010ea648c816b0751145e48c8516801724640058e791d21059e3cd816685c31e6c1704985911a3e424bdc9191ced25c648c8e7492df22347c9495592aa0e8a4b5c3a30976239649f88e5073d1b1e4ba86c692c330344b08c0f12d525b659f88e892d71f6447889d3139e06944a3891292d31d543ac89a292cf0c143e98b0292cb2a2c4b1c689134525864ba87b492bf30542e585e3093925765e58aa112b22c324aac4bb11c9201625188048c33228c30c402f806e00ba20fc6c911e21c0419f8747083e239c4a8c4bb073505de0be8176929300dc07546c794da1c3c36349478e1e23a24a2c7011516182c1a0494391e229b438782a4927f12b42f8493b923222340b581ef09ba219412046b78f3613ac35b4765872a1d9249cc33b07fd1d965758cdd0ec924de75a8e7f09a124d65aa87f7168524ce44981fe8e9b224c5aa874d181124c6543892f92ea2972496c4d109ab13540fa492b981200fc4934929950e25d40584825982a2e8c412439998fe0e62493cc0902fa24962b081fc92472d545a4492187ea274421a491f922620dc2e244d389a6063248ec059040921962718f5c8f37303c8458bcf211908c6751879a845f3054559843c821f08bc118816e8217043c08542a590ca107c39f80c3054907060e08c0a923339ac35a8e6c8e671dc4399819691ab305446a84a0921700f41ea874a920f1e3481948fd92e225dc0a548fb8152028c2e148f991ce0e6a3cec4b90f3923d658a8af0838b072c0e244d989b6099626c83c68077053401d826491cf19e40218c0891cb010c39f48e386720e8a470c4df04b9237e0c1820091b7052c3d08486847f05ac6dc86d3047d084e109816a88973a2474e844a897f05e425f48d78dfe3da246acc8f06a111de609835919a611da109c2130da5233e3708a22919b2064264862c918f204c463884688bb1ff422e48c99612333458544ab8e8a1d0c3f28043102607f2251c4a3095523160fa8eb31d91230e7b886398a423dca1e6c451190a114a175c3c1076e0e7a027c68b009e26a2131c42f008210da0ccc88f05d6098c31c8199079a3f820fac88f03e90f1e44783c68447223c111451d911e14720dac88f036907be44781ee8483223c12047b58e061ed2460c7c5067d22fe1f788bd86860c9245dc58912ea0ab245cc4b9182522de55988b596ce2d2a459c68b00a22a1c4d34581a05620fc81985810c4e0c6482140eb81d601341b14663886e10cc1998662916317342e8887c915f174424143f587ea275460948ad8bae043c0a8462d894a0fb424f45379ea23dac10d85251f2614dc7d385431f761fbc7e88577103e18b4313428d982a274414648ab982a277421c48a9981200fc375489f8e0223c4474464f9d6e1e6c208864e89330a6424c489d9caa20cc72b489b9ee226fc7b9444b9d6a39f4268410d818a0434225476b9606336c582451fa07640f4592851e84eb304c3b582749133204c21648559826289442a46a3907a1a8a44bcc1510ae10e244ac3490ba610f2449c56716aa3022448c84b193a1772447ced710263b5206bc0d71c86392a446cf891f0e0fd44ea8c128a3f40ec28f903c91171c240ec488395ce336c57447198dc21a6a38ac7150e32052a43ec22b044e307a20bc6bf082d21e65a58cbd168121ce2528339004921c60f887f302ed21be71783f31812397c730865b1c820f723c8c3f10f961e44609486d979210ea435cbc3107a2e8c34f4869979e2c0a433c721052a2962430c9130e021dca42fc1a51226217638088e8880f3f347e784071f5e137a15eca2d057921660d5874690af0fd44e88c1290ab250417e431b81260c6a255c4ab183d212e362877b0e8908de02a8818846308c411b828686370f9c18d484998260bc47cd83cb1f023e4c7d38fbb1fa2207c3c69033208613ac0b3865105c213a41d79041205e407c3f386691f223dec1eb8716908f304417d8c51058118c65aa86308a3314647508e928dfb187419584a08bbf30345d180f4827b2ba409e8aec8ae736e40b5816c8abf2bec60782df0b862bfc2ef45558aaa15ca130c2610ae50916130855e83eb07d412241e783ce398a06bc0d71cc915ce37e8572907f1bf4812424d85d63f247f0424b849618e41268f5a906b092c7ab46ff84963d52175c2eb0dfd097e7f2825e903303c440c4813921630323ebc09f10251ace4a587d68b6f16dc604468d8d66303a307c60f18191916478868c8ac71324322438b8a9e15842b18c090fee0e2a3ecc837181d16561ba8594836300340d8409581320252317c04d0fb118164ef86048a4326d41aa89bf0c5d147e290851e8f331e6460846e78dce302a311c0dd0c4505ce0b98c0e8abb12dc2ae4235939e08d20b8c6b502e2236414b46b98d72395a1f9c4ed07e520c615d8913051120be536870314bd12262448c0e905b25fc4be814a88572f04215482b80f2307a412c8450851208e60a832b0849208619583248767303436489030765207e7f1825e903b2ae45598424903701441b1481981e60522409c5c30f8a2baa223cc090cea111a408c7bf08b9203619f874490132c544a78b06900b0f441d14803982a187c1a84801976211023fcc61f0f451fd604a814a8fe713d427b81488f53) (ReplayFast.packedGroup 6 0x1b24608842d082a0e543e388a900f613a40f8832500fa170c061835394da1cfa03dc0370d0208441004073884a128403d807286971b7c20b42a58206303c60686c9176623c45508195085a14ec5b38a6d046a0d2c447893f05490d2e478887b110223a444581a48207040c6054343927a162a081cc150806303429385330a7614f429c86b5060e1094250807b0fb201ce2b7856918220bec08182cd00e50c1e25183070686215c201859c86870c1c2018c14860f302c25183431552303438285330a4e14ec29e853916ce216c07680f30eaa0c1c40988ff12120d7c6078bc3069607c41a9434b981a1b245d985d515522f0c447833f00020c944ad807d16061d64396888d06ba1d841a5435f876630345d986c90582303c15d820f178617542788203111e173c1ca833f111a1a1c1af87770eb221fa183c5270a76216c070857100860d0c5548c0d17661b24251870516ce0424274877b067e0c1c3da894d166609da3aac5270a76216c0708571181a2ecc36484a30e0a2d9c478810909d21dec19f8755060e25344b6827690b730342518705182223c423e8c0d0d92128c0218bb311e2042455087050a4e14ec59a87b5067e24fc2744343982a30345d986c909461c1429985270a762d9c6058aa111ea303c2ea88e501c203b407982a703e20c944ad807d06862c5419f84e911fe242442d8c0d0d921c14274890911fe2f2416f8a730e8a121447c485b960606043ac872d0d161a1c42d86e68eb32a3c53e82de8eab04242b885270a762d9c3bd833f0eb21d544a68307134923d629385330a7614f429c8aa1181a2ecc364870516ce12846078bcf105e223c47280e101da0cfc274881311e223fc484890305820aec107888d0406327c5478a7d072a1ddc16f849110ff21fc58548e5981a1c1460888f10902244a02fc2f30832017a21dca8d08751b1e4e286c6911f028c05485ce911b1a3c1a0485b8b9e05642d5482f813e029c2e7482b90260b023dac94111e9128e25189d10a41045608a82768f37204c1ab44a38d6a14cc29c84a306921ef235dc9bf0ac519e605480a7067e1ddc64f868e8947128c3648c0c8ccb20b45418a648c0f254c4d444cf8d0a0694267814a8b9f170c58682f5129a1f440a844a39816303430385cf14da14e429e86b5040e010c29385330a762a842b7856901c2305438284030d6a1094250807b09460a843a2884b10b61df413781510b86303c3e886508947128c47c4651979e0bd2303cc11181a1f622e7cc0d106e303a2e5cbcb03c515b63e882f48a4325d43da44e98986239c253c9510e8511fe48488ff18410c1e084896b060e007c2904043981a010c5d289d10d46303a1aec7d306ba0d840a5833f0d121cb2103c20718210ed627881508757259c0a542d9872a080a13bc9a9193e26b212bcbb30c1d081e16382e70581076641d82d8835f24f43494169936a0542021c703008624a2081cc11058e0b9c14c4077938a29fc5304043982a100c4b080431816305460885330a7614f429c85690ade257c03b82cd058e040a039c4a3183e0e8c039849e825b04b4332407798220a6403b82e70207307c25184c081df00dc1b183b5073d010e38280431251022e1788f9880fb256c5848cb9035d01e6440887f1605017e0b382e10ca1010e29d808b00f2060c4b08c1100be305412984a70a66149c5b380f3103209dc192895b06ee094c40c80010e0a30343648c0f14da12144ba8a8707460e6c4d189ad008603bc34483070e8a07640a587cd12d2095a03cc07900f9022e08185f080fb1c1449440798a4e14cc60a89611822017c6068bb304a6129c29d853d127e03cc40c8277064a256c0768705181a1b245b38a6d090a12ac1d1839b0ef60eac0218975150e25a44d189ad01de26d4303834080ef173c0b4405f92c2304429985270a7614f429c80790416108417d808b00be303440982cd0d9219e403e8a6d00ee010c150407992c2304429e853900f20b1c16082e7181501e603c87051251020627482e080f329b43828c1512c2304429985270a7614f429c8b67092e121421284a10746172c2e7808100f215b46068975183e1b241ef8a8708fe26b44098c0b12b60b041078325040e05f440c44a7894e1ad429985390a221ef233cc39505f6204c33c407787360e7c03b882a8cf330346078bb30f51129e29c86b50a4e258460686c90a7614f453684a714da305429c86b50a661ef42e7852700fa258460686c9182214ec382867910260b1c165873f11ce0e6c1cf807700f2307c2b78c0a8cf31c1453685390d6a149c4b08c0d0a7a0b04103820f1815129e10582fb1026129c35a853d0a720bec409842100be022c1058c150a661ef42e7852700fa14ec03c8c1f00ee0e6c02182a0894f0e7c02182a0840f1aec10182070cf2180203ecc150b96145403e84a68adb15b41e84581938a2a0c417447f927e305438182a111ca239c03c839b08fe128c2e584248a6f22343cd853683331e6c2c0416b911a24640b5819890931e6c44688488d571e6c3554413911a1e6c20946cb923205ac36546278f36189a26ec88d09b906de48c816b111e06da1dec16b12320ef229fc88d0a7d0bbe44682ee82eb05ac0ba4251911a05ac48c888f04a107be0b5891903dd0eee0b5891907750f26446891902d6223c1e4424182d6223448c824087cb)))) (q (q (ReplayFast.packedGroup 6 0x23c267451d982612e43314013802e004c43840978126025c35941dd8022003c0ee424b8a3a092a0dac1b50495148e28e8522848f06d4291416782ce091a11ec167047914fe4b7853e942325bc7d4497b92de3e9a0f3c1e712f5035e06b897a84473b3c11149719cc225c2507cbcf181d19465618650919b0d9c46649f193e230422cec61f0b390b660d682d88dfb1bf460a45b38d6a16ca4c3c987182127ee4c38c10938f27442904343938e0d0a18dc08f06351f5e05387d684b31ad412c44ff957213fa4b3c909141d231e4fd8c10917f274c4b34595954e16520ecc6bd03b1101e35a88c686530ca445f4185872a06120e3c4070cd100be0e3802e83df36e436981ee926f1bfc268893692ab03dc2454401981e1b8420043c1878225524a4c373129125163e985ca8e23244c4a243c78e220f1a4a4c1bd12911e463f78fd10f21283e53a8800941b25d45a04a099d7e216a474c83711d125561db895505d5281e75984d493eb27d422543bd94e61bd20fac3bd03e920e660787d3107212524a7ca7f0c5114e64ac85388eab126c3aa48c98dc22f2c34787730d36170c4648b0d0fa2253c19f470d8e121c340a54a05981e12243b687d3140702e40a547db8ba61ef236bca7f0fb511ee36b847a9403150c7dd87ef1fa2207c1e2d02b20360c6431343018602101202fc4e5078a017a332ca6d0e0619924ffcbbb0de927f61b287768ccf199c12f4203840630cc100418b831625c2437c86f12e126167be898493f71c04489898693f30e54248466f8c3e19ba4fbcae3158e2d2a495cc090596070c49549f593ca3aca321c6dd0d010d8619f83610e8915ce2b982130c863692120c2410da500be074802e93e7299c53d8a62858b0bdc16249f18e1e261a4f7c4f10bde05424f6cbcf178627ae60a840311a9124e409849293cb104474a49e395422d224ecc5eb040a0e5457449c398221e6414480dd03e127064a68115161926ce0c08b0a8b1725342c543819d520e0475549b1962a253458645db8bb60d6a1cfc037073d26ae05680a301521bb23acc9970dca1d6441749a192ea25a2169c22705a5267e41f90328cdf13241b3866e933b18f453e83909337038401f8647041e1e3a4cbcf7113723dca077c36701de071c4c9c25504a607c43f98992932b1c84384870d04dd25460dd803f059625443cc459590721652077c25304aa1b74201856101de07c43f9877682d33dc47b9889b02d1264e135877693231a1c396498f963a1a5239fc0b30e7d01ee03d873e879b256c1e6445388a605324afcc0b1c86196c1dd47179c5e30246058e430cb6257a091cc090596048a271c98509c61c5a4c6cc1101c2082a492c6ff0a6d048e604803f12490456091811493173b341114987906e23c424042ff911a0cfc17f4027804e01c24b5ce5f12e125a65a28cdd168111c61e7872a88a70294238845292cf1b044a549659ef626124b0c03f0f1d076e0ed85c292bf0f741804951841e07fa4a5c83b0d4d00161e78004927b1f4458b87c508d3228c23446399ed214941778f491f5e3d4429b8f651f863f142098a430c723dc249bc4d50a6d24a63f7881f0c4d18e67b4852505de3d247d78f510a6e3d9432c8639082524661808e8891f316ac11048f58602134233cc6d50cf110661e282e188320b8226cc4d909b923967a98f6491531344132488f9ef626147d148819d122202392c7251811220674987a71d3a24da43fcfb70fd1216e76481f490230c047448e9c900b3eec2a985870fde1e4640f85770f1a40cc82184e50d6d1dde1a383248ec30d9c4024759954232e45e4862a81df0d9c07780370eab12141cd43a1874630e41d0462b96a61bd416f8bbd16150efe1df83c68c4f15dc3c6862b0c4d194646a8acf0ca116fe55485be880f3e947db840701163f32169c2d303fd16563e9881081a3013406885948e0b1c540a58689032d0b66249849110260b6225ac7c109691b7e5d286a28cdf100c25680e1093d19065d88bab184118ce26d84dc8bcb038439087de8b3b100c25685a88b1726d413b453d907220ec0a54539866a2592293c63316990ec66068bb3076113a654586e10ee5130e33b877d0985128e4a5866e8767100c25685e4818720bc0614379822e0d621a5cc1101da18da154c84f0695010e0218c090552240c60642a98086303c6048c0d0d920aa21afc2bb0f310aa61548c0c860f100c3c842b9954216fa154cbb3054b1f1c3d440438e06010c494426f981a052c60588390f7e2264189421591821ea20c9ccb9111d040e5438a608087010c4e885208187223c446407b81861d0a021cc150806010a039c6c91766064a021cc0b181e0a940818c15060e010c29985270a7614f429c8b6715421c3c6088c0d0d922ecc307807300f6204c154864506260aec107821504062a1c2788395092209bc340815103e21a1c19282b912b601e203dc70f181a2ecc3648c11085a0e543e387bf00f607c40008360854b30542018c0b060e0a946078539182a30345d986c91822040c29985270a7614f45b38aa100e60d7c15d8645085a06541ca87c706f2256c03d864086bf010c293853d0a722a841838c15054a040c6068bb3181e183c1af881305521914189820f04062a1c1ca826f11190d7e5b385390a76149c2998307182a040c152853d181a2ecc0398aa1181e) (q (ReplayFast.packedGroup 6 0x217610984ed1c9625ac74483a913ea3032169c2d318111ade82184e50d6d20ce2e181db0d0e1dc20fac3bb03e90f1e74a83c68407080c6044239982a0a5421441d79caa395c605823903ad203660a8bc111551f76143875e8f230f9c5a6476188ae2a444d1475998120a1c2d788de8e7f29ac3ee46bf838a155c2a4446d906611b232ac65505090fae17b83ea8d3f244c474466b9226214410d45ed8bda020a2a5c2ef0a850ffe35f87e487a7152c1e983fe86070c0c0c6465f8cbe22740a843b18d920ec20d1c5c315de1ed40d1465787a20cf41d14553821a2bba146cc15108a0a32119c77101ce076a10dc8f710b9075e119814c82f73d4410d8f6b12f614947dd853f0aa61e42009c17b0322004a0e7c1d7039d188e31186b112d5192e339814a8c8f25d43f546398bd2307a0b0c16100e9076e5888b1303b50fa62ab83e88c470fcc3358970834f244c0d341cf839e052229ace7d1d0e285c606447d91e21c3c23e452d9eba14d42968f711ee6226c7b489b50dfe192c2b5ceb3044513764498aa11695112e5868cb91611104e0d2859502950f164658b408783027c3e2887481172d9c045852100860b921dbcaa103250e7e46e8b4085d71c044fd42e5939e274c14cc1a51341097e1728c0e8483244c4464209844624920f7c6950ee5071e55387d31615022e29089d3181a303c0458595105a010c4b440198036006400e865683333dfc29f40fd84ca1044606408b8116304429089d1182a187c2908cd312ea0ab2077c2250f61022e7608c091816196c71788a907e625ac6078e930e46035c7468ea10c9e262c29087170896216c41a82091ea6086c005851904963dac292853f1cfa134460684111c86274483c8c15138a3ebc021904b01fa295452b8aa117662d2c7a48893079625846d286c903de224c4b08da51e9239f46069079182a302460881bb1d82196c7178ae30f52204c47f85b705d6022c2b5857501de0a6410389eb057e083c2f184850f621d84288848281171b4c2088db912762a847ae81930de628447dd85530b0e071c12f826103321d6404541efa03609041eb896514223eec2a98587048a0f1412f81c709ba0f0440982eb03dd090680d8c0d082239f46048c1103763b0432d8e2f1eba064c26d86f314223eec2a98587048a0f1412f81c709ba090444d8db90c3205c439f42eb982203b4189408b9b721b4c128816b0116093214ccc1105820a640798a3081fb303c7498c0b008614847608c0911521c5c104904b0cb638bc1f9896b0896216c7a9872301ae3a34750864f131620d410d8f6b0016146412585250a7e03f41eb83191fb240ac4e89079138a3ebc2098c0d0c461b2402185211d82302460588a90e2e08247498c0f1542064c07e83b713a2305466989d518221584175839f11ce28c446a8bcf105e1c0c4064413a036104c7a483ca8c47303c7498c0b008614847608c0911521c5c104904b0cb638bc1f9896b0896216c7a9872301ae3a34750864f131620d410d8f6b0016146412585250a7e03f41eb83191fb240ac4e89079182a27147d786232036104c7a483ca81fb2a8418c8fd920563b04604865b1c5e22a41f9896b0e2e112c42d8f531cfa1344606872301ae3a34750864f131620d44e89079138a412c00585190496064c07e8f5d1eca2a840c98c0d06323f64815821b1ed6149429f89d120f227147d78ec10c723024543803f18220b2c4ba81bb0bd6083c3238721016118e680d8f490de61a7a07ec639125230343648da51d82302432d8e2f11520fcc4b587170896216c7a98f5d1eca2a840c98bb30e46035c7468ea10c9e262c41a821b001614641258f6b0a4a14fc73e84d10822390c4e89079138a3ebc8258c1103763d2426d86f314223eec2a98587103e09840cc87e7038e1374120889b1b72186438180fd0e7d24a62b0901a8e7f183c50940fd81fa101c39f46399eba3d9410d8f6b0a4a14fc7d78f490c721bcc7cc8a1105e23eec2a185871251188e61f8c090ac23044495895104aa0a3c311499b98220384323417181da05c24b0cc09182206ec4cd417185ee05c24a8cc0912a23042454cc1102da22a417b8db891332584604473d8bd61cf444c473f99a61cfc0bc49938c3a274460a46238c46264a518c25304aa0a3c4c94a2f98220954072842094570d2430743b386e20eca1cfc36b073d1eb674387a684133a4c3d68c0e82cf059c104494791e2251a513c68b0bed288e0f8828a944329b408148c9951623224f2cc1103e2263226ac6db0ed907d626a89e503e90b167e6825e8517034c16240d581aa0a2a50fc8351ed128767e7825e815709ac0554a1b951221b244fc245113d040e381810294330d245d087bc942f10144fa4a158e5e053249fc371127d21d641b861910e9093e3e2829a847b08f412749ab8e7a10b20c9c1931355284e372822505b125be307888c9153304410987130c8e369244fc25f078921c63d3885a909b0d9c1454073981a2104478807286872aac1a142c5859606ec16247cd82da0f723dccf7f12f50fae0f883ea88bb2ab442687b90f9a1172402c837113d1bce4b289851136136c37982648f5b303473e841111511c2e1f8816f08ad1c1e551874e8d672f2c4ac876a8d3f284440242759f7a3f42053c0a7013609d2154c70705510a263d682888cc72f1434f44cf8e16) (ReplayFast.packedGroup 6 0x12c4150887d11ce17aa014c7f70435008e0338023029100260b9800909de19aa004c66b054605cc55c8c0d051a304c60582b50e3e32340148ab9181a0a0400485c50fee243c4ba893116ce29a4293402998120ee419c87df1176132c01489208d5b30242b083b88cd725d43944029805210722f0c1ab08610ee637b8c0884f3304c1438430841324b4104417384f205cc4c0871f09362a1c37d89510d5a297442b89e70b120ee439487cf0bc219ac60747cf98121584609833902e60ad41518273005210d437b8c0a8e531ca451c46f78b6e16bc143803d0bd50ee654381731302126c13c86ad13ce0ad415186fb0dee055c37d85e107711bde0ab892711ce217213cc17313020adc158871f0dee2a1c60a890b04f11bde24d81728b7b1f6c60a427998261f3c13c438b844624da0b9c17318260adc158838b182a174c3de438b87162114606438b82e61bdc40a8c1315660e2c439871f18161f8c0b98c1306720ad415187f70b6e0fdc2de88948fc71f8c607481591e2303237bc729181a201460745a3897200fc2d1469f8a9e15c42a4460580ba016452944a78b62129a23dcc0f100a303220fc6bd0c0910362a780430a9105de3bd8a2908f505ce34f82b70562303c4f68c0f14ae298c15b8c0d11e21b2415a82b1054610340be8177030205cc40a87bd06921ea453686f6881b303c4898a5714c61a7c606883711e21b24206841f10312056478885f13ae1b7a37bc2a1102a1bda20fc561065e107c5b383b68d3f295c38f8c0f181a29b4478875b0d3e22fc05987fd097d298e604871f181a247c60741d7982a2acc0eb4a5781c2242e4ba89508a2b174c19c8b190a29065e4bf81968203023c04888fd14fe268a07fc0ff02011e3e2ab836912150b5660985d305a910ce609808d086500e60a685ab00721e3a080c1010709039e07387710196054246fc8df03fd1bce7b289650de63dca0bdcc131f360bc40bd4a3b9516069a455ca3b02a11eae3f9814904d61dde19787768397072c1ba868089132a843d5435f91560d7c24444698f8211a252acbcb181d1be606e80350df1294e605821f187e0882527cab512fa2d2a526c6e11506244c38e87728fc721443f14a4983e21722523cb67066a2d1a3d6cc0d1cfa1eb2241c2cf09050276554809c948b30240dd889894832d9c4d8455398121f1c5aa85d707ce154a51fc25302ed28f65078bc505d124b66068e7d0879118e30c8c0c887b303c7498411125910a61f8842885c730540f882e2813b2e8c21e4087810e027423148978ad215bc60f46f1981a1b0c37845df8806225a2ebc7c716aa175a086c5df0f8e0434491401f803e1b9251ccab3146f2d9c5a049b593ba30344358c0e88732f040eb8cc308711bce4b286f3136a3dc24b9c1810f150d0e4b983429467283c3b54a1b8d162a1c4d145b191ce1d1a265c3750b610636265818c8c73178c31c42398692174c11c42039812060c112820291ef302401b872e863f232c18f4875902623c417d44cd899a18b20f3c1e71caa035c3918e2f1c5a31ac72b465786d2195a315ccdd0c5507d60fa8c0c8ccb2714332485f90a2217a42ec1a510e90926124885c8df3004437c473b849223da1e0c0ad0781198e4ee8662899f024c2674315811e0c52354c6a90e750f4e1b483d28027003c009447d88fa30421f4c36907d113762ab84dc9397245c50d480592262012053c0a9014d15e65b3857885d3305417484a0887b305421e8cd9085113ce4f484f29137226c604437788120dda154c9cb055110ae25285b083af10ac60a401f8042007c0eb4a039226303a004ca8916ca0022412caa9104907ee0fd8c08874b283c1d240258a9e00924fac9f51825227e80d889e917b1a6c0a8489f9f5e161c334889e83472d540d14327864e22f24ffcaa112ea24c44ac8b670bf229a45a689ff161903ee07d8a0294630cec2174a178d861d1a509c845174610f24fac32d085d14e66068ba30c1d105620a8c0c843b1a2c10e44158d86105218acb670a710bb62ab874a85d70bac608414f85da053c18a49eb96ce2a8443c49619566214a4a8c71d150e02c2454c8a916890866630821888671194219492996aa00fc60449259812155c44c402784c6009c21b48e9982207c43f886368bbf30344228c0d0f8e23bc2ef48219042052239dc1ab0e751c164898b6d14350ee638087050cea0ee2382c8e911fa279c38249238f8e2e8c57748e38a9e238a48ac11302422692081c9810205214e5b3897510f11a9e5078bc5094113ce42986a688ab256c4ac845484fb305441e8bc304f90e5e279839691ef217442d48e991fa1ab2465c8cb18190a6e03d829a879f0f3c54380b114ba304c2c4872a8e531ca43fe87ff052907964e881e491bf16bc28e489b837e226a46ec29510d5232e30e8c11108a11f446589e713d20692465c61d18222e8c3838c0e8507245414148ab981e244c244410b81ea042c0a848a999c22d0a40dc32d051e1dda1bbc4f906ed0a266088331084209541444041808200b422b44bf905a12fa188cc1105960c423c1c149051e1be637c881a8863304c3c184308c4713b46058e431c96188a44ece87181e3a8c327428998220b2c14442a5981a240c15247438d9229b43a1404594fe25d44ac89a2806301140188430869b0d34491489b8aa216da43ac3350e09))) (q (ReplayFast.packedGroup 6 0x1f4c0118913109e1b6c3b9869b12aa170a011c82d169613743a68a4502162ae416d806b182a0c5c1a082b3181200fc06c80dd0e3e01540f481490046018c1cd858912610e2e16d802916ce2c5c38f833f181e272c3b585f90fa6297c52e882d01b61c9c4788c0c86830ad4155871f0a6613ec27c81b30fe21a2c19f872d181d0c5e014818116ce1daa16dcb670e3e042c55c802901da303c48980c281e31a3c032c5c3089500a603582b1182a009c16d8403141e200c1a480e102162ae400482b50546123c6078913177a2f2407881a91112114422b802900ca206402a8317181503c607680f300d6305408580f106562ae4430877f0f021bd4186431798121ec42d78c13181a0a06478871f14da1d6c36487430bfa01ec47385c303be0a0419d88930ea90b6e16d8c0e861b2d9c4ba8b4a85b701ac60a810b15721c7c4898bc9061a13ec27c87f10d1e0b6c489897d12fe2cfc3f0894718190b6e52e8a7114d2303440288f1166e112c58882df0b8608cc16d863d062d0c36035810b12ea412c38f8f490e2613b406b800b1fb241e400483191572009c80d82b7016224d431187171d1a3a2428c82310a4640ac1864317817e001a186cc0d0822304c1788f9b1f5e043474942b396aa0aca035c06b1786303a117c1410f0a076a060c8d30ee501ae085839916ce1dac0c089750b7e302421c8b15162e302c55c8027056a0aac38f806b12ea042c5b382ab0e3e03b452c830d13ce069406082ff062d01ae19f838b0d1606cc1108533045208944b48b4b0f6e234c46c87ff15921dcc4338b97045e06a42ef86e90b3601ac6078a9109921a44347867b068101ae03580408873042c55c85a714263032020cc13050e05340208430884b0a1c199800482f727440bd439982162d9c6078ab908950e2e3b88a028217042c605420987ea304c0bdca6d14bd043673e85350715042e7a4817b0e263f6408580271f5e002480d82b70e3e0e644ba80b114b23e6c1048aa9061a279c0d2810d07d228e2104c4ed01ae002c73e8e8b0a323a4c7508c0d181e104475b852305e241e481583190c8e302443783e91d0e1c5c82582088733303438f8c1301620e640b98c0e873320b445f8c0e821b30345d18c0916aa175c477810c868f1c7c4ba8a6d14ca274c4e781a508f505ee076871f02f50a0e1a385ba82171c7c08580ed02f7303c5508b67073104a61ca81fa8217009c15582b1056a0adc004901b1f5e3f64389871f12ea02c452e858902f603064ba830d0e3e29644f381a514ba30344ba8b67135a04a4554897516ce2d346078ba3108a2d4c4ba8b67135a268c0608aa90d220a0c22582df159a23ac085417b9e9213b406b800b182625d483c82e9181e3a4c6068e7d2056104474583191542191c5b388690a363a84604886f0e2e268c4d6844b0302193c26e8881125a1a2c06085c3036608842918223106a0564112817b06aa16ac825853b0e5508263d382088733244c22582fd962a2c5c44642a99252224c1cc4027804e303a136c4391829077e3b2875315e2224c0fd40278e3e0bf46098027055201cc609402785fa077c01382b7056203b413685271826286442a426d856e0bf460989cd004e0ac435380ed1226077c38f826d09962ab452042fd95420bf217fc7c312e50bf65b382b1056e009c51e82fd12b22c3217ec2b1056e009c51e842503be1c7c58a82fd14fe03b4212871f05fe303217ec9130dc2122c370891305f9157606089ac85ff1e7c0b987af105a024c1fb876705fd149e19f8a4c8997077c076871088bb23c437842ff8f3e06944a342fd949a2a0c07b88bc84db1b846098a3b05fe1a244a08a2504da286417e4425906e303220bca2b0849077e6078027056e0ac438f845d082e303c01382b705621c7c0768a7f12ea29640ef89e10995105e51d89130dc21a2420b8c0f147a192441b8c0c882f304c1a1826d0fc2105c0a544cb884a129e1a48c0d106e183a154ca6d055220b41fb439987320a8224bc9130cf9121634581810f1505de36281768877069411c441f8302294a150c89312520e6a013cc0d05422ae401388d9047110765788cb715d90fde52e8cd714b50a860138845182a210c42088d911a21c7c27d84f910321fc454182a1105a29643d086890e650ee63e38826854320b452e41738ffa1652013c0270e3e2a0c20f8c0f100a1ff40adc7ff0f5d009e076815b1572203407880f30656009c11c415b949a303a013cab9101a107c5418497090a05cc47882b50e3e0a8c3fe87ff0fee1f240d286650f423024532809700021d246098731067e206419d815b0f8a01541d08269004e1ec211bc0e1056a1c7c15185b1094e07f40318236851b2f1c48b8b6508750a065d987b511820d6a04ec09d182905ce4c0849b0e3e2a0c52c89df13b606944a3890f122e27fa004c17300120a0455c88d909de08e2140c009182a2114606423996ce2832004c2b505460a043fb8c09181600242b085b680130a0460587f718120ad41518009045200f42f54009801203cc0b980f10fe60a043ff87fd157208e44e38c148473304c11c8c1306720fda140c00901e605cc07887f3182a107410dc975147100260b982b7056a0ac41518009182a13d464784f70662242c60983f10672157460783511226178c2f48029181230344788c0b0d5a10c421b81ab0976) (q (ReplayFast.packedGroup 6 0xce63888c6805b30241098da5095a25241758059081e0db42d4402191e21b245d983c0801f003c00b813e803b2ae402b85b50b3200b4033818b00de050438b816d1b72084c6d28c09181618bc4c080330e0206f400682730dba24c44a88589003a01a4449830c803b008400e87dd182501a66048263085e16ac08c81fe80cf01a4052806709f20162033cc0d042623c43808da512ea00b455c80590002019c2d981a5181e22fc6098b67169612e415040a5831601ba034c86f0e2e0502016cc0900c600b402c806910de1c5c0a0406f9d821eb442d4069930205b41098db91b4a18bc6054059831604fa016c02d1b7205b44378717028100b6031818b027e3034604818b02821c5c1098da5181618bc019804d037a16b42b980590b4a16d4016802100d201bc605806300ae2ae435a82f7053e303c5e58401030206cc5b385311696224c0fe850909fe06140c78504805b30240c581410e2e084c6d28033181601340de806300ae033c2d6857300b204cc17b829f0286302c17b8c090c5e00cc02681bd00c6033c093802d014a16ac48e8c090b56018c0cd819f0a0619741a784fe805b302c60482210b5600b41c6811e8287050c0a281470b562474110413f83e21eb45044135938a1eca099cc090316050438b8c0b0b5a15cc037c701181e244c4fd406980d201bc22d405980c604fc606822300c604fc0f4816d1b72084c6d28135026604c40e2850b1812302c31781bd0066054c60688f10e0204cc09a8a9100c616642da805709fe14040c38949071e0e342d987a301621ff40c68c13066616ac110820100b20612111c1f1181e244c17542099c9625aa0e2cc090066003402b84ef038a1a74298852900b606cc10486eb033b066c0c281870339082602d81b3033609640cf825a83d321bc38b814083431c5426a814a831b05e42194141981a39f429a843c827f16b402b8c091d82216c3d6886f02da084c6dc8da5026a0a22097cc1302de1d7a086ca6d0e120ffa020c3f10081042e1b7832481bf0dd43ce40b7804200742124077867e0b72039cc1112261202035ca6d00ed015653883f680473a8475b4009981e00240b98c0c801300240118ba31819008e607800910a22f0c5518023172e27a414a894d11fa133c60688f10c1e1bc40a8403d981208a401e834e804f03641988273065a17c2004c05500123054011895b0e3e01cc07680e901ca0cac06f802305560ad415b8027182a002402a807301ca03a419582b11046302c60786fd0bd225341a4895b021629b4609806b0ba2303447887d9082a0544001812f025604c422c8287021e02da085c71f00e603b44ba8a5c81bf1fc449780c194da304c13985ba816f06441104075867e12aa039c05500460adc158871f129a332c03a8ab900e6303a03ac055056e0ac438f84a1141e303c489814080e7244c12080c3141e129c1a8406b981e105c3ec8c0c80ab305438f840307e2304c1fa8a6d14bd002660a871f0012100c1f8820880130adc158871f001203b402a834906a2283c6078913028101565b3805515422d543fb8b4880ab01ac0868b671542008c4a68953181a23c424d8299061a210c35e8893032a10b43018236801301ac08680b716ce2a8460a8c0b0046256c01382b505560a8c1598c09001204bc09581250262116422885af0bd21ec4110805500b2066c14381a1007a090c03a857b07aa15e2004c71f1e92390c0f3800b0e26188c746851900122a845b382b30e2e3a2411885231816302432d8e2f1fb21b4c0398f9b00d6009c178904b205641e418c80231f5e406c15b8db91cfa063411186ff0a6e07d46d289530bca24c414c823901be1cd4060407398160adc158871f027e042c039834906a2283c6078913028101ce070800915420a8c1408c0c80d7304c151871f001201ac0708aa1181630345d9828080d701cc035410b8e3e03b4039806a816f0adc158871f03d2390c0f3800b016e1c4c3118e8d0a321c7c7a48fd9004e042c60982f11f36412c815907900120c647d7901b056e303473e889d0a46063411186ff0a6e303c496891f0e2d07a62508a0f021a304c0f480ed00e601aa0f4cc0f0e3e244c0a0410d856e0ac42508a0f20f20d1c6078c0d08220bc4749902b0e3e3e6c08689130281043672181e71cfa3a2c7508eb70016146c0048aa120960c640138faf20360adc06980ed1b4a3f6410986231e922d9c29182b30e2e04320c6c6231cfa3a1c60687a6816f0adc158871f01da02dc076810b18262a8460a8c0b0046256c01382b7056a0aac38f858d0ba20634247845b08a2043c0d482850d161db44698238816f0d445078c0f1226050205ac0b7016905065508b67018504fe039806a82171c7c607810b01c200245508c0b054630345d98280821701ac0b98c0c80f323c442f80298d7a13ca011c10b0052008c58a8ab916ce2c32035c0b114da25fc0bc8a5e80470aac0358c15062e07a4011890f027e08bc607810b15720ad403c80e901ca04bc19588ed181608845b382b3181208b400388a1181901e638f806b182a0c5c0f48023121e04fc1178c0f02822c5c014810b157208cc3b986d50db6170c1a08683017e2d9c03c83ab000e25f41e241e980522d9c0858ab91619008e085806b00520c5c5b38b17182a2ae415a871f0546302c1a082b318120e2c069876b181e) (ReplayFast.packedGroup 6 0x9a41c287391142229c187892e8533304c1588c09181e047e4ba8b6709ba20dc550823505ca14941e285f5073e0a642148a590d822a1408f863d0251118648988050ffe141216acf5d08c1004e16e8c1309720fc4124801305a9115622a876080db302403689aa885325d44f94223844610a2299cc0f02e62acc081829487d724cc4ec436d9ea63d9411940eb859606ec075859d06da0faa056cc13181200fc46f409b8136027c0b440a9815202b40b445319e9201c204ecc15108a027218acc1517860c52297d01b1f5e0bc45004529917e08d40a544bf98263e6c17888e08033304c1f884b9007e158424780190eb101b603685aa8407304c1f884b907321cdc10184bf04e5149e40f90790c4d14964798b530e7d145e4c1898912d1104e45f84128a172d9c4ae400791d6243445080068a1319fc3b9450589c605e429043c791ce17aa07fcc0f106e2d9c5508173089603fc0504289878e0a22281c2191f450f0672583c08a031a2c0c086e6820f25645b38b0d020e078a27fc4ef08190e2630c838883472a840d144bb8d0e11ec607883709762d9c55080fe89771a1c23d8c0f106e251c05c81a516ce254c47884ba81ff064c30c825f0db503d607f80f502a10a5614a8ba30e0d050e815814289db39f47434143a0360c6446e878d0aee41e40a144e390821ff44a343898712054226dc41d069228c21fec85907f913565d1866284c70ce42e982628733304c25c8089085d01c67a88398803f3d247b286f312ca007c47a402598260ce424788e3004a098c03844d192320c0205fc33700c902ee05f80bb089d133e60489ab007e16c2265cba915dd12fe6048c1302fa123c2d0828687330dfc1cc44bb8b8e1bc403244b786e212942d444a796ce1eda1edc3db0d5d047e01f88e7023d0c5660a8aa30629126e1398548891721dc245448f98260ce42e98436891721ec30c894d0ed5120635e8194885f304c19c85d3085d11ee6078912825330345d98195035a04a42484461868a09947a48633003e24ea1ddcaa3077511761fc84a51099116e4a98240840730242a88202808b2d9c02244578bc61734257433788ba303218fc4ef066d0c761f884ef063e0c72228cc110c3e0fba20acf530795026620a85ce8127303c04c8093052a21ac606443d8ba6292221dc9d513a2128221cc61b14b110ce2c484a514c110965b2886c882f3044069864c881f0dc42d14405833210041c643998f720e64200c8651ec90ffe16e814885f7204c47782fa87eb1874277854887e71f1c5d78b5b1105084e10989711c86015a1f7cc1101da0bdc14b41618b5605840a64145828a302a1a9ce7d06a630321eec8f51c861f321a9c8c506a6104474a88f48253204c09443d586922e8c1a843c79816014c17b805a878325ac35880c080bb249402e875687772e844e8874e8767023c47e89628763015c47a439b981a1b245d982a4818303044b88e430f9908de1a08919046e38b2099c517026506d6005834f0a32008c0da40418082304a0bac2b302e90e667c0897a872f3e04508438d9f0214fa1c5cf7f1421007641a801c86ff20d47b5436b8dfe00721a9ceb510b5035e06b8e8a869f035c746400b81ae002a1a3c6cb08090d1636584d086831b2c744421384260fca0b6c21309d903060b683f2802b00540604039837600e2033c09900cd02960528c0a866f0da434f432580a2286a124c28f0f5507d612481f486430ec4606427b929a09ea18dc9d10dbd061e0c38c0a862f2d9c4f1431594263052175c3650eed0b8627b8a3e85bb0dac37c42db8122133a166c8251829046608c8c14806712dc01940b7868a02da161c0910629004e0e68012856f186c1d942b5954609f2158cc0f118d04ce28c8132836b262c0da4133826606d20f3c2b11c86079a158c00b1cfa3a2c28c8523056907464bc82b081d700d40e8837301d50ad66068022856705b427642b18d120c6a011cc0f1d2610440114177914a05da016c7ff00590a0e1f782828557244c17542a3905a2d32148cae3203503f61dd80fc8513021c0a640fd81fa0f1a142cc1308c20cda140c39705c1096e480800684b30cec49f424398120ccc2ab8a14848315744d142378cb6302a119c4e312c908be60a84030c361272111c7cb10ae305210fc7210e1e0a5a10cc965130a219426d41fd917227d20fbc14f01761dd20f4c149006e1e0a0e2caa106fd06f65e588ce831f302c1108a27043d06361b481d30d3d061e02982c2829f1a5c3a24147897612944984145843206ca0a1d0330d6d05064ba88b4806300c40a7413f9826010c19d8320826722744c54127915a0d6a08fc70f06a504661a88c910521040e049808f087503be1b88102819f0d245d187bc814b302430280ee80d32a1c004405992ae236a019c2cd0c121594457402d917e29b425f401d8a4a14bc4328f68801f003c6dc816d10de1c5c0a0400f98121ad46078c0b031601bc380891303ee25d40c581410e2e303c606803300de23c40078705150e084c6d289130e02302c60486b513e22d9c14f802d09ba00fc49881fd14e21ce41ca83910919003e606818b181e01bc489800f003a302435a805912261ad43e581d9128e1c043e4830680b301a44f8825500b200040d286db1116206c6094059805e0162034c6b5128d019e543895311fa268a02bc21307b9))))) (q (q (q (ReplayFast.packedGroup 6 0x110c21840078c8e0e040508c090e1e074c0038c15192212ec27c84fb122600241988925045a24f400a8381014230242ab81d30596017400384f909f60cc4387866f06d20ffc0b9815508160954042882d079e00e200aca8700ce01a2004c009196e2ebc00a83192056008200ac705150e23c405089130e1e20dc25d896d002a2d9c35e8391091901a64ba8b67076e039c13f4067809a288a004c9130e1e20dc60a84bb063240ac01080090f761b6c00ac94716ce019c0d2400987022a1c0048007014230244788557106e13e427d804d03e2052413580ab02aa06ac21687bf105a0052010cf491c5e1c8c0058da504260d3c28c86d311e20284604855712260e04387865b106e10440038c1509de406c27c84fb192241e40e98faf0ae201a41b4896d004207a41838e4318263e6c12a84ed00ae0bc41c2878f04623f641e78e7d0a460c042b5836b05de150c3f78577051236e40fa8f5106fe21241df8e92802b001c050838109f213ec41b88f1085a1efc0ca88a71146228419b81550fe21c3c0e984bb157215045b383b712860544609807b05b6021c2c48a71029601b44a9845b0b62112c00a8a850259001e3238006804b0a0c1ff4015934a333c4d44007800e303c0498078800f30540c581e5181202841f48c0f0e0a244c41b8975150e12ec5b389a312a625344d3870f004a001c604802503ca02844ba8381182a12ec1f48b67181e244c54389a312a6256c004825302e6201400a87ff03e201340d040078942283c4f780cb019a031c3bc80070db617e40e3885c804b303c489883703ca02841f48975150e0e0460a84bb16ce268c4a689a70e1e080c607891303ca02841f48975150e0e0425d8b671346254c4a6895b0e1e00945508173126203ac129825504e612dc2dd863f034103ae6098bb3061e09643eb80eb0619080e2508a0f0bde27bc07380cb018e0a2c0a741e581420e0430e8c150716303a026c04d0395048e0a986890bda0522012c20303ca304c01280a10702074c6078315077625d43f5854f1256048c28885130f7a022c12a849a840707946098381014218744c982cc83cb303c14a8ba3053e0a545518ba3181e20dc01280a10702074c2a8840f097200fc0f2827d0406088c14c429f98120f1438342998d5210ba14ac29f01420e0414a8c15004a16f4129825505310a7e3238c08852b303c1c080a10c3a0c52012c39f181e25d45b38aa1032600945e1882f0529009605083810e1e153c60783fb071225d40e9854916ce0ae418a83f10ba616f414f889b0672022c0a38024873f304c187438992ea0e245518bc316ce20bc4d88294871302841c083fb182a16f4129825504e50a8e0b7839e852b2e8c38389e713d22a8c41b88f102e6069414a82a305b62b8c1c443fb81420e0430e831487b315342ec84bd09050f16387884513d2279c2fd847a873f12c4247438b91960c521c0c8c7181d0c0e26b8302861b2a1c38e8c0f1226039c4ba827e853309cc2d142698702099208fcbb30f6a170c2ed40a1823e02820b0c2dd0491050e2c485fc81ff3ebc186402d87b20582010c913106e251c3ff88c700d2138c478871d176600b453686c9004205e42fe807b02a20e1408d40a184d214cc60a80a1053203fc3378143181d09a62998c1501420a6407f866f1215050e6098aa118122d9c4ba81410bea137413440a19c5e1c8c6d28213069e008c0508c09053203fc607800b08223a4c28d865b0a660c3c7218f9b00ae246474e856b04960e2c71787231b4a084c1a780230016303c2088e930a36302432d80a11c86015c48c8e9d0ad6092c1878c1305e23e6c80d82990a6630547d7861f1fb23d241b582ef0a861fbc0a18a071cfa23d20a1cf4918260bc46078913106e251c3ff8f9b02e6412c7d780711f763f4440f814287173d241b582ef0716281c73e88f4871701a460983851fb23e6c83c904b00e214ba050c0a1181d00b6489880509c600b21c2c4c906ce18b2187cc0f100a1ffc48984e311e21c7441b88bf0e8605e453687c9034a0c143be8a65094618643a8825e861b161c1558fba85cb3ebc2a385431f760bc47cc807085570e2c200839685330aac607418b88060fc44858c12823f2a841fd410390821ff423e40ff8c8e0b943878c0f02e62a8425d8b671342040c469838505320bc47d7830d1f3638bc3918c0f03160d3c011830f1e923a4c208800b0a36148c2998c15023e30241728b671cfa3a1c74e852d05de150c2b583371342234c7218aa10206187c32d8f5d20f2412c0758da500ae23d45038f510a623d947dd889f12ca026c2e180fe870b1eec54386db00ce0682187c0a1181d0c36607846085cb303c15542b185961d3214ccc0f18262a8411a81030825047e4ba87eb1c5e1c8c60782b10532062c1a780231c8625d45b38c0909ba14cc60a82f11d261044005851b0cb63ebc550811f061a17d47a48f9b0a4609a46d2805712323a742b5852d05de150c7cd8f4911e230541f882f11fb220dc2088f5d20f2412c7d78e7d066e23d45038f510a623d947dd8fd1103e0984050901b0f1a1aac3f3866912ca02a404d81691186186430787c508ca12341a485e0803330240dd82cb003102865508103061a23c44ba84a716ce27dc56e8acf0f52112c35e80a084d32d4c38788f107e230240dd883705961d3405683950692) (q (ReplayFast.packedGroup 6 0xcec081406996ce002c55c897510f10026004811880770084608800d0016094c12a803b09f20ffa01dc00b157225d45b38878802725d45b3800b157213bc43c400d981e02540058ab918260fc40108c1116ce004c3e38b55150e25d4066801b097200343cc82bb05ee023427c84fb076e0cc417d8035007620ec03489530e0603c2046c00b15722d540a04069950e1a84091814a8077303c27886190b8606540d58078806b25d45438b67013e116c34386a100d100360108c11002625d460780db16aa1f1c5b3800b1572304c12982550076150427c852b06560cc406f803503ba0cec006874b064a0fcc576813d137226f44df82db0abd00ee0058b551572050200dc61d13d5004e5b3800b157213bc4ba88788017303c04a800b15662f0c41e80d100162acc60983f1004230442e98285018e0a2c1cc801309720ce4046801b0dc600ec4c08b6710f103463e38b551246237438d897f0ff619cc5a680d10da1034e5aa8ab3012a2d9c46e89750ff62d32063cc0f001620f4559809518260fc45b3828b03562a1c4ba84f30f8e024c0a586a107ce0adc0488689169a25340cb8619102e1232005c0211822002c30e8aa116aa0502005cc1300423044063814905663a4c607841100160fc41788f9b1d8239f406b80231316092c069901b06322a8407187bd0942033c81585d10bd2122419d8b67019a1e6417b82e71b723d2433784b906d63f6417781032096390c1e08e8710e201c42a287ef0aee069c11e801109ca410c483881f0c763ebc222843503560a92081c3d1182612e41e986570d5e0d6c0b784c5020a11aa071cc1300423044063825304aa009206dc91b15121092069c0211826304406381610b79034657c868c819b074c1a640c780423044063861d12ea27aa063c10316aa1f1c5508a87182600846088b67181e0fc4063872101a6033460880dd16aa2a844ba8a8718262d9c60783f10d6a07c4000832d01a2304c19684b912ea0fc42c78217087e042c4f540d1895e0d242eb89eb0bca2d3408583e712b6036c12086190359033625080cf141e2bbc41782b90576109403483150d0e24142e780e30f51031e60984b902062d543e38aa112ea2a1c0108c110292303c1f8810f02062d543e38aa112ea2a1c5b38c0f012a304c1f8802118221ad41298255018e0084608825504a6040c5aa87c7154225d45438c1316ce303c04a83f1141e163c41789eb03aa09cc0fe85cf00da1a1c22d895b04fe1a842dd80cb0e5a03440f840c7895e0d2424485d715de0cec58b89eb03aa09cc1b185c30726090422d82b70e8203340638aff0d421b6c187844f1296218c57d8494821f1ef425082bf019e17442f482c905a2122457781ab06762c6421a835b08be110c08781b113d6075419e85690a92059413983e107c60a1c13f819104390ae660882b903a61e6218acb1316220c544194363981e22942788383106107f635a8c130972303c1f8802118222294278868d1062204c0ca81ab03fa01e40f88aff064a0772081caa100423044609814905ae16f4129825516aa0fc44ba84b90672123c22f843f028207542a7810304e6042c2a48897066217fa1afc2f909a50d6e609816f096610d20b0c25504a605821a3c6dd09810d06352862485671c8c1598e2d0bce36e2104c20904250c5636a8508861f1f1c0108c11181e31c435a86db01b60b442488831082e1a6c231430da0961392183c975146d0ade04a882d07ce0ada0bfcc0f0fa205fc35a835e8603410c1d742e59822187c4c641d583a6075445442e185b61de216ec91105790b6e488891b18410b3655584fc851b0ebc040828c857325d44f542b78d42192a155c4ad0dba127a0e6cc11039a094c3cc426394d6241440040ff943e3d441728f650fde25942bb80ff04c50a7e45184b485331fb415542958fda1012033c0c700cd03ee4d180fb0ed50a3e4168630800b00142398475183d012e40f87e90aaa267c2bb827c805b0534025802c84131ac4104428d802208f2145cc13097210ba043c0c10d62021a144c5430c761fbc293427d834e410c13e823c84c7069c40f826304790a0e821816704fb139400842638f4a004212fd02b0afd080e80f820284b33d241b5416b87923f3c0b5424d9f9a0932111c83f206908863c6857c84071e3481a41e59f7a3f4a0e7cfbb0a8d071e7dd8fd28017002c28d41c3801614620d3d0790b05020683c84ea802341e4040400d802200340e78b6711660d8a0d0c0e505110096147802480f30d6c03c418b8ec6115202cc059029505d60068642807300e4604415b84c6304a0aac83d09a905261f88456812302441d9412d80e60ea2081c60d07b103ae0818c1081ab01cc1a340ab86ca0a0a050c1c305c1027600682dc80e7084c1a0406d848227040a84021800e1b1c0038021181e05cc3cf882c8043304c38788f1000e02740108c0f00da20dc30f8072810f05d44b5406d800e021c25d8c0f106e1b84489825f0156008454180a100d902ae1468aa116ce2a2c5a58b530721028604e83f909520d9c06a4087981e001c25d8a7f00da303c01082b7062902163df84908043001c0108c0e80f3136c577406d8e3a069a033c0cd089d0126024822080432a0c3878913100a1e7c271815a802b269448a8378800f303c478800717461c1c4f489e710bd001e0038c0e8013) (ReplayFast.packedGroup 6 0x406c44c822d041e24f424d8169209640ac07f4017804230440048c09059624ac00b8161013a0afc06c8248802f0084608800d150e005c07087210161005e006802118220024604803f03761584364820b0d6a2d9c5438c0f01b604a41c88b5312cd004e543870312dd00364ba8c1307e20084608800918120b2c0dd8033007e00345d18aa3002630446098c0907e20b2c0dd861d0b2e02b444988b68027004c2dc859b0f32081c05682f90ab605bc097851d0035004e010800918123044607800d15462e8c60984b90376179c00980d90e420064013892507d2055c00b81cd041e08b446e82bb0d7e24f4543868904fe09ec073401980423044004800d00322e8c551801301c23f6460983f1181206ec39082f11f363d240f38ec1056638bc2f38db901820d3c165802313160dac1778c0f02aa3ebc2a186a313ce27a45e184111d260c6480d803f0066196c8258e430f9a246443880711ea218ec122881f0442007c2c885cd0b3e39f43cc820711ea0aec17c82650faa034c1e5823308be3e8c7db87e9203e088c821805f2082161412e84df0c662a1c10d8f5d0f0e281200fcc1307e2302416581bb015a224c45b401b86760faa009cc1307e2304460482cb0376082c2cf8083015900360068ab918260084608800918120fc40dd82cb002618742c980ad11260502009c00d0042304400d80dd01b20cac009401b8042304c1f88c11001230240dd82cb181e036c55c8019097200fc01985e70bfe0c44105883105f21ad412982550b32169427880ad1126156c034816f025e2ebc10b833b071e1e0c20e866d03b61a2c5438b670ede011400d40138042304481580e11fb2304c0048c0903761c847cd8f4903ce3b041598e2f0bce36e4060834f0596008c4c5836b05de303c55c80190632406c25c803f00660bc432d904b003e16642e68799040e39f415d82f91d0e1f54069887108be01c47a885450512012c7d78f5d12b2004c2748b6707a21314032878908d5007e60983f1004230440048c0903760b2c05688931572050200dc1a9031500360108c11004a003430e861501c23f646098009181206ec39080191542052425c85e7181e036c00f83491cfa00b454381410bea224c1588b530552226419d88b10eca057400d402d80423044004801920363e6c7a481e71d820acc7178c090bce36e4060834f0046262c1b582ef18260bc4743887100e215143f7904b15420c6401f80330376196c7ae8141011a224c16987d4803f00846088025001a18740048aa118260fc460481bb059602b4449814080372c4c044400d804230440048aa11826052418c8f4903ce12e4604803f00660fc40dd8f9b056638bc2f38db901820d3c1658ec1181e008c73e898b1d0e0dac43882ef00e2006c006904b004e155c02e89250eae00f41f48157039a0b4c116804705760be4069893d141e290401a815102b2090c1ed8038801b0084608800900320c647cd8f4903ce3b041598e2f1812179c6dc80c1069e0b2c011898b06d60bbc6098e7d1d0e21c4038801b05e2303c0708fd903761c840a4901b097200fc019800d0156270c15d82f905ce0f44069902b08be1314144846b1f5e058c274400d804230440708fd9004230440048c091e923b0471785e71b7203046098e7d1d0e21c400c901b1f36079c159834f0046262c1b582ef05e201c418c802d004230440048c0903763d7400c901b1f363d240f38ec1056638bc2f38db901820d3c011898b06d60bbc60982f11cfa3a1c43880710a8a1fbc7a88e930632003472187cd003e3e8c13a881f0442069c11e801109ca410c8158906805b3ebc8158288803703847ec80dd0032406c60984b907e20bc460482cb03761ef424e80ad03e240ac2ab82172096006a012c0211822002400c8aa11826052418c901b1e92079c25c8c09007e00cc0dd82f11f360acc71785e71b7203041a782cb0cb63b042ff831105f2008c3ea898b06d60bbc012861d0c3e412c7ec80df01a639f422f8e8710e201c42a287ef011a3d740a083d1098a224c154846b0e5e0ccc0af802c81bf008460880250c3a304c0048c0903762a841f882cb015a224c0a0408d81823a1c4388f511eca25947d18275011a207c3f48221203e069c1118282804b3e6c7a481e700423b0415980091c5e30242f38db901820d3c60883110046262c1b582ef1826052401981bb0bfe0be43ea80190632406c25c803f07e20bc4165865b057e39f41298255001e00942988f511eba15147b289651f4609d40468245058a088406f80d3068e3f643f4901f0446410c1469041205640ba06fcc09059606ec056902b0aae0332069cc091162307c2ad81fe81a313c46078aa1008a253c5e586870b8627bc08b81de819b241c825827c818f056434685ab083d012e7b289651f4609d4025808d981e104474984e10c660f74132408985b60c52041c89300d1009660881bb004a02ac04e80d903f101a66048c1307e230440dd82cb015a156c01f80330bfe0c4417c812f02de0cec28e89d880772a1c381888c80370a242228fae80272a0c38c400d981e1b845e5817e8013002411a8009181e22fc0e887f4801300240698c0e801715d41af400998260084608800d00162ae41f88b6712ea004c066801b00761e6417c82e700d213e427d8331057e0b3c1ff8083011200241a485cd0912))) (q (ReplayFast.packedGroup 6 0x50444989cf150e25d45b38a6d176617d45a9899d019a1ad40d481290922239c3df817906c202e400a40cd9826302c6048219181e3d2480d89c51f5e3e646d2816d1c8607fc1a781c31c5e015c32d81b11d82262c0c584111d2620444628531039a30440dd83ef01e600b47db81c7048a00966058c11181206ec1f78c130446303c2088e93138a3ebc32d8e2f1c863e647608e7d004a137c50e902b019908662908c1283fb287448381fd0afe0864126422998261b244a5870314da2ecc0d486930236124419f87bf15be1d1429480b3148d088e609831b181d07ce04a8a6d0e1a048c3fa41e183c207cc423410d94da1c2414d810c843f094c12a8248843b00b443f42199f863f1432c81a7148608f428f81f4805b3d740164217830612aa00ac94d0029083e60986c91542047c1de820d98262ecc5508151023e250437a8a3506b107f6101825f034e08f400881fd2056194a066d01b06320332105cc1308ee1f5c45541db9206130a08ac653208215fc0fe8114835f3d240d741ad9e9206b20b1cbaf02c505ee1788faf0e063f640bd8f9b1e92046433080e7111e207c7db89070fd2079c32981d583aa41040ed8166822b076c0ea8166822304541be8aeb022209da066c577019908160ee87b90c76207c13088e5111e3edc3f4899f0afe069c102823c83ef1df40fb413d98122d5438188bf17661f1c09e4209933e15fc0d38167040b004418c81e683eb079c00841b783ea03f47a981b683ff05b41048c0a83fb41141864081a08602020fcd04305e5079e821830c83bf407c2c241dd9ea60dfa0edd04b0831069e82581a683ab412c27341cf871a073a0e6c2ef039d06660cc8542836b0e342a1407380e608c20d8c919046106be10c8396835b08647d2410f821e30320d4c257181903065e580c0806b187c01a41a5853e30320cbcb5704c505260a48c14831b3d746d2816d1b721b4c043834f1c860f9411b82311d82262c50f853105323e6c1b6839b01e5062e125825882ff21d40ab41758c3e02c20b5c7a114fe23f452c406b86862ecc4ba806b0d9226520b1ca7116a611020b0c703028d057e6098bb3139e06ba0aec21f108e204c0abca6d181a1b243d4874300f6093a024c0491815055673e8da5181e3a4c41e84110a720b52002c333000904f66048903059a1b3c2ee8552825f1c34091412786e610aa08bcc091206045a091c6750c01021e0438c0a809b03a402641199e9201c208bc7fb088d043e36186ee81c3302c72180e082171b0c082c9f90955040e80d8319050103fe1ae868c81f3244448d82bc81e73024605865b1c861b4c6dc8e2f1d82369473e80fc81a31b5406840f1981e000c30c8c0f1796302c0dd82f704522d9c5298181092a1b643cb40e79f5e0bc431d40e39b4a36e4369834481c3196c1d840df9f5e12fa06ecb67089503663be872c81a730545d182b481a31b0c3bd8616818320dc45187d1092d02b607c875c813b0274608409995462e8c41e8bc3013102ae73e889c813b1fc417b842081373ebc1788666811b069440240898d7a0aba041cb170ad901fe520803a80db2a0c305406996222c4c16d82fc80bf0cfc590805e80c7041c4a2833500d9017e4c7833e80bb1df44c8404984520122025c1bb06ce01440798680808f05ac1288f9905e2093201cc61d007100fe224844d095d00e6277818c806b03b422e40259b4a36e4012402d86da3e8a013c3ed0c4212da012c6d31275008e810822280433d2449d401f8632088200dc9dd0dad00665aa87908013303c0048c1517862acc1d34017982a2774559826c801325d4004400d8a1a141c0fd400980120034543870301610026006801b181e00840048c09182206ec01f801715720b2c30f80e10806266c17284ad10621ad412982550d920aac36e801f041a006403182a109e2047c35d83a0803f303c5d98c0903fe08141f58567072a0cec24883a1114a1aec093401b804200246048c11037600fc00b800d059613dc27a85eb06620c4410680191442334c156401998220cc430f817513c9005e4ba80211822005c30f800d150e1c0c058401792ea303c006831b002e00840048c0918220b2c60780190cde00345d98a87003630246088a8715420274337803f05961ad412981f104d627f419d81df162a007c39080b0803f30440dd82cb0bce20c4009401b857e1c840584019801a00846088a870032038439080b08033003400b8bb3004200246048c110596303c0dd85e7041620c435a8aa116ce13c400c8b671542036c608820b04aa094c35a82cb10622a1c50785cf0d0e00d413f87d30f7e26fc4dd8499133a2d4c0a08ae90aae09cc49c401980323f64201849d001230240108c110376082c35a82cb181e20c4278825504a60c4417c85ff150e00345d9803f0bce12b415586dd068e1b242ea801b0ace15942ad811f183e09042b1807f12b60d0200dca87073a1c0c2c5888c80330084608800918120b2c00b81bb007e00345d98c0f1062082c35a80d109e22a8418c8ec1056638bc2f38db9018206d41a7802313163d241b58f5d11ae003c14a901b0032159c2ab811f2096026c81580fe80330084608800918120b2c00b81bb007e00345d98c0f1062082c35a80d109e20c6476082b31c5e179c6dc80c1036a0d3c011898b1e920dac7ae88d7001e0a5412a82530622) (q (ReplayFast.packedGroup 6 0x1c0c543805d16ce2a842e7814301e5008e7178091003e15846078c0b0cb630440dd8da502da36e43698087069e070c00a83f10046011c0558ec11316062c8158fd90e062a1c02e8b671eba0bc47d7841115420edc04185cf1cfa186419f86c301a203543968e4308ce231434480fd143e02144728f9b091e06d41028589042e1b92048caa110a6007c6078c0b0046011c00a83f1141e235460882d709ea07c401b86b5154232e40dd8703150e01745b385610a1a00341008813045a043c49e86ec808f2a1c4ba8b67002a0fc460780db0e060c6c4b082ad107a086c45d842f091e1f7c45b8c0914e207040d585af16fa224c1c882d8803f008c7ec8703181e2a1c02e8b67181600541788faf1b4a05b46dc86d3010e0d3c0e180db1d82406c550801f181238b409e890312c22d540398f9b02c6390c4c5818b0a961fbc0888da502da36e43698087069e070c0398ec11316062c4ba8c0f01b62d9c48181631c8607144b08703177a011c72b8309100e0242088d02b0b9e048c2fe881f14d2039c0cb873b0a6102463c08a69029d007e0118c0f181600546d2816d1b721b4c043834f03861044760865b0122303c605865b2036008c7ec89751eba00541788faf1b4a05b46dc86d3010e0d3c0e180db08223b0418d8961055a3e6c7218e2f1e9229c4096873b00e6091c29686611cfa15ac08c854b12be039c3f780a9103e3edc3f4801f01be0552048c0ab1316062c18c901b1fb22a1c4ba82f11f5e1c0c3698db91b4a27ac0588e2f1f3639f406a8e430a96231407e87ef0a6200b40738fb701361fa411082030229011e73e901b1eba00541788faf0da636e460784111d82369406a88c5143e03f447281af036a039c3f7881f2056048a011c10b002a011c60784a518161c0c543805d0046304404880f2821730244ba89ea81e71c0c543805d16ce0fc455083b70c32020c2e7833f01a21b54396846710721a24294848e8123283c4f682d704aa049c3f940858d9208d45d985290a7a0212023caa11b4a05b46dc86d3010e0d3c0e18015181e302c3818a8700ba008c0558ec11316062c4ba8f5d05e23ebc2088853028217d47178b531e92235c0488ec1002a36940b68db90da6021c1a78c0f18161c0c543805d004602ac4c58f5d12ea3d2446b8aa102822d4c4298e2f0bea0c6480d81c30316196c1788faf01b610445de86951cfa03544628e4301e619840c681cf01ce0914749893b035a3edc04d8221034e059c00881e70406093402384df132e3e6c23f8742812339f406a88c50cc206d47608c0f082236943698e2f1b7239f406a88c51542406c3818a8700ba2d9c06d80152056173c06180d1122203cc0c6841b01ce3e6c122802d0136048a011cc11002a12944ba8b67181e1c0c559831b12c220f45e18141112602445d1802281232acc0a08893181e20f460881bb150e25d45b380db0e062e8c2fa886b16a6292c4ce85390216253408880910f7e2372085c151067e042a0e3c2dd01a1018e4ac8b6705862f2c1828062835305dc0688467091d065e3e386b9061217e4265405f83b6017a091d01b063208844838115834e079c00881668213406c18c811480470fc460481bb091e10bc35685af0356204c08484cf13820cfa00fc02320360c6400f81228153223c0168f73015209a20cac81f1f6e09843f482088247079c0ef81d48237105428140cd89ea102417540ad982a03a407287f30f7a0d2408d87a9015a11ba02fcbb303450056609801512061c0c53685fd0d921f943bf87810246076c0cb8c0f012a22fc06d817903e60c1441684a302a2017c3e087d108d220a432087a881672a8408f40158e06088c60a801518263044536861f126102be10181f4802b2a8400a4025950e304c0d480db1766273c3818a6d0d9201740e3819509221ed43df833f06c205e4057872c802b304c381801514da24c200acc0b1822302400a804b044630540dd8c13019a27544e989cf14a2009410f8c0f07de1c0c3648bb311aa283c5b381410326030c328888506b9009660980cd14a2273c4e98c0f004a1ad46098bb30e06088c60a8c0914da302c3648c11060e05040ca877d00ba1d1407680b304dd009660980cd138a3ebc7cc8e431b4a38bc02b81ff02da0d3c6058c090cb606c40e18ec11316092c3698c1103760fbc6dc873b003a00541eb80f303ba1ee40e6901b1e9210544478fb703ca091401241959126304c0d480db17661c0c53686c9038e04a40ca849111ce23fc56f884b041608320e3c8a3114e2284452820e819b00546058c090446303c6088c15019a012c0f880010d6a1c0c6098a6d0d922ecc08d81a9067e1d144a58223182a30246088a870452186402e867101da09ba066cc0b1812303c60986c914da2ecc08d8c1103760fbc543870300ba18645b3832302be055c11488130a7a0a4c34482bb0eda2224061401598262ecc06686b518261b24607801501b605044ba8b670bea2d4c571899d092103366098219138a3ebc7608e431b4a38bc02b81ff02da0d3c6058c090cb606c44c58f990d92088c3818c0f08223a4c40888c50a62275460881bb002a39f40708265005a3edc0e381c3031607340a08a870da625d45b383ef13da36e402e89c10042186481584df143a09840fe82911766194406188850921005660986c9181608641838c0f01b6) (ReplayFast.packedGroup 6 0x16002870f00aa303c3cf817300ce025c3ff816a81430aec17b89f0812f2a8411c40678142001402a8c0f011a019c00b870f006a261c23d408d8f3e05cc4168a4d0182023419f89db012d028602a800509760112033c00500aa1b1c6094055800a001c6054023982209540728296800b2d9c60780230f3e001460481170fea2d5452740159812019c05d867708d900362b0817d014214544d940058046303c550800513b625f44ab874901ba2b2c5b38aa1169500165b38c0b0162003460880150046005c17b8975006a014c0dd8033181e2a843cf8bcb14fe2564359850b128a0eac0c08b1916222c4c3868a53028a0154113822b0aea0f0c00285ab02b2170c34289af136e032c37082e08163302c60881bb1542008c00b8c0f0f3e2f2c006804516ce25d453f8959129e09042858945076e173c30c86c30a2e02e402c87a115a22b543fc87a9080e1242057c7c716aa2d9c48182a515de1b0c35e85c307ce019c05d860681573d740da8f490cc102467ae88e5035d008e011897513d5021e05183e68047008c6058015001a302460780d3182206ec05283f11542036c3818975028e17d40a08087055a123c2178b5315ba2b8c53486ad035618f43cd4023981202447cd8023181e034c550901b1b4a05b47178213069e070c00a82f11f5e00342088ec1060e3d240e082471816196c0528fd91cfa22744c5836b0a961fbc8158123103e390c073805700e2134446240a598220bdc30f80ed099a114451782530db9028e41d8480812325d4043cbb3181e29b436480d31542036c381800d002a30445b38a87060e0504498817516a603b401a8c0b07220c4c0b884928047303c0698c11002a003401180351fb20f5c815831b1816302432d8da51c5e084c0b6834f1c86015c0d881c31d82262c1258f9b20360bc47d784111e9239f41b584d10a9623143f7807101ce207c48381090fd23edc447841504ca23d47494023a056303c006831b17862e8c60589751d82302432d8da51c5e084c0b6834f1c86015c0d8898b182206ec7cd883d002a034c55083192036070c06d82f11f5e10447ae818b16ce2a1c45b80830a963d244498b531cfa235c1c884d1004623143dc80e7048a15dc0bd861f01da25242288635099901e63cf81d1060a1e7c04a882d1506005c5e5870316ce25640e8805d020e112c46d87a1023a10cc0d4815080db058c3cf882d00572a0c3cf8bcb0e060b0c314806312b20c1409d806d01f20342014caa117962d9c02e802b0052173a039ce2f0da636e47608da51cfa03f2015caa117962d9c4ac805d0a16173c0de8a2d00d100a650580d0801b2a840068a83181e2f2c06d870316ce25d40a0805d0bea23242e78b53038d0036607800d01a5007e1fe814e801b00344ba89ea801b1b4c6dc8c0f08223b046d28e2f001a231473e80d4801b007c1eb8c11002a00ac81586d31b7236940b68087069e38bc03981c31d82262c125800d0c3e3f641788faf003a01e47cd854b005207743dc80e7103e098410487e91f6e223c7a4841480f33044006861f0e0629b4498401f803e304400a802b20563b043698db91b4a05b4043834f1c5e01cc4c5800d0c3e3f641f882f11f5e070c3818c0f08223d740c58975150e051c0ba848f02b63d247cd8e7d08ce152c06a80d1118a230c298866101ce223c0ca402b803e00aa014cc091816196c7218e2f0da636e46d28e7d01f9007e550885318223b0400a800d0c3e007c3698db91b4a05b4043834f1c5e01cc0e1898b0496302418c901b1fb20bc47d7870312ea2a1c60581750cb6390c7a48f9b0e760dac0388e7d0a96039c07e87ef103e105428182211f6e069c3f480af02cd007e00a8c11001a187c76086d31b7236940b68087069e303c014801f1c5e01cc4c5831b1f36390c6048c0b0cb61cec08c80e705e23ebc0e1824b003a152c7ec881f04c2406c7a48e7d01fa10542818fb70fd2080c815810880471b940b482250d860b62006caa110a6003200fc86b13ce0242006caa118220054607801f004630246058079001a178c2f48a0f037600cc023400d981203341f882d711aa13dc12a821f03d200dc14e800c813f1c0c4ba8a870161011e604870316ce020c02380f3076e204c2588589067e21f41e3814e80f3008c015cc0f17860054381814701e5008e085802b004501de3e389030e06027c05186770efa01dc3a38a690b1206ac03c8b1116260b7c16d863d0616096a015cb5512061c0c6078b67150e017418b83b7101e202c49e8151067e285a011caa1003e1c0c607801518222d9c543805d181606ec0638e2f003e303c605865b182206ec5438b67154200541f88703141e008c0ac80d10cf21b543bd84670576221c3ba8763021e1a2c4cc88130c8a112c05282c100562c6412980b7016a23e2011cfaf003e0f5c00a8da502da36e43698087069e008c05581c31d82262c1258e430e7600741788e7d01fa07740cc8c0f197240ac3818a8700ba2d9c550901b01b6104403289990e5a1dfc3c0862b023e3e6c3dc80e71d2609140db80ff0245031e06185cf0576329c3bd877513322c345818b19110a02dc06340ff911e026a048caa1012a0a3a011cc0f10d6279c5d18029178620f4550870316ce2a1c02e8099076e173c65080fe803f007c6048aa110a5007e00a801f181e02440118903008f)))) (q (q (ReplayFast.packedGroup 6 0x11ac4ad83df04ed004e6068c0b000e002c60880211542004a010c00f181a002c60784111816001c7608e931c5e39f46d282130c26231480d902b141e302432d8005182218745508b67010626c401d4013800a1c0c6078a0f150e2d9c520808301860cfc15d872d13321214434400f8016303c50780051812302c60680071822074c30e8c130d922ecc00782f7009a00945178b6700260dbc13981f1108e204c3d480b1072a06040dc4013981a00146048c110c3a00941f481d30aae2d9c4ba82f718262ecc3648a6d02be2a842a48a4101062654021833b08ee05740ab86b5121200142ab8c0d150e036c19f83910209003e6098c0d1816001c0058c0f1812001460881d30c3a003c1f48aa10b4a004a007cc130e0630345d98aa116ce02aa005c0051812155c6058c0d000e30440e9861d001e00e41f484f909f6002c12a81f103d20144153829d11ee1c940c28189033e066c3c5400b98160014606800718221874607800f007230241f48ab9004a008427d84f9119a155c00583f10066074c103802d008240ac18c901b1fb23b046d2816d1cfa035c7178213026622744c5865b047e13441a9801d1f5e0bc47cd854b0fde15dc7a4807101ce207c4838081047a004418090410ca61fa47db811b1c8601ca020cc0d000e001460881d317861c0c5b38a8700c100b6002836906360d442e6842708460f441d14025800a13ec27c8c110c3a01344744021800a30246068c0b000e304430e800f07d213ec27c80390ae2155c0e9802104aa07c40f48051054e0a743c5805b033a1c92010cc0d1816001c604800f181e3044002861d03a600e460983e91572004e06d8703181a2ecc3648b67076e004c10a8742801f30346058005000e304430e800f09de00841ba836f03e20c74609843b018100860028c0d1816001c60881d31812155c0078c0f07ea008419c808b181a302c0038c11000a0c74129825503a6187427782d701262f0c1f88aa10672174c2ab8b6712ea21ac4f4802505ee013421e88210652256c03e876b159e14540c08b4d0306012407d8a91008100960b080f280430014604855703a60fd430e84ef12ea304c53686c90636010c01080250692127411789d514410096604832f03e200dc35a8c13000a13bc2ab81d30c3a04fc39e89d5042212740e5850f053a07ea010cc1304e20222007c005001e15040128005181a302c0038c110c3a003c1b7837503e2074c5b38981181e0ba40108637108e204c04c8a87025604c41e68240804300146068c0b000e30440e9861d06ea0dbc0f88703150e2a8c5e18060801f009417883192036303460580071d8236940b68e7d01ae38bc109889d131604cc12c8f5d181e1044604865b000a304430e8faf15422d9c8158193013a1ad4007825504a63a4c50f8055016a16e41958153009a36e407186d30e062a1c132805d012218640738085048a3e6c2bb802d1f6e026c4838081047a004418090410ca6093426f8e43004102760028c09181a302c0038c110c3a00941f88c0f07aa01fc27c84fb000a30246068c0b000e304430e902b06323b046d2816d1cfa035c7178213113a262c0998259013a1b4c6dc80d50cb608fc1a98f5d143e015480d8aa103a62d9c38180ab1f3614c407382450aee2a1c02e82f108223ebc06d801302c602647a486611c86257c0548fb70136241c040823d00220c048208653049a137c7498020816b303460580071d8238bc0028c090aae304430e8aa103a62d9c0c9902b07e2406c32d89750a9202d401d804d11d216ec4ad8005150e17dc1208769076900ee1d68da502da39f406b8213113a262c09982591eba287c02a8e9305e20c6460684111f5e36e4071803b0e062a1c19f8265194e01743ba809111ca390c30c868901ce00840428245035a3e6c2bb8fb70136137c483824d0ca6410418081f9047a00445e1883911b9004e5438193181a204c48482c105760bf401d801301861f1449e8889177a2bbc09c81ee8157064c6068a8700ba186436480aa80ff302c6068007000a30440e9861d040e155c5b38aa100660fc417485490b9215a42b785cd183e2f0c0028c0b181a001c60881d30c3a1c0c54380610c6e131c095870a80c3303441e853900fe017415d882b013100966068c0b000e0014608861d182600941ba836f03e203042a0843a804b30346098bb30d92303c0028c090aae302c0038c1115422d9c0c980c70d6a095412980250656013401b801302521c0c543805d091500960028c0b181a001c60881d31812155c30e8c130a92022c6068c13176629b4364833b06b20014605800718221874604855703a6152409f89d5181e183c5b38aa103261c0c012833f02ae0bdc02688e9029e204c322832700c2239c01e872f0262114a063c0051822074c60485570c3a2d9c5508193181a304c5d986c914da1c0c04484f909f60274543805d0c3202aa060cc1314da001407740ab810a25dc344872d134e1e043bd833f023e173c3e2813717922ef423f83568113304c0558548809f03043648a6d1206043404481130242239c027879481830c141bd81f2816f29b44e7812f02f102d630783a5010502c65078c0d18261b24536815f176628cc3d4894d0f7e1c340ab8359158a2b5417a40ab887604fa04bc1d10fe900160028c0c80cf2d9c22540559f5e0bc405583d70331) (q (ReplayFast.packedGroup 6 0x1c55080bf00ca056417b89a30d6614042d5804d1026211c19481f08033043c17686b503d6211a00acc0d181e00044ba802b002324240b1400f8002256408080b90d99003605d80d88017303400080050016187400b400b981a002c00b80008017002c1cd8c0e80173024000800b000e303400286c7181e009c035400b8002303400b80050016074c605400b981a00343818a6d112200044e2800501de001c005805e801b001c00089c5000a29b40778c090392002c3818a83181a003460780010dc205dc0fb80b2801b1c0c0008a83000a2ccc09a400b800a0ce427f4007981a002c0008c13138a29b460680051816074c30e8007063e2ecc05388550d920c8c381858100be30241f4804b09f213ec0f88c0f103205fa005c001182630544e48ba503ad001e0008c13138a00046098c0d1516303c0bb81d900c500066078c0d01a600146068c0b000e304430e81d30016000400682f70046003c00284ef03a600e44ba825304e600445b386b5181e0ce400a82d7141e174c1f88c0d0f8e240c0878b551542173c33b8019000a09cc06580c9017a26a4227895b009a208200cc01f0e05003e6058c0d000e304400680050c3a00042778b6712ea002c1a58637181e00642de8093181a001427785bd07e2174c40e800e8033001430e870312ea30344818c1314da1b2403d8743012a1e4c05b80ac802b30340498ab3001d00466078c0d012a1ad4002861d09de2d9c4818c1314da1b2420681a5016e0cec197847903e2054c027400f812a23740478018801b002c6078a870e0601745508020800300146068c0b000e304430e800b005a003c1eb800d004e240c00a86b5181e043c1908f9b1d2636940008e2d042601bc80d8ec11cfa3ebc1788da502da035c7168213026622744c5801d0a963f643f78319205615dc08b809511ba10445b383b70cbe390c02b88f504ca07743dc80e7103e241c040823d00220c0482086530fd23edc7a4811a805b0c6480d800b181a240c00a86b506423e6c7d7800d05e2302c0038ec11b4a05b473e80d7000238b41098133113a262c037801d0a960014608800f004e3f643f7853101ce207c1108c0f021e1044749861d012a045c5b388dd20560edc483865f0102390c11e8057002223d401d8300801f002c6068903002a1ad41908f9b1f5e00341788c0b000e3b046d2816d1cfa035c0008e2d042604cc44e898b00de00742a5901b1822303c2088e9301c609940ee800f07ae1ee40738245000a18745aa810f04a60fc43e38319012a045c550816301b6237403b85c315da0cec1bb902b119a15dc7ec881f120e020411e80110602410432987e91f6e3d2408d400f981e002c5438c0d12062a840b180db12ea2d9c1c8800e802b00040058c0d0f8e240c0028c0b000e30440e9861d005a0bdc011863701d20cac0678c0f054a1b0c0188b5515420052018cc0d000a302c0038c110c3a00b417b81d3004618dc074832b019e002c60780010061005600185f3002a061a01dd04104ca08743294031981a1f1c4818b551542000c4ba80af018900b6606800b16aa303c00683f112062a840b180db00ee0082001caa1181a1f1c15285d715de1b0c2e04001801a0fc4606800b1206001460580071822187401682f7009a0094517897507d22d9c00186b504a607c46078273000216ec0878b551542058c4ad807d00ca2c4c5888677048229ec542830b0c7a021c1dc4003981a302c003802d004a0014608861d019e002c006855700660bdc51781d3040e303c15286c303560e6c42381ed03c20fc43e38b5515421224577833b1632170c001803104e614ec0dc819104f20a1c2e68699070e12c40b286390606307a018cc0d1816001c0168025000a304430e80cf001600342ab803303a6081c60782a507e2152403f85690ade18e40b784b10d3100b60058aa1181e1c0c543805d0041003e051800e804330344818b670326003c30c80a2801f1c0c543805d1206058c04b8953089601940348a690bf900360058c0d0f8e240c6098a6d0d922ecc1ab87030fca01ec07b81a2801700146058c0d000e304430e8c090016283c2f185e91912003c2778b67004200b417b804d145e00c41b7827305c62a8c0064031800a3044604804d00660ce42e984ef0aae074c30e83f5081a004c1138207058e07c401e85b7065200c40a6402d98220014604803303a617a42f18a0f181e2a840234021800a00841b8809f182500866068c0b000e002c60780051822003c30e81d31812283c2778b67182629b43648703081a00142ab8aa1076e144c0418074802700142b482a3112d003e0058c0f141e00146048c0d1816001c608861d002600941f48aa1010629040e9804d00420dbc0f888471026003c01985e30bd2081c3ea870320560c6480d80a51fb23b046d2816d1cfa035c7178213026622744c584111d26184c462801d1eba287c02a87ef0aee0bc47d7833f0e863d247cd80710cc2223c0738fb701361fa4483865320820c040fc823d0206037c07084d88043002c6048c0b000a30340038c1103a6003c009861d004a0fa42ab8b6712ea00cc64485e90bc61524010800518123034605800718221874009802507d2003c60784111d8239f46d28e2f04263a4c30988c50d6a094c05a4021800a15a460881d3040e18dc44b816f025604c409284b108b2) (ReplayFast.packedGroup 4 0x240c08b801f012a052c19b895700310046002800309f213ec00687f1000e005401a8001181a303c3cf8bcb15720da42ab81c9005e0cac0f88267181615c417b87030c6e0bfc41b8173105a202407883f703421624238400d981a303c38180011506004460680290001000e00a800d00023034607879f000a0da45508c0b03a615c41f482f70a92061c60481170ab2240c3e380950fea1e8400e882d12ae121c0018ad100cd00360008c0d181e1e7c002801506d2002c0038a830e06302c0e9857107d215245508c09022e156448187c7012a1fd400687a1105a255c001843300b206f41f883490676119c21b401f8f2e054459b8654803b302433b86108033302c0028ab90c6e1ad40878b6700c90056002801503a6302a00acc0f181a00544818005012a00645aa800114fe25644ba8b670482000c3238aa10f3e142c2e5806518162b440c0810f05ee01640c786b5058207b408b4019800201b46064015981a303c60480150002302c0228975002212ec012802a802b000453f800518122d9c4ac8015181625d44d1868b05ee303c00c853b028a060435940198002256453f8005181207245b38015181625d44d68241181e2a84032815905ee268c3598501044a0d5405f800700320014604801518160724607800114fe25645b389750482))) (q (ReplayFast.packedGroup 3 0x5c0004003800a000c00380391815001e000800312ea303c0038a55001e00140018001000e002c1b8837506de006c0f880108017000c6058c0f000e0034008825504a6002a007cc0d000a30243e38903000229fc4ac8b6704821e7c00680110d6a004c597800f0609004e00089590896078c47d8ad301e9002e002854f03a60fd42b78007006613bc19c85d30016303400083f1029200fc0098821058e089c026803700f217aa008c00509de16f2006c0011369000e6068001000a005400184f909f6303c3cf800d0fe2004460489030f8e302c0e9857105ee014c5aa82ff030e00740008bcb157200144048c0d1812) (q (ReplayFast.packedGroup 2 0x425d8044800b00140018c10800b002c0048001000a1874075870f001a1ffc59f87a114fe10e2006c009000a187438788f1047611ea005c001000a002c60581bf07d22ae42b88c0f011a028402981b30302172a005c6471811002600b8000800f002460540038002001460680030c3a005a001c003181a) (ReplayFast.packedGroup 0 0x181a001c0018c11000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a00800900000004000a000000000000040008020000050000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a00800900000004000a000000000000040008020000050000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a00800900000004000a000000000000040008020000050000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 54, 77, 87, 102, 157, 159, 174, 204, 207, 219, 229, 231, 235, 250] 0x40008a00800900000004000a000000000000040008020000050000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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

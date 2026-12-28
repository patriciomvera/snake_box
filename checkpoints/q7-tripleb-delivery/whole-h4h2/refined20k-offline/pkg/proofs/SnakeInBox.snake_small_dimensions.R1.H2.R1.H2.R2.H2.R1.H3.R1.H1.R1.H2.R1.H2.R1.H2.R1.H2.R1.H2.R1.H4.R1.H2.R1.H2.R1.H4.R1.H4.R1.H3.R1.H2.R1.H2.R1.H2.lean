import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c436831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc658523e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ba2744d895) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc53837) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd55a3246)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1161f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644a889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1d239c728e3)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15629451883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xcdd94242)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x73066)) (.fork (leaf 0x1822c457831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x11d88a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xdc5b1360)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c678c7)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844e899) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e434839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x85)) (.fork (leaf 0x1822c4578ad) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea19431825) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xd8daa248)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2e45b837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd1d9c244)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x104a07) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdf5b736c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d89d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844f899) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x20238440861)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x124818)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5582f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846f8d1)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee19c1b827)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023c4768d1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x122814)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdd5b3364)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227448821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x5702e)) (.fork (leaf 0x1822c4578a9) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xdb5af24a)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a804)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2e45b897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x123816)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459833) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xc4581300)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f22e45a839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a899)) (.fork (leaf 0x14624c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb6d66234)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2dc53897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd5da4346)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc558a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x16629c51883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xced96242)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc48831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722a452889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xdcdb2362)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234466891)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822f45689d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722d459895) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844e891) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xcad8e240)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x87)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023f44087d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x142854))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xd9dac248)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd259d338)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f2fc)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xdfdb836e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23746689d)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba35469855)) (.fork (leaf 0xf21dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023846c8d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xd0d9a244)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11e80c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xdedb624c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e821) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x121892)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6a054)) (.fork (leaf 0x1622bc54831) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e2844f897) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xbdd742e6)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdbdb035e)) (leaf 0x1be33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x17627c4d81b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xd45a1246)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x19222424809)) (.fork (leaf 0x1762d459893) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11f80e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xe0dba372)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235464859)) (.fork (leaf 0x18622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x16a2cc51833) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc6d8623e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6565234)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1da3ac728e3)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x15a29416825)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x15629c51883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xce595242)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c457891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xbf57723a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622a452889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xdcdb224a)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2944682d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822f45a89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422744c821) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xca58d240)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e42c839) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7)) (.fork (leaf 0x1622bc56891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd95ab248)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63b4758ab)) (.fork (leaf 0x13e2744d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb255d2b8)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd1d9c336)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43a83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xc357f23c)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c63867)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722d454839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb824c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467891)) (.fork (leaf 0x1e61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f891) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd219c32863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x124898)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc39857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1f63cc758e3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023846e8d9)) (.fork (leaf 0x13a2344580d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x122894)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c456891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16626c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12681c)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c237c6789f)) (.fork (leaf 0x15623445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e821) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x121812)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4b88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ca31452865)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xdbdb024a)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4561234)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc4b837) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x123896)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429843) (leaf 0x15222414809)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc4d82302)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba24c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646a859)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f899) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235c63857)) (.fork (leaf 0xee19c2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11b806)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1b23542c855)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x116a2b)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1662ac51883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xcf597242)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c457831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4d88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625c49883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xdd5b324a)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e27c4b817) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11e23445883) (leaf 0x130830))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844e891) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xcb58f240)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5602c)) (.fork (leaf 0x1622bc56831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12589a)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x20230440841)) (.fork (leaf 0x1722dc53837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xd2d9e33a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc3d802fe)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d44c839) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021e43a839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x5)) (.fork (leaf 0x1622bc568a9) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd85a9248)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2c45782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x140850))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xd159b244)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c23646b859)) (.fork (leaf 0x102a03) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11620c05803)) (.fork (leaf 0x1622b448831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11e88c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be35c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xcd593242)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6d05a)) (.fork (leaf 0x1822c457891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1be2844f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11d80a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xdc5b124a)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1422744d895) (leaf 0x139842))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb5563234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d639471863)) (.fork (leaf 0x19e27c4888f) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc598a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2d452825) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x12622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11f88e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858))) (.fork (.fork (leaf 0x108a0f) (leaf 0x12781e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c20ccc36d0d9606645078a6c86ff1a3c34681c486fb28f4462896086f317dc4b1437181b618621b7c823038904d609a8a5886db1b5458386cc86d7035c08e81ca86d3190c57c864486c71ff43ff8a6c86c31534575854a86bf295c30c8af90c2d0d763f78b150fd90d6e3ac89ed11bd0d663458a130d950d5e52c80cb07d604aa1a8ca150d950d3e52c85cf0c850cb60e985b10bf616a2195c2e105ba071a097c12f14b10c5637582fa86271fc458887f4861f232c46681c485f720043fd81ca85ef0cc420b429790ca21a40e5428b852e0a540dd428994ba20dc0c0883a850b0a1414081ba84e30a2c14481ba84df09bc13881c685eb3c2c78d422b8456352a165c22b1a910b261158d46858f08ac6a242c58456350a0f2c1e518bd0b0e0f28c5c8583079462d42bf83ca316215dc1e518ad08061008c508573080462742af84023132153c20118950a961008c488423084461942a3842230c214dc211185d0a461088c2c850f0844615427f8016308a13bc21b17a509d610d8bd084d7086c5e7426984362f32133c0851761085610a8ba084b708545cf4217842e2e4a10ec217172107fe5c1821d03fe2dd212bc21d16e10116529804484ab27c428186aa84a31dc447e424f852206ea126c58b0b1a29b2123c755121e1e32117cd5d0ee6357a115cd3f00023502112c6d90db61b7436f81cb102a205c536412b82562962111c8cf11a20712110ca570c3e2b6430e4219931a241a109cba90a0a2eaa108cc2703a630a2100cc45188e17620f8cc35154630da0f7cc6118c603d607a810114ae17e452c41e598a6075c62a4097982a304c54e8bea8113025c5ff400b8016303c5ff81e10016083c10d8c0f01122f0c5e98be30016086c0428c0f011230445fb8bf917d62f7c5e882211781078654c8bd681132ffc5dc8a8d1775002e111808904362f541078bc704322edc10a8ba703de07940f88201042207840058f191e2e2cda005c00b168907860f08b52842308445ae420184022daa0f8c1f116f507960f28b8a83df084c5cc40898436083c0428215042e2f9c5f48bd717a62f0c5e28bbb17662e845c9822503fe07bc5b98b7516de2d8c0448b60844b2e0c2b28b7e8447086c107808517f62ff45f5821f17c62f4c5e2822197622ea45448baa843f2fac5498bd6843b08745af81cf16c108760f78b6284372f240ea8bca841f021410c8bb4810b086c10e820f03fe07bc5c28b8716fe2dcc5ba8b6f16c602145b0421d842e2e5210dc2151745086610c821704262e5a10cc2151749085e5c68003171d08565cd81d11739084e0f2820f171107960f881e516f107c610081f116d10806108820116b5084610882131e2e3c5459a421380162d0a108c1e116a1083e0f281ff16ed07960f881e516cd07c610081f116b10806100820f1e2a3c4c599420f80162d02100c1e1169d07fe0f281ef16c907960f881e516ad07c60f881ff1e263c4459841ff80162cfa0f8c1e1169907be0f28b5503de07c47878f0d165907c60058b3a83df07845a441e583ca07bc7888f0f165d07be0058b3c83cb2d2c0f0ca53168d002e5278b388013002456b800a83bf002456a800a83bb0024569800a83b70024568800a83b30024564800a800f002455b800a800b001453e800683af001453d800683ab001453c80068007001453b80068003000453a800283a70004539800283a300045388002839f00045378002839729545288a68838f294c5278a66838b294452a8a648377293c5298a628373002c5268008834f2924005419d9486002a0cdca2b00150666513800a832f26b400541959356002a0c9c9a700150646455800a831f22a4005418d8f16001a0c5c789000d06263c38006830f1e1400341818f06001a0bfc781000d05ce3bf800682e31df4003416f8ef6001a0b4c779000d05963a1800282bb1d0400141598e7e000a0abc73d0005055639d800282a31cdc00541378e6a002a094c5ed000d049e2f58006824b17a4003411f8bce001a08ec5e5000d04462f18006821f1784003410b8bbe001a082c5dd000d03862ed800681bf168c00140dd8b42000a06dc59f00050366294800681af149400340d58a46001a069c521000d034628f8006819f147400340cd8a36001a061c4e9000502b627280028157137c00340a989ba001a053c4d9000d029626b80068147135400340a189a6001a04fc4d1000d026e26680068133127c0014095893a000a049c49b0005022624c8002810b125c0014083800e1254002407d800e124c002407b800e12440024079800e123c0024077800e12340024075800e122c00240738006122400040718006121c000406f80061214000406b8006120c0004067800612040004065800611fc0004063801211f400540618802002202fc32b0011017610c800480b7085400240598422001202bc1e1000101560ef800080a70774000405183b60002027c1d9000101360eb800080970754000404781aa001201fc0d3000900ee05480008073029c000403181420002017c09f000100ae03d8004805301dc002402780be0002012c05d0001008e02c800080430144002401f809e001200ec0270001006e0028021000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15622a3c0010a8d184e0e98335016a02ba27dc1d109f517e60e8852d09f5124e0e785188853074c2144491921624342498490870b074c07c80c7015d00260048384875b07441d1424780120eb210cc96913022572105c20904160862002c005048d11ee60a858518250e661f780090646116c23d40e38a9e2b942aa40c183ae0e6406081390172038a2fac7310012267c4518a4a86e30dc452b4007800e1ce22f8c64914b117be3258a58855b0ab452e45ed80021d122f5c1db136111d60ee8a2e83bf077c23a4305860a297a295c1d50a5517a641c8a5c83c700040f145e790762972270c00309c117960e980ae85570aac52e42b18562297215ac2b514b90ace1598a5c8bc7075c2f7413182622962201c1db080504b60968a588237046c52b4115822a295a08bc11714ad046608c8a568b53074c2d445e18c2e295a2efc61f14ad169630c8a5689df077c51f429b8012292a135c1d109dd085e004847a83c31b6c1b640818536020460e8c130b0a3052040c5a504d62ffc0f0826b17fe1694040821717e22f6413485650426096c10e859104ae2db45408b6e83c32fac5f781e1042d02060408bd68227044c52b423d846e08f40dd45dd94261a2c26945db992e195c64c433b867606ea22ec00908ba11ea2ebc87d110a29b22eac98f0b73257c58b89568b2316445c0426b84d6301a2bdc57b1dbd169e2bd8edc8b4b09ac604421384262eb22b2c5651779168e3228a588b431b7435243e187ea0f84535459f9d76264475e42739b5e09cc6d8459d99d21b84675459b8db616dc35445999bfe21ac70045979a4a1cbc691459599ee33a46758ab48b2736bc4018db08ab321fc536403194be2a44182402f806200bc095453f94ba09e418582b48a6b0bec29a81ca826704cc52c44a193d6279c536431994be0c1c18c8304864f14541a8432587e603a41df42f98bf618040e2427f82da05ac0dd4275864a0c9c28a856e84cf29642e9848a843f0be44358a5c8437183430781c48423073c250420f8c12180c0e242018f2225b43e641f18d522bc435241e593de16d435040898b961b6c367408585be0b6c535400b83e2164c0f28201042a310c108827504ce002c042820f0436308c6098c25043e02245eb8c150a7e2eaa044cbb1178a02245eb8c150ab22eea044cbd317822f445f28bf70112302a133c26717be09fc04b8bf284eb09fc04b827517ee30340058c248b2707bc63641f1990231fc2c98c6f03e231c22c9c215187e0ae416182a383de31aa10ac2a30b2609ac606821504ea2fe22c9cc2104d6301c5ff8c1f182a2a7c609426b842a2fd45f9821f042f07fc5ed421583fe099c5f041ff84d6164c2ca8215042e16440ff459584262eba2c9c565177d16465be84cb16fd163e69880071a6516366b580051ad9162e6bc87951af5162671c88a51c75161e75889771d6515ee76d89fd1db115c677d81df1df909de78180091e0909d61338be504ee15941078bc284cf09d42b8821304cd15c62b28bc08adb27bc2de86a08ad3030409c81328acb2ee428b8bba8abb304c60a85990b26072a2adcda91b7a36fc6d78db11b462afc6cd4033896e293c01941e994ba09ec0f482b48aaf27bc33b89dc8a8f080c11b81e28a6b1d4c3e645298dba1b6c17d4521800208b42904527901a29b2292c7ed0fee12fc28d81cb100e29b2291c18b0395146e402851a8a4307ac0f1451f89fa1aaa28ec5bd0d4d146e40581ca89cf2974280888909cd146629784a7094113ee41084f909dd13d6296852f038913b63c8896d12b90d3e1a781c489d713fc0e888210a0e0e8a274c9f10d4504960b8816909cd038608580e10d45044605581cb0222049435144dd94b2191c26e80ab0395139e52e84df163a20f2272c8e3161a2392271c4db0dda0d8a26fc83514b9137652c848b020a191a26dc6f10dea0bea26cca590e56173424544d780d2071a26acdff1c0210044438a5c89a7275458e89dc849f0a3412744d192b22bfc4b0405b859a016c16944cf917622f40e244cd8c36295a25dc573019a127e2bf81ca893b1e6c3ce81c489370d341a581ba89330f141e68a6a819b15cc066856e892f20dc52e449588420cdc20b44938b2a165c536449192222434485890f0396163c2c88a6c891f3a3c4898e90891b220c44481ca8917190c52c44898cda19ac5364487808e071a242c3cb120d120e552813089031ba4536447f922a2464536447d9192231c0e244798f2e1f1223bcc9d196511ce2c085830795117e28586d088971744225445595c215e2229c83f14b911463b8899b06b9113e39585110d1e0e1a225ca13061e10d64808b11120910ce1b187c686e3037c1b844298b6616a2211c5cf11f9101676281db1d8d10066ff82e31c010ffe5018a0f06c50fee2fb895c87db374c6f343db8bee265c3c8839483b3391c0ec8e4887b33b941ec438b87163bba1ecc38b1dd90e5e1cb8a5c87af24344858a6c8797282c4ff8a6c878315d456f8576877b29641bd837502610ebe4628a130b9623f21d6ca3714161ca4525439b8736295a1d4c8ff1652240a1d2c8a509920e021d1c52d09dd0e6e093811f0c2d0e5e1588ab905650e564ae8b2b12b50e3e747839b1d210e363e28b150f850e2e77481dd1dd50e262e988fc870f284c2e986ca86df20941b74385946a292a1c0c56f15d6) (ReplayFast.packedGroup 6 0x20d641a8b0f107120ee4ba87c6907313044cb87f2906f1f1c58487c8906b13044cb87f088a3132422848338dba1b42418c2fb03961d54100450f8dba143c368456f913e1454264856e8f8712c43e387c301522b8c2a9482f8eaa204c3e4482d89ee09aa40ec08714bd206646f811f11cd12962528210902b1b6c369480b8252043c36948058af22ba42b9480392da1fe63ac87c5014e1f323f5c4b10afe154a3f4c96d11621eaa3f2c3c906491f7e52e875913f6125a3edc4b512fa1f121eec3dd077d1f5e44784b50fa51f562bf836a8fa7140c38b854c8be71c3c2f947c38152029c2a747bd8d42035435347b58afa13f42a847ab8e761de23d2c3cf14ae16f44bf88e48f371ebc3d488e68f1b284c226852905f61e2e2e586d28f13260c373c96712c117ce2f987068677108419d411594ae0454550811a83e729740f982dd0569195617d86e70ca91e1e25482108f0b03bc0dd44dd8fda1fc40b784dc895b12b41084335866a0ccc0dd4783818e17923c0c607132e255a3bfc0cf01ae15d23bec4ff0afa15423bdc1cb05f61d9c3fb477991ce23943aa87778b76072a3bac8e5030e237a3afc5bb0d451d1645a88b703891d0e3a785ec8e831c2c39fc5ff0e0d1cf652e85010d4a03642f3444d8a161b7436a8af70da1052621f844d13a9050e0a1814906551cee48789110395120e52c8483025d0cee4fe89d686730ce419d47398412078a39bc0b902311cd60f681e28e6704e409e832a8e6303142f2472986920d1c0dd4723827204f40e3471f867e1c5621084168e0b1ee43df88de8e0708fc12081ba8dc7230446181c48cab0d8c37182fa8c8723043b585ec82cb05940ac88fc8c83383470784011be637546ef45659d26159231fce691d0918ce7348e7e858f396c71782c68c63381470c462f9bb637d2313cddb1bdd18866da8dca8c3f08bc6cf461d9b16367a2c7cd8b1b49162e2c7858a8c3733bc681461999de342230bc46f19b118566618cd88b2f330c66f42bb857632ca0f7c1ef191d163663a8c8e8b1307bc644458798ea32222bdc5710c863a022b8c57b0ae2190472e457b8b1239aa2b8c571058e18fc71845718a2618cc70d45138a2618c47034513858a18bc6f842c5858a189c6ee42c5854e18846e642a784b6165c6db425b845e16346d0422f845e096c15382c51aa908be1178d8c84b7144c12d861f1a35144e289861d1a09144e238861b19e111c6237861919b511be2378617198911be15d861519690aee15282bb193d0a960f782a5191507be14381ef18ed0e8e41284f703a21a1428983a2889701bc033844a809311c4024403588de00d20ffc1ff0ca908760ff8c03043a161c60d428783fe0a1c2b88c04880b10142bd46498c9215ea326c4050c991be6324864c8def3a3475046f39d163a82378ce8d1d3d1bbe7458e9e8ddb398c73b46eb9cc639d2374ce2505951b266fe8e128d8f37ec70946c59bfa384235fcdfb1c211af66e98de88d6b36ac6e046a99b5a370234ccdad1b851a561608d968457343c11546879a2208aa341cce719f519f66728cfa8ccf339c67e46619976333a32cccbd19a1002e0058caa8caf002c654465598060a1a0ffc65503fe2f7232acbd917e109de779827685873bc413b42b99de63bda151cef11ded02060408c9284af0204648400b8102002c64a421584ae31e2040c65505460b0c15c8081042a310232ac25718f9194612b8c7a84ef3bd413b438b9dce0e2a2bdced70af5193676a857a8b4f3b4c2d3464b9da2169a202ceaf0809192675684048b233aac2c846479d5216422b2cea70ac9191675285648c87399c2c4c6411cb10b2e71b82ca859338d416441d99c6607642c48e4083b3076472746418c7e190471685891c7919060ec8e4a8c7f385c319ce030c6337b4317cdd90c4f3724310cdb30b2f36742c6c22f1b110b066ad82c0857f356415f42af9aae0aba2c5cd53054d08be162858b0b1a35441178d608b1b16346b7458b8b1635f2115cd2104550a4668f829084d33474134458f9a32096a162c61f058a163c68b85971a4d163e2c78d348c3f340430ecced0c37335c30cccc10c2f32c430acc9b0577321c152c1ef18e50a1e60c821c83df161c0f782bb054a30e460b828683df07bc6324587980215c65ec8bec84272dbc10942f596da084a13bc2f504ee15c4780427784ee3c2217ac2f50b0e15c477f458784ee3c1a202c4051d86161c75c4405880a3b322c8c5911d82161c75b4591880a3b2a2b2c5651d7e161c75a4565880a3b22165c2cb0b123912165c1d91ca50b2616485891c850b260ec8e50858f0b1c2c48e3e858f076472642c185820b1c1178d68858f16346bb42c18b16361215fc2bf058208bc6b342c18b1a35d215fc58b1b050abe15782bf045e359215fc58d1ae50abe2c58d80854f0a9c157822f1ac50abe2c68d70854f162c6bf422b84560a9c2cb8d2e854f163c69e429185960a442cb8d2c8523163c69d4269859209a42cb8d2a84d3163c69c425b858e096c2cb8d2884b7163c69b425784ae0b040408c3d055d095e0f78c68843b087415f82a7052230ea10ec1ef18cd084e13485650426096c10e82570b21149e46185b50d0216a2292c6d90dba1b7c36d85250ece072c25f87f10a36149a28cc2f9093a07142628518815f074c07d80c5015d15666ff8e0109aa))) (q (ReplayFast.packedGroup 6 0x22cc545c73b12092a26101827b0e692a1601e81c69507294c7384a8187e604aa53fc49f0aed1e0e07d878294fb28544f04a7b85a62aec1684487823200842434a79920e2bd44804a7780060bb40e34a758006072a539c76f0bd929c64f789e094df25d44b14a6992da26b24d9c1c50dc626ca05bc0b713de1a8208bc5bf022d03be05e80ef0bc9299e2c98db882b7223c44b8a5d04f20c120a9cc971932054c0ad81c6893f15f424f4a658ae62b9c2bb4a63899215ca2fec5330aa112b629d85fd098a12b2155ca5d05562b041564a6183ae072a500c6e30e8527de446889514d91d6e52e89f10eb519263ae8a1f0bd9167e2cf86488af727dc500821310ee0bd42bd457193ee280417a821310ee15c473f46e993ee1ba2163ca0113ee0b1a2b2c59f0ac919162cf864494b70bd450089f7042621dc2b88e8483b327dc0ec465185ea19422c5c8770b1508be17a8877042608bc6d242af90ee0aba15fc877057d1a5643b869483df084c17a81ee81030bd404042c5842621dc17a82c51bdd096e17a88770426096a30fc21305ea21dc30f461785ea084c30b447185ea084c23842a784260bd443b82a71b95162610982f50b110aee17a821305750a9617a821305490a1e17a8213050d025e17a8213012d11be17a821308de337a330c00b0cc1196600586588df3167c37c44058b3e1012326c59f0c9916462cf85908c8f167c32346ed94021bb2375ca010dd50b264fb82c8859727dc71382ca94ab280472f4a5394023982277c89509dd294606485e4949f06ec12782090599293638688a88043044c010811881fb03e407e81ba949729740fa830b04f20ab2524ca9b0361291e29786090421291652e81c5147a1d3424b4a3f8a5e18243c344ab894e12ac52b83c9147d290e4b2896b14d929060e5873b0ece240a51fc0f3022522a639386070e0d17a63b688a88bcf17a458485e6947b207c41081c492330fac063812a872f284c4f6891885df297413c832b072d0b9e264899b0fd908ce17382ef14d508b61168233037528e650985d30da51e0651d87808b0b30542c28c12946f14cc5eb48d194ba375c20088d0946722cc39d88e4945f03fc516c1c1036128ae52b84a714531c5c2d24a2784260bd415284770576176c6424a2594b20704511c0cb02651b363668b030d951a264c688fd0eda288a0ffc7250d1207fa511ca1f1443086c4ab4a1f8f1e1e4c0e24a0d8dba142c3674a0588da119426946578f22257212bc31d04f20b3210ac96d12c1002e17a865704ae320c50182150015095e12b800a940722fc6374a019caa234c72b42f5986a16fc61b4213842612dc17a49f79c56225c7144215842a02024f4c0f313cb0fa41df49e38bb631c24efc08714bd1cde09c8736938b200441c49c3942623144f047478e8e1d8c2f6491f923e24124dbc5bb13671d3c46f49b1841a0c7416b49af838a11f42e8832c935b072c3bc875503161f324d5ca1510e926a628285030565269e50a844905ad26962bf84b10fd6268e571854e9067142c41949a18b02160c536499d8afa142c2bc475b94ba1d6c281849688a72b9422949958a0a140c1cb4991831205fc2f4498992862b8c3af4985839612fc25d497f94b2265c264820f09b925ce2be850b0ae921c618e88a505f621c43bd496987d60efa47bc8c5142626342e588f712090eb628883ac92bf171c4b688031239252e38b84b506c1252618e899710d51d7e36d875e92871b6c2dd86a686f325d41bc493f8ee224221afca5712fa16f41af493d8e26155249dc7130e320d8a42ec8c5038a171447e893f10b924ce0f689249263265c26487ec925f1f1c0bf87c4925729640208a5907f2032c07e812a8b83071410785c110b90476350811d0d49249610281e2902b038440a43818a2a0e021b4c36914b1247e0b988fc883310ac20c841680630c74018484f85f6213c0e5491d85f6072c3aa87cc923322cc4ec491594261e2a47dc43d082d23de09486d280132834004464f8c9e072a1c7ce9b1d3a0e3c478ce791d0523be119822d11251d263a485ec91db144410748eb8a160e0246ece831d2d235e64b814f193123562ed8c850b0d109e21381de91a3377c466cdf31c11117e3518aef0d49087617d852908bd07fe28886ca812f07fc04b821c918f325c3348c98918714440e242558b6e1c5c12a48bf992e050464c48af9bfe0bcc7004835900220d242ec22310b917be52c85c9120a049c2f740d594ba035428084e8915b0a8c161487394b2099c2e988729157325c3328c988b570be42d5448d9bfe123470040d581b203542f34009932600222e3c8b90eb225b440c41e18b8e0782454c74d0bd9229e11d82350375224e0af81610375221e3f88b0f0fe521f625f87f087b725d41ed4879992e197464c48779a9a1d746a745ab8b5616a2193ca150a2a0c9c08586d090eb276c59589d890e7027c2f74871914a12fc189486f8a2e0b3242dc6d910b521ae45284c90fe11e2e36d878a90cf1d6410048658b520712431c11f0d4d21860e483f7042d21760e285ad0b511d960e582970eca218242dc6df14d9215e6fb8e0c840f081c0f1485385f6072c3b287f6909f1d543e4484d8b6a0712052c5a5014a177a425c5d90d9521263b8898d0fed087e10f81c6908f1b740e548458dba14aa41fc23b046a09fa41ec66f0bc1) (q (ReplayFast.packedGroup 6 0x240a12dcb87167228dc12d862115520a9a5cac08714bd2e4e2da8adc89bb132406684dc8bab10ec38a44b9918a1752252c4b90949186630c82688bbb23142ee4b258b7e179a4eaca57016a0f54089474193b62c944ea43298e4a19c43a040bd8652085a058c0bd01621792554caa91b352e467708a1d1dc519665c38cb90cb116566718594971f1fec40082fb171b13f41b5c36b1715051651d88c513b9050e0a1814501090cee21089fd06762ca44ed4b8b8aa22b6c2aa48638252218a075c60b01d629621b5c6a106d61a925c4c0b50e612e1e6568679195d2e160438a5e97072a0c74343fb92ea0fea5c0c6070ba91e1648788e681ef03dc3c24b7f8c36162a5bec6270c612dee3b387f2951f0b5454782d6831b05bc0c58a7882e305c40c68a7896f3225c18242a5946e2ffc2c282a4850f28dc1434b7794aa369a5baca5d111e140c26f4b738f2e1e640e24b71837601b41664b6f92da239a150c2a105ad2db652f846116610a1e2c2828696d7263c458895c96d3297c54d83048e531ca41c24b138f421e8c2a645a98c1a16a255ac90316262412184c30915692986176888314c121be1348cf31a0d05265a2882d029221ba560c2cd15820b3a5b3c8d1156d2d962e98908965b1684596402b855a00ac15a4b6194ba140c5b040c98192184a134ca5304d1162e529858a8523294c148468794a61a1a115ca530455096e529825a8c3f294c30f42a794a60a9a5b1ca13160d2d8652e89f1092d298653081c6808f23144c68960807f011c01f811896bf28c451a89a08adf140c576441f811614cc2b741df883e077a5aec72b0ba6142c3664b5b8ee6080c1734b598b9a149a54fc997153d2d5e29d87750252072a013c0cb0721008e01180270599130e26584c3025500a616b80290599112621d844913b92d5612781bb0e061ce25a9ca130ba2247a5a8c88f096a15325a7c5310e1a1c1a5a6c8bd15912c862ce8cf6901f130c29b474b992e19bc64c45df9b5e203c6d840a5814a1d2c2ef456f8e5615ba47fc8fd164223fa5a5c72b0ba61b5a5a4c48f1d2d27ce38d89f2968f1c6c39781b0968b1a0434281c4968717442d44b418cee270a4eac29313a92cfe52c81c101fe0d5a59eca0716771b7c3674a539a2a1c6c689408194a602045578c8c810302046524aaf992e32646428aaf19052ce66e382931b8921964f786a08a6f14dc3c346e38dc62192470c67f13e2140c2df870d0d4107ee0fd81e28a77238458588e48a7314e429d81c4966f04fc09d8a6a966b27c433b845e95db27c438b868115d92cce13f8ac30bc92cc652f8279063a2a52597cc710b1a295c6508ca3117e320c2c34a9594be089c54a4b2d823a072a591c3c507b92c6650986770f16211c3694b1594b2083c245426794b213241334b0f8dba1b6c4384b0d8e5e0704368473f94761c94298873e961328ec10d87250a621c1a2ccce091c1616646f58626960f174c4c788fc95df1c842c0857885270a4c52f449380d6124a55ac31114d52a5618583048ea328f43a8426794b21cac133438189fe15f42a9434386860d14566414d913e0e020a2c145029a0caa249c2f9092527ce54a81b08d0727cc23a46678d06199c6748ceb19c22ad46694add93de237a56ac9ef0f79034e2a780d30a991bb60078015049e080c18e82cc8dd72ffc51b8096815302a405085768dd31ba437642cb85961bb2157c2cb0dd509a613482ae94a7020465346ed94a61bb2160ca531ce507660ec8e051c3d0afe15f887705823662569c2bf1b29295615f8d9283b3076452a42c99c460b22566c08d15992b2e03b8aca899f133c56a401380262b4a2f6c7630bd91d460388750940301c45004379931e23141bc4a4d847a06ec19c8a88947f14c45264933846a0a0449949af911e2bba077c0b101dd1cde39b8a568bd31e3c2f4491981f62462026c04d00960a7c16b486b863a21aa3d2c3c70f49190e411864293230ccc1048734846f08dc56e489d8f3228fa3c1c073135d179e1a2878288a7179c52e4009913a00220bfc17f14ba062422989908a430ccc14682090a411636328858c960b09e44d8449187ae12443898550960725d44974afd8eb225b43e24afb8116297a57cc34315eb0d140dd4aef8a062bba579c4b10f952bbe3ac89fb10812bb62d886a095cb140c56fc7170ad92b761a1892495b338841644ad78992122a56ac1c5041e17343398ac895a71ca44924ad1903627c4567c67713552b3604781ba95971cec2dd88e0959316d42d44a05918a281251fc4c3147d291e2618a4691f7058c47d4a7d8cee29f2563c9af03892b0e19e833f03752afe38a871f067a06ea34fc69f0d4126be03780670ce626ba3edc7590fb52af637486ea95770a9415d8477117e320a55cce09156f295470e81d89243248474846538aa22b642a9464f8ca6193a556c7250e0d1d2e09381ca8bdb1d143a585ec8ea3133c3a885ec955336bc55f8db08c6318c41634aa794d60f9409f812e8fe313243f84a8194b203fc540446788ce297a552c60d1192255a551c6d115e61b3a128c98d04a12a8607680f103752a7e10789568d3f2c0c34f4a9d99a6167466e8cf29453295c25a8a289533023438145698ad229622f8ca590b92266c2d18afd0be1166e38b859a952727bc519459599f216546698cdc952309f421f8494951b) (ReplayFast.packedGroup 6 0x13143c3453594b219742f8417382e6285a275c07d00f6127c2bc8ae112e5131e574857889571cec48384350ece172c0e54419911e22c44b687590fd6237c3d586970f690fa624f8550858b286c12841f9893a131a02fc05f14bd042e41b84b10a69017e1d883b5131a14cc04389f10a0610641498821103e156c462805f12a228d44de89cb021607e446285d483f307e42df80b5159a1a8c0f187730416285c0cd83e883f3067c4e589bd12a628c451a8951118a207c41082930a0627c4047853307620eac1da83b7131a0b1451e81d3160e2b3452c81e30ee607e410588fd142e21740ca80db09d61a84351873700421c4c0cd81c70ac629b2085c4190ab6017c4e589bd146228d44a888c50526140c4f8861f011614cc1d883b5076e0ecc4c684ab0b1616fc05a8acd0d421a8c0f1871b0e261dcc10581b1142e042c0ca819b0e5e29b428d818f0efd162e25584190ab6017c4e589bd12a62544462881f10420a4c28180870a660ec41d583b5076e26344478abb147a074c56681e30ee6082c50b885d03160bec24f87b50e36084a2b1c1d50a35156e20c881f1042023c046853307620fac5aa8a5903a6083c51e849d157513ae576851880bf231402f867709a6284a255c41905260ec41d583b507660c942a38a59159a074c44e8a3c883327c402f830887d3140c44789a512761fec1b543098cee284c43a42f5911e2912162c4c509560842109c6530aa606f625b811280bf017c52f41498ba2038427a81c5093e04462628a6480bf017c20a811080bf0a3c0de88c5131a14cc043888f134a0524509805f0ba61cac48f8b1880bf187c67f808b0dd619440408659175226341d983b7076206f465f8ccb0cce08ac29980870fae2cbc5d3858517fe2fac63882c7199216546858291057e052454e8d0704d22b4c2ce8cd30c2a186c2c58d911b521a642ad8ba50d7a284c33b850313e2223c4d2841914b232141f988bf1b3608bc17a85930f2236e43108bab1bc237946fc86c907d2206c70a8deb1be6190456c82cb00be06dc0d8872f102a11343c6841c80bf38541f98d9b07660edc30f8b39117e0fc41ef85851cf233fc1da830914d6361c18b82c5060a382c183805f156e37546ff82c10ae2084c7438e6f0dee0e3c43b8591080a0e2c45683d90b4e123c2b243e98f22284c33b850313e214cc46283b1076a26344e186750bd2254c55d81c513ea074c3b983e8883b158c0e54149931a0ecc1db83b50762187c0de88c50a0627c44478533010e269420c843f03662a4420b841d0292021c29983b1076a0edc1d9898d07e628bc5c4871b159a1e440f186770ee604745c78a168293296444e868116920a241b5871b03621cbc275898d037a14cc043888f13e2140c52c889d0d020ed41d888c516922d841448149118a254449b8b130f461e7c4f087190aa611cc24f89170cb505263a68453087e0edc1d989c1142227fc5058149111e2c8c1f7854714d62b3417481d314f62e1c5224149899224ec4358a170ee623e40a48b1489d72c1c4f08a4512a613ac2f781ca970f145c2fc465b8cb617aa5a4c9c7160e28f2340c6810d0a2912184c61f076a0edc1d98b3906112c1e0e985cf160e2b32184c3df07e20c222eac3b107560ed41d9898d064a296444e81c503a6173c566820711f90fa60f18acc837b06f433c816b082a140c1f441bd851e0fac52c889d011e023444783b1076627c428185d516aa074c5228a3d0ce906ce0d981bd0361281e5c8862093eb2e6c0e245618b7e0462088c50302c605ac33c888f07620eac1da83b7131a14cc0cf808701162b343eb81e30a8e1dcc088879103f2285c29481f1140e15842df86a313ea24ec3968b488ac3285c08c81130e4612dc0ea855305f615843c54b498f16087250bc7f315c21fda503ca17140e24ea1f4c3eb07d2022c0888acc967306cc0df81b0960f23f43b981e2957713143c346758cea0eb2404c8090395294e2008dd4936b1dcc4818af704151ae635c86b311f91ce61c583d9115904461da83b103c61dcc299898d14b21cac264899d0e72099c2e98955129a168c3f98b071206062c4da8110898f131c3c34a378516151a43bce791d062d22325c64b07b1187e29e88e103421c341d58a5f076e021c289c5030fae2e84089402383c6008c0dd42f5970e28dc5f58bff0b0a187a163cb87146e2aea109cb39146e2e1c52982c710ee084c17a85131c31289e5c38a37144d15ee5c38a371672294c2bd4571967228dc5c38a530ae1296e59c8b87146e294c52d462196721882117cb87146e294c11746bd96721af21f6cb3907d907be51b81ee858b2ce451b8b8714a60b125c8ca37170e187a30bca37170e185a238ca37170e11c22c4ca370b110aee51b8b870575025e51b809688ef2e1c23b446f970e28dc2374661970e1982005cb87001632ec668438b97220e2a1eccb9107b12eae59c8dce97532e1c65c4ba7970e32da5d2cb391ba10c2652f830914d60c5c1824ba38436258a5d0c88f096e15323efc88f0fbd158e3b3877b15c21fca2b0c5610ac61fb25cfc725093e2e7622a8574973711f42e888fc97330bec4434b97913e13143f6480789621382271c5250ece2b8444d87f3100e216a1b1c771120d0c56271831506c52a5e54b8304956b17244888ab4908f1b6c42342a7816a1792085c10b0252)))) (q (q (ReplayFast.packedGroup 6 0x9da339c6e108bd16b636d86730b5a1a8a5ebc2fb17ad2f96299871b17151e4e3c787931481114644f84508c3318642ce483785f61072280c501106d2f8e0458a5e97c30bec3bd84bf06252f7e24f8b8a92f325e448588e697bb04440e24bdb8e1215425eccad31b4d2f5e26087f2922f126c48b47458e761d14482484189fe21a44204ba98a2e0b52520c1c50e8a16d446f43638ba6247a161ca1106c50a8e15182c28ad715ac5204ba7959a297a54eca9d04d12e9625481c4969f025c2c34b339b4e2b2e6de880e95770a0c256c30b09590a6614c8acc945b039c5164a978ce22d3a50ccd87132128066fc8e0c8537286414d49918b1e164c5cd49139d1e244c7484925853224923a8c01500222cca394c16b00221ca233dc06b00e61d4232dc70f0cb5056e0ad8a5e8b53232433d85a88d0f1e4c2978aba8bdb01ac03885ec857f1a1c15f422b84560afa34ac6870d290e2e115869485730e2c15c42a387160a8a35ecba50d7924ce5d28de4901f2e946f1408181022ea2148cd0d052115866518ba688bf117c2b045c1968a17022f7c5ef14b91bde4c686f68c0b1814407449380ca124a48cc07b1595004e00780128c9301c40398648916f01ac5004777865e03a41e4896884871e54121433f867e1dda29cc8b70a710ede33983b68ceb13dc33a43ab87562972256ca9714bd0cce1998932868b1e4c25640ef868a03ba468c91914b109ee13d8990808b132c02245998b3223420fbc8131022216a0f1c1f703c50b162e882c4814f029c0714bd59116290a5e9c96d0eb2237a5e8c5d10ce61b3a3efc7710fbd2f3e286852a919b173c29344c7893e131c25d447788ee165a364ce970c8b191c32286c88d9b286c28a872b0ba61b32164c8cd05912cbe5978ba6979b16fc351473d8b3a33ca340c2890d02047439e4bcb94b2321445f825a92e328c44b8871909dd221624f84f50aa5156e288855a862b221418a43a58e560e925e4c4bd0af12f1e45c8214978b0c5c5354b8981ca2e223e5c7530ff61f2a357c8470d5e1ab448f4315862a24ec352411f889a1e2c0e540e193e20384482811f025213a25e1cae701112f0650681ca977f26845c54bbd92da2daa08dc115023616fc46f41738ece05cc483497f8e3617f23bbc0e512fd13963bb84e49483020c03c807d14812eee1608e869773216c44d85249013022c52f45398ce614e22efcdaf1b62177c40442e78eda0b9a5dbc4bf14c92ed624f83c08147028c2a64bab8ee62b02533ca6717550bc66d18b9a85d337fc70082e905e229aa5d9c279010a0b5a0b9c18b02e52ec6685829088ab196424f8454975f32845d34b7181da0322127c24f16e12eb630d8630973736e45d5424d849a1cea5c8ca5f051e00c60188a5e8217223c0854b0192ba2c044b04b8792da22c45198b0112b9270e3c889c296ab172c48885bb0db6178a5a6c47719912d2638d850506c12c8e23b8614963309e419584d6911337fc70088af111113ae28584ea8b4f19141ecc5a707b1096612c8d8694c336446d14889911229821a7ca59041e0d3a58ac27916d12c4e28b8578960f36e45d58dde95db1bb456645ef93da17ba574c3cb13c12b263ac8b6e94ef37cc55c44d785ae0b4c0fe84d684d3341c1344a6f88ee332466e4a5384060b32522cbeb17fe161430b4a378406078a289c70d0a2528ce4588214941722c427649ff8ee60b32085c2fb021527d625887c6938722c44e1898d160208524e1c98d09d926d674789131d2116666f08df30b32294c70445398ba22b22108c539038a131410846f7918a28ec37b45618d4a1a8c38d85608def17fc37b45a98b5a17142d4497f82ce2e2226dc4db0629245e51b81ba91f327c45a048ad8eb225b44fd88de8c432e4412d862104e6361a432c5b516e5187630e862090bb1db450b483790d2114a3efc49d172d1e7e67486e119d5017e299805e8e7b1cf40e547498ece1fba2b8c57107b215942d3473f942627d239cc7630e91017e52f805f14ae021c3eb45f98bf2071237bc79114dd196e345873e8bf3073c28c44198be210622e6c5bd0d3d017e02f8a5e8ad72bdc32d455b914a296410784c90e560e9426c850b093a25fa20cc65b0cb1028e0518550876f180c2e68b4c87670bec3e74321914a0c8432c43ab8a061f7a091c5d90b7e179202fc41900be0a4c147839680bf017c20c8a59117227ec4c68a130dee099a02fc419117214cc1d883ab076a0edc1d9898d12d2022c046808f0f3e017c38d87130e32048c509856b037609fc0e9839709a628f44a889530ab515ae28189fb0ebe22e4509865b093e00040f18773136a23f43c68a650cb205242b585f882472b944fd8503145e06c4397812314261d7c22681190cb612ac2df849f0cb212fc27485790f1a1ce202fc08700be27ec2818533171615fc2be87e88f3f0eac1db80870a06106429981a10e1a21942df85128f1b228c44d83d68e731acc48246f792a618243018a3d13c11bae2c885650d9310142d3873885db22bc0e38dff05da380234bc96d0f22258a14dc8a10535197644782fb10cd196e03c807d095519664b989848ca701e44c2461f83aa1c8a30dcdff1c0222bc53b848c8be301dc03d84aa875b13e41d645ef8eb2125a20cc08700be27b429985030831175638d81b08b1701dc03d85bb1465158e3ab87848ab7) (q (ReplayFast.packedGroup 6 0x4bc51284cb0d9e1fb42d08a8480c322947518a5f07d6022c28a809101fe018452f8ea307d60d0c08184690b6a14da030c49f0aea15dc2658b3f0c761b3c25f884680132da41868897060e0c2c004851503a62b347518343012203fc1f5822306fe018475184690eee0fac081897704460dfc2e186e30b5e0d444aa89470252050436d85e2825303fc1f5812f144a132c367812911c61d7411b889f0fd90186030889703f616d439181d51d460fac08184690a6e1e62030ca2500c23a8c185889706860fac08189770116024407f889f0fbe15f43bf89450aed018658688d68013295c17c822114ae12d40fd8ea307d6040c4bb851501fe0cb421485d90d5a0dc409b814d14ae12d44bb83710e3a036c75180ff00c2071c0a581c914d607740048432829b04c4265814c865b295c0fd8ea301fe0fac58689db038e0cb2110c5c30b55071e52b84b51d460fac2ec80db003e08843378147038e07540e58791125d276e51288d791ae1b3a4a2c72f099604ba3efc2fb0f2227d44184799934a072a2f1c5e31221168603d807702522d5c47189fd0eba00aa0fdc1e703f514de4bb8ea30a6e168417c8a568bcf2b6c3e4414b8276052c11045a1945214de3bb875515b9025652f808b0129130e27e85a0875f1e6410d853684eb27dc3e3409594be3a8c04a879504722e5c4a38686812b297c75180991036297458f82931046025475183af128e1a1a04acb69112e0c2c3cc8a7f0f32297c75184a90686227452c83eb020625dc3e2875d01fe019c27a8237159a031c04a889d14b2031c75180ff07d61e640e7872f0fbe04cc3c38493129a254c52b81091289025613a84cb012a130c09881a30bce16fc0848a2a84eb2b347518343113a29641f5810312ee12a43cc806709ea073c2348787092609d44a6895314ae276c0e08677064d29fe5cb89470d0d276e52c80c701fe0fac0998109128b1ca42ab47df89961cbc4688acc875f0ebc18e8a5e875f1e745cb4357931a1f7a04ccea3118a0d5c0338823104a251440d8a5d163e0a4c4ed8939128e025404c8093120e0ebc5558a5f08d2232453f831d152929fe28a8aef047211a413a872d182e2de44468895114a11fc53f4c17810e24bc24f888515c6153a555c89f06b909d6263827516f224ba4edc68706ad0d4639781c106a10d5e46282c506dd061e1ab81870f99256e4fa81ca928b3a8c3cc89450e7d120e2418133007a276a00fc133003e04aa3edc7db12b504b631d8aab025930562de89ef0ee92b7e159850515bd304e4f789d8982319fc2de870b15a9303e2de89ef11c9003e00a800f051610fc16640e381c615542a78505112e0ab2464c08b14bd13464b684d0884723244c7842294e71d3c53942d18ee61dc41684c0d88c2297a2b2c6330ac909a62378268964f1dcc39a4b219c162ada538c67f14e1193e069864e83ff17640ff49598b7a2b72431c85b13d11dae3b9876b158120463de886303951f6e593895886af05bc0c58900844b0d5c408822483ef1a940fb8b2c8a8f0d2c2a341b58e3606d42a6473d94b2039c3ed45cd998e338c59042a18e2e173214ec29d0541084624e821088df0a1c3288c8d175e3324237873c86b725dc1ad4623896a25f43114841911e2102579c80115e5302e3b98bb28c3311c430c46e58dca195230ecd870c39235e2ec81328a131424135439f8eda1d0a0a9cc971932054c52b85db14b2235c1cf4bf785f2258a213c5070aed0b4e16988a50fd90f4e1e9842697471e444bb83c9008d1b5e509850b0dad2bd64f786a293d312845d14813879227a2018c0310472297a1abc85b10260892018caf514760d5c29e80310fad152e44784b50a9517ce39385f296870c3c5a14af595ea14c43eb4323864610e422e44338f2210ca31dc72f0c7500c65fb803097e70a345f94af594be11845c849db817e071a46fc23715e91f6e59b81328ea30734604457390b61b4a221c88f0fb50e8605288e486af19fc4f889da849b15cc066824c820703fc1d04041820606ec0208356874311a41df439f828e071a027c04f15e90e664b788b911bd09be1d0839f14d502ee22181cd073102ce05980bb0ea109b60e3826f007a09b25d1c47514d9040e0818ba28c77176431d812a92071f9c3f18902924324847474437886e29aa126c90b121a0932604c437017929064fd8a40980f0f3c19248d58b1a2ebc46a8560974703ec0dd4031852600c2594c79112da22c45d145e9919617a24edc9db1652275a148ccf305212bde36e851e9207241c57b89029667295459946e38b8616bc3714b0192da1e445804c05916215aa601c4b10afe153a600c5150da1112e2258a3c97fb1a2c509814497f727444e6895696372c6c5ba4bd39b7a1af25e3c9cd178d291652289608b8f1e445e343b39172207c58e85c717a61d6444780dd147a13d4049838107652fe629984ea92c316745bf46178c2e16745bf47c18f8225825fbc46914bd2fd63ac87c497df1d643e74bed918a2fba439ca590ba621cc3658bed0da52fce11a8a3691db1cac2e9816511d92fc60438a5e91db23b4365461d9b36164c30e4bef942629642e98387147221cc5f6c0cf0dc12fa64708112871b223c254838c97cf1d9c4844a05942628125b0c7910215249611a89248dc3241448f880b03951b564478b608573142c36a42778572) (ReplayFast.packedGroup 6 0x26344ed402b8cfe297419d81f303a611cc0158513038a19d2239c6f70a9d098e02388c50e86259c2d7402f8472229c131826511ae074c46286f70c0e295c52c802f025607fc50983850bb21a22155c0b314be0bfc181867f14ba0cec0f981ad0356068428284f7132a11cc15582e103a6144c0e283450a9f295c5d180b5090e0a9a289c8cb0eda1922239ca5f0166023438189c2875f02343ca8acd0e060004467421f89fa2e2a105c97d0b7a28a20c3c42105ed02ce33f81870a9e087c3c88a5f0a2629740d681ab0a7a09e405983af0c0e1bec2ff8a5914ae07fc56687350ee6263422d8a170ff61ffc462874309ee2e2c4d0849f08e6246c10543af918a061c2a7821f0166297c2898a5d04f21e4451d81ad035614f42d483af14fd16a656687350ee626344b18a170f661ebc38684f70a990ebe0ff82a714b217643938924843f183c34340b3830e153c1d78a5f011a023c3c88a3b0a2629740d681ab0a7a02cc1d78a5f147606b40d5821f0dfe17fc306821b14ae00045668b89016a0a9c50983850bb21a2436586d3128e16a210fca3b0a7a1c3449140b394b21c9c30380b30f02132410f8a5712f624f22d4c76d0d71087e1d78a5f04f21e4451d80010e6a07143b9898d142e258c38685a9043d07fe1538b89142607fa2a7c08714bd06f6210827d1441061e52f85130a9e284c04c8a59035606b453f80b5070a2314386853d0dc2021c5c584f7171211bc32d8725054e17640e98b7309fa1c3c33f81af11c21e2c0de8c0307aa072c0c38763120129fe52b865a8e1f1c34370897712ea06f452f454f8e1e29720dec08714ae144c52e81af035a14f40d08a2b11c22b342a780b50379288621f84168e1f28ac56646e194760d243038a590e021bfc52f870f0afa160c2bf851314ba06b40d58a2b159a2e2405a82a71442176450988c50dc21b4c4c589810e86216a539c1f50a7d28ae0f68bf291c30c740ad41f394ba09e40f9470f94ae196a2d2c4b50b49144e5ca81ad0a7a068438788e114762e8c28948698afa21a45e74a21870a2882387cb9514ae1c3c29e850316a1289e18e8304944712a457e4a2181322962492c4c91249187e07981b10e3617f628185fc823712c425b81cb0c3e046a4fcc773041a2d8a4f5cb0b0f8d0ef626583bc8faf111c527471594b21ccc09a42f788760bda221c7910885152e141871487df021c04887d686bf1f5c38b850315d6152a191ca57096a0d7a0e1c1c307de0c8a219c8170cc610ca4edc44d0f16087420e413594b204cc543813492471a2c55648819172276a23ac9fb0dbe2204491847493bf27c428186a48743295c2de896f05860be41d044ef89fa13ba4bdc5d9124913be0f884db13f225ec27749db93de151a4ebc241047e275c38149839306264c42d49d7818e24f24ccc2310205261e4be895892e30f7c1f88a6a928b2004189493d83760ce4153492594b2265c245440793fa101c4ee48ed852609e41cb8a5c90fb200443e42c38b7a25bc3ba4229931a0b0a052cc110b7a02946074031806208a452b48df89fa24f246bc8c5131a255a46ac06b00ca233e462898d1441230617d873b0b96242245acab708023822457c5e709fa0bea409c8b90aad0ebe4678223098a0eba127c447049d116e4cc8246886f116c21b480789ee2e2a123c8a3048d1f3652c83eb1445179e2f387cc89e71dcc3b88a8e886f0c7c10b442b885610da26bc43f09ad09ae279850704d51e660748968858f289c1638a568eff303424a43b38f220eca0fcc06503f1120e2418a588083010452c476b95fe23b2237c68b1611084610d8210838f08e40e342bb857611ba372c067168509a615d8268883f01dc5eb40998cfe107a039c07301310d5e0328356875f01941d7435b87920d6a0dcc1b90dc90e7e45a839e8be722d453940b38a6217ca006c00d016508a61148c068a03140452e46d58daa29721a4c725152d059e1a4816714a1151e4ee8b1f13ad0a5614a85468bd3207c2f4474393d625c214dc72d05350d1e1a389248e53003439441fb83f637fa38ec8d5165d1bae0b181b28dcf2f145d946e394be11841188aba8d5b16045ed466f93021b9a109c5510e36084a31dc98d0d2d178e4c68b288b870cac54745b191821dac3a145af89422ba22d5cb45105a13dc2af8b8a8b4325d42fb83948a1322e426844f189e2142229bc8b313de1eaa091c8e502462412219c9870bd5013e02788de8853081c211441f947628fa1b8c3370fc90d4619c87e48133295c17c897501310cb65718af4860f200427042fd93de2b5440882fb100d08861868307166d087e3d982fb0f5e034a0fdce01115e087a0eec49f039614342bb41d79d321baa0e3c469068627920b7c67f13de27720b4c0ff08d20d0c4b4414d93de26220a5c1c516e613d4254892f093e153a097c03d025d002642a8008826f05a40b787c882532a64046808f159a0ce439a40998b6228a2004c00914b2107c52f4095865e11a411c881280c3265c5cc400994be3a8c004809506de074c54c4009904a025441184cf103629741498a5f1d46277c04a836f03a62094111882306fe026458f808b06862b340048a5d1d46297c1a181d3159a07ec1f5810312ee145407f822306fe11a445282fd00c2075c2e183510b56295c3bb86e30b5e25544a3812902821c8c2d085e28253))) (q (ReplayFast.packedGroup 6 0x15da194c75d040d0bfe34783ac851b223c579426d921617aa131c97d109d097e17d8313133613043bd4247846211841df4221914a2da2100c23f04f5032644980c9037507fe4d18552838f160438985fc835f0a8c2358276835b37fc43f8e00834f1c5c28e41a58f2a13420c7ca5d031e017a03fc07f0e2e31c203fc71d012e2ffc1438beb00fe297a0d0ca151801063e3ae849682df296464185db0ca504ae2e68bb08213296407383ee815b25b43a78478814b1e5c2f940598c9e1332018c583113615da00fc099035e069417f8a5900b2297c0438031002a007c13c88b1035a06ac0d0853d014a02b43078725142628ec4b6814d13de20cc10881ff0f2a08e402340ad84f210fc2398416814b295c2ff80a480b327bc5fe4057934a0cea018c3450fc229740d78015003e27b452c8a5f1162021c1a2853d12da1d64564856312f2243401686fb0dfa1c4438489630fb6069c0188a6d031e179a02ac3fd1811014e1f78a588087080c02b8a8e803f26344698015068a22940d7853d14be021c00f80ad00aa25b40ad8c030675007e1d8801f011a297a00fc96d003e06b40d2816f0086007412f803b025618f452f4043803e014c0e3801f03fa28ec33f88d3002a06b40d281af0a7a00ec021803b03a6234c5b9805914b204d44f7858b0cb2234c08441c7959a297a0b7c8d3002a14f452e89ed0ac6297c043870d0059010e00a81ad034a14f44f7858b0cb2026452c812b0996010c3928511093e15e2084ca130aae0ca42e18a570e46075452f8b9103fd0166303898f12c5013e2548884806b1d543c2401f9476007c50e88d3081a05ba00fca5f0e1a28ec1a288a505fe06b40d081a5035e14f40278059111e25944b5808711a6007c1a2853d0fc61f9c3f08247113619ec01a86ad09f211ba02cc01513da021c469853d0ac600b2027ca5d04f22b0416b85170c1e1c9432d88a914ae1c542ec818506b100d61eb8484805b223c3ac877d180620640e5401f9476007c4598099068a1f9c3f08a5f159a2c0452c83f9035a06ac0d281af04720d0c0e382630bfe042452b401f868a229452f82ff051a0004047808d041a0164469804f06ea0dec1bb86ed05ae145c00f87e10059007e1a281ad034a14f400f85e5065626343f0803511aa2974552820080b3297c1a288a5035e08d417f828d060a225c0d681a517e622cc344809900b212dc1c1842f088227b409a8a5d0cb6088452b420189f6071202cc3f90eba0834452802900b2179413687d904011a2604c8a588cab1a643548aa91b4d161e0dd828b14a5099e4cd826689030a1c2c341b98ffe1ff40dc84810ca9199636d85290cc919a617d866593ea247232cc755121e00fa02ecaf3100212c44f5405980b2017416b4653991a2eba324c1631459116622c875081af033c06b83c0820b041409384348c7b08e451d88c51701183e33c868b03610d7626488a3133e0d72306c4b5160518166708cf685e3366c2c982f08bcb15a452b865a8b9722c44c789048043265c010431b86360b6c54745c3852609f43a045af84f2170a1a2c3450116297a01aca3b0e021a4c3488034868b297c29e8015010e25b44598345162228ec34b86ff0676169603a85a48213042452c45a9947a375a2d2c0770ca50aae24f82aa8a9f08e447045359426155a289c98f16c913fe4f68ac8896f1a2c22443a9922217241d44345868a297a052c9ef14ae25bc161870b0149122e458873b03961d545b7447393fa10fc4b680990422162c1f7849f00660aac53a4345868a11cc11c89c288e70d1429e808701161c944b98015035e23844f789a50fd10fbe05f813902690d164c6853d14be022c45c8725068a25cc2e583af8f222f821a2ca130e4a0c0c4844109818e0422181c90f0605042609981090bc90cee29b857d05550c0e4888658831b12fc4a241718ed205c40c6800485ff28ec45882ff104a208c2f142ff942229c2155c70d043d062e0c585e684c7258c4bb89e483cf079c52c41ff83960c740ff42458b4a295a121c0a10fed084603e80790fd107fe5bc89a483e7296406381e787f204aa0f1ca57096a1782090c1e703c504660a0866914ad045626585d90c7a2a02089c89f109102ce27f8868815b1bec37e85b880ab1e545c340498bb204d2022cb730a1100fe4738af111c500de4c78ab4806b127446b401594be023c00a808d131a28ec19c85c680670c7458c401d80aa00740dd402f9302241a015ca5707aa00ac52b402d8c0e263c4ab402b8e6e1ccc195802d0229005651d801480432b5c52c40158dee297c22d802b010e023405987950a7a295c00a85bf016a1c0c1d7870d0cfe1d0c02380ad12ce2e2c35089e7134100560d68a57174626340d281ab0166297c046808b005e00ac04382ff003a14f40d08113004204641258033006e012402281f3049600cc01a8245096e295c3ca81d3002a0a9c12185d9007e07fc39386050992048451e848b0a6a168c17786fb0cca14145c5857d106d07fe15385d903a629644688a1303fe059410841f38e06270a017c795005d00ae52f80b3011a1e540d681ab034a00bc52f80870e1a06b429e81a100560fbc2818a5717422e8c5f4402b94be116c043870d01660c0c33f82ff0f2a06b40d5853d03420aac5c5857f0b02160c1318a9900561a1c30283450dfe296452b8b891426) (q (ReplayFast.packedGroup 6 0x13be49d84ee8b331a9435087d51715165e1f580268b1b1d3c32144bb8a6212ea27cc88f0bdd04b63688aa3025a1b3a23dcbff08f613e22b7ce8f124e3a422b2c3cf048d15866f585988a4f2f4c28e848482df0a1c0b78c7081a3320c06844b7959612dc28ecaa91b45146652e850313e212c4254868085eb12a417a44fb84720fcc08143b182c60ec227ccb4d13c60e7a231c463066e0efa122ca5712fa0912276c579100a2ea2143c287175e1584557848089cf21bc2ce41fd97fe16142c44019863a00640fe85ae89431e545b442eb89420f2c4ee42e59646280c1d94033827a04e401941898e460b941758b36830306040c487c886471c5c19144d98a0627ec15044d199ba0a4217ac2f514b9025e04b8baf0ac22abc5a740d181a232342b0816f18e22d3a266c4cd14b90fbe1cf8b4d18e2176c1f78c6e899b1d644fd8b1b0755036e33080da8237046c52b44c18dba19920f7c0d103dd12de6df880e892736fc49944859b7e1af223ccdbd126511d6569865488e72b4c6d4445994aa1952225ca551b5102060408cca883f0204666400b8102002a163c2c70b2d0ece1638614873f0b1c6644287850e16321bac2870ca1025e04b858c86b703a44eb40c9954203221abc37514b10aee15d8618834b08e40d2434987fa11620c3c27d030d0bfe14788ec851b22c431d422b8d1a1b920fcc075083d039607281f884371e5423941eb90420bfa04ec72f0a2e02742bc419380ce0d5a039c06f00e503e63c7839e801b03e4006412b810e297a06ec46d14bd036e333812b045503664cb84ec81671e74059402180422962068c0970ca102ce26284928127334c2ce860480971b74059403187ae1a0a007c821139a003c40f821b0691003e007804b0126140c44787430f220342007c09303a6003c4c68a5f170a2b3429083b2801f2e1400780310122297a018c50313a6271c4e8804b131a038452f846501b22f8c23a809300ce11e44e68821103e0a4c2e8844b0e7e2d4c573872d0e4200c432486b101b900c624f8a0d167a072c25f8577006208843ee8897008e15440c980da81bb1c6c4ef40db8e3229b2007ca5f01222e1428189d3138e27444c680e1009626342818a5f103603645f1809303a6019c4e389d113a62734410881f05261744225873f16a613ac3b981cb130a0c8422a88a3113608845d387dd0a2e225c023800f0146064c369871910b503663ca804b14be024c0e9808d045a140c447874301a3274c58e85b5178e219c351899309b5012e04981d314be2a6414984790126074c23a8a5f13a6121423280e7138e274458e808701222b34025835b01b60374293404b8f320c941df898d00be1d7402584b70e6a07ac3c8828d02e611945ba850306d6038438d81cb0c92034406c8bd0896f017c3ae809313a22e4c49c8538892f2f0c4ed43b393a227344b683b30d2d12160e9834b159911d60498821103e29644cb84c9041e1362049c821093a207c58e89cd13a627444e38a3d01262fc42548743111e13d40ff85030cde262410a8885131611d44d0438d931a28ca0fcc0c70c25024e0498a3d08f2271c4e98b1d1042207c2428a5f03f20d0407981cf08ca1cbc3958a5909ea140c1c6823f04fe06d4524438d92d20f3c4bb838c83f3297c23284c117c6131427a899d03f21ddc44e8a58890b11e40498a3d138e27444e98b1d1042207c149849708f2024c51e81cf14be11944e389d113a62084149831d04722da40468897093612141e7897709522dcc5fa4497892e131407981cf14be263425b872f15ce021c27a85030112133404384650f2a08fc0b9827f093e223c30f44cd97c612740b9849f099a088444b81ff0426128c2df86af0d45133624f84f50aed12de52f84b70462021c343888f095213d41c088f712722d8225bc98d098a2f8c24e88f702e612dc0438a5e896f13d44ce849f0396128c20c8221112e07fa0fcc4f50682119425b83cf0f32296410781f8896f287c25b44c18f2a08c4043888f09521f2c2818815110912de447895e836b223c25481b4890b0c9452c898d0ed61cac4394093947a11e44e389d113a62c74410881f0126297c27a889d0909024e0b18a3d14be119423c89d1139a208440f84f5093a2a7c52c8a2d0a0626345fd8093111e06d2242c08701e6058c0e7846514b20704516871b011a277c24d85030d4216fc0578a99131a12dc52c848512d112de24b8325093a2e2c0b987d4892f0f3c4bb838d8eb20e32242c10d0f9911e652b856f1042207c51e81cf0a32295a238c47112c111ce4c683b5072911be17d895a825b296439785d9025911ae4b68adc854f176415340f781ee24f21ecc56507b110462d581c484cf099c52c440d93de22cc29b81cb16162462121c2430fd90fd6338872508990fbe45f8a588763303454843ad96e620ea1c1cc0d0682105a032c06514bd01560e68054842f0fd410b4375931e2fb216bc9f90599019616b806500de104420a840f08261e540b58383104a28f452e831d060a0dd456643838cea0b5a1bac04d146d0d663ae81ed17250b5e2088415081e104c3ca816b11920c745c88533060a2b3444b8203146e1d7416b8795146e1d7445c8a89162e0dea16bca5d06ea140c4f88aed05ae137c28b84e711062dcc2d6849f03961f841ac437b97262dca1baca5d10361d6a1acc1ff0136) (ReplayFast.packedGroup 6 0x14622adc2c10b550e9652c89970ab60e92119cd9b0465137626e8a588d1b13e4247467d8afa2e2a1ccc4451d2e0e621c4c2c10d910c3e3b6830f13360e221b4ca590ba6266c264872b06d119be70a85dc82df0dd40b7466791660ff22acc96f17ed12e610784b888f711a43bb4223874622741114145913e05121fec9f10cee284c23d41d59b36361c5bb824103a90e662c8841d035d07566c7851d0c8217720c4c75d03ea16f44f78398827f04f409c813f02760622024c1d516ba2834391804887f7263c1fd40078e42001a05ec3fd01790ba6506873a828708ac437412f828604bc19540bd839202f20edc2e903b61562325c64b050d195e75186468cab1c843968a6c8ca708f43f245e39646178a087c10f0d9d0f7e3b9893082070f7c081464d929a251c47e45ab88b616aa325ca030ca5025e04b8a0303dd18ce37985c28be3107415144d19cda13422f7cd9b0b261ad22d5c2771d3616aa2f2c8570bbb2af456c86ef1706170e22d8e9b054616ae323841c83b338240ec45318c663a62160c2c10de114661608e8889f32a0c37844d195063a2225dcdf70d8d12ce6fb8e0e8017002c33e445d8016199a22dcecf0df11116767864c883b3b3c325411b896a046a1facaa714b10f9e443866e85a729ec16943c795b614620e6c44503990e7e1f3845c868b29cc52e433b8116297a163c7170bc9006e27c8a5c8033006c00c422b865e0b1a037c06f04550cbe143839e85ff0cbc1f583c685fb263432b42f1848605cc0e541ef83de2eba16ac73b0caa072a155c819135909066c382f0828b21f442940579002015a095ca09167502de52b84b3107902be669859d09a1005650980150cfe27bc0a240838b6a2e9200ac01513860d341a58acd14bd015e39d85c305f5005637b89c314ae1a3452f8015079e08c44c68799068a020a00aca5f14ae005400f812b00ad005609589ef17fa270c29e801507ea007c07a89ef147614c2041c8b30cfe297c50982ff0e4a17742b585f1101212ec2d58a5c80af22cc4f789c30a7a00541558083015e24dc32c8057093e1e8416a8792815f00541558083068a1c3422d88b313de19fc4e1853d0d1a0cec20e88a5113622540ad8241047e224c54c80af016e16fc2a2853b0d4e243c17e815107ad107602e86691616107219dc18d05560cec04185ee8d1b270c2348a5e856f29740f68735056e0ad222ec44108b91a2e13f8186878f0f1c4cc44378b7e059a0e6c1cd086d00163b387fb00091a2642386d68cc3361c6cd85931665177651d85dc8bc7178c31842f19b1e0bc22f1cb7f0cc112b62568a5e8ac71fec3b087f28a63178c3f4857f05a913964fd85630e761392127c20d049d0aae298807b055519066f586408d07260442d46418c8211e46fb451d9bd61b1c35f8df7080237542fe4493931e0d8a23cc4790a3a124a126c78d049919ee17d8b7b039519c66cd8593140d19966cd8bd90cc901a603482e114f50cc6232833085a70b44169466f86261fcc4528baa87530ea431844d79b22368c53342338b26281a0c4c4d704660622332c5931595163e6c38a190b1e124a330c61d0c4d15862b08ab6885b29746eb840116f90ae636e82b884db26044b2826c86830fac1a0863a883b246417d87ab131a24dc20e42f798e20bda050c42d082d026e050809a8cb714ec3ba88108c7703a42b24331866218ea32ac75511d112b611884ac868b2b841a246519426276a2c0c5830b020baa327c47709cd153e2a78a5e810701dc04142ab80fa0aaa128c771131a241c08782508a3f211c28f46438b3a0a421b8c23908c20dc231ece8f1d22248449389f6864b08e4192463b8506108447d46238eba07d42f3451f8a3e072a30fcb9b0925186644687fd0f8d18563ac8a408bfb363c2fe45ff969a11da2eec5ff0bb9183e19e8a2a8c0b08e41a845ff9476003c47c45fd88e612da256ca5f04f212b2156c505055917be496877a848b091452b45eb8d861b0447f42458b7a09122f2c5bd0c45175621289708b8716ec29d458d94ba07d421082b48b131e9c3e042ad94ba07d421082ac89a701dc03d80838106103220cc78f0b190346068841888f7134c00789e08833320c52c8bff17d616142c4847a85b30cac13c82d885ab1c3440342cf859e2b1416a415d84fa1dfa07dc7030eed03d63b680f902ae057407d898d12da03d440085c281eb03e44e9815d1376273452f88cb0eda1754045898d0d2e03d45098c0d0832142c03d807d02d602442758b9f0e5e06c438d84c28bab297c0008acc8b87026c3f944199182285a04dc09b0f910d762998a6481f703e40078a5d0526274c0ae89bb14be0d74465876d181a08c41858305114a0b9c2e1898d0fda090c265898d181a08c452e830b060a22943718a1301f60d341188091068a05ac2ea872f08320c0c3d289688bab06c4468871b0b59170e0008acc8b5b130c25544ef8baa130a21dc32b13510ea631382f78c2e1872145c28b05ed0d760008a5f06ba0ea40b58acc875329644cd88cb0eda303407c89cd001e26ec0ab815d138e274c14985f514ba285c24a881d1232261c3fd82fb14ae127c27784fd01e6243437a8af50f3600fc2df897707510d7621d835c8b570c2c11043a98a66084a1c4ca1307110d7652c876d13360ea446580f90f1e0d744e689c713a6285c53c82fb121a))))) (q (q (q (ReplayFast.packedGroup 6 0x16645989ef0cee284c2d6400d801a016433f8a3e80b30164006405b911e003c4d787f9052d016652c8014801b0034191800d00b2266c0cc846509921144147843f051a01dc2698ba3055603cc07a833702ba105c3c88a5d13fa0de444e8503111e003c2e08b450d02114c0c781d10a5a20b438d84630a2e023c11f870306020b4c07b80b500b60bcc243428d8f22016400681990556022c1478465087e106c24a88b301ea03cc264899b051a25b4301820f0cb213d427b849f17161c6c524872f013a15e41f3850705f50e0e264899b04be19ec17d889b096201742bf830707ce14cc44a865f0cc6145c3c683cb173a18ac21a41e5971614bc0f2432d865a196a14ec0750539018644f84c900c220d414ec07d0d4d059e1478465087a12541c189fd01e6132417d89970fe621ac3b9829d060a2a644b681670b7e22cc47988e483330f1c0cc805901ea1a4a1e3c00d0f2214220ccc00d078e27bc04584990e5603fc33b879112da17dc17d86690bce225456d888d0eaa1d3c427849f060e197c314862d0cc61a1c5ac88c303310f1e3c88508801b119452c800d0a9a0aac517871b0a66134c1d883c68a9b003452c84650556199c1d8805914b21194155800d145e14cc33380f50506023c046849b014227bc45981cc878f2974281888f001e0f1c2a641b58e362974281888f001e27c40da8680876b11941988a5d0a06223c007835f14ae28b438d83c706c1087e3fd82fb093e087a16dc771131a285a0e6c71b14b207043c8896d131a196424f8b8b09fa13dc457848b0cd22f8413b875d0006225c0db89a90442073416d832b076a02fc39e466794ba140c447800f13e20d7c1448a57093e25fc51645f989621b1a2bbc67714262f0c48a44998cee053224bc89f05f619a42f38adb0eaa213c24f84bf0a6615da23cce9d0c89003624c800c87b301dc3c886771426263424b42af8afa0aba13bca5700e617e2006c2ab04ee2964006827708ca061c20d400d918a0ff404588c514261e444c680ff0cee27bc4b685f714ba1084147846505f619a425588710c46225c0018b79056a003454c42af89fa11343978be503610036006832a84ef2964155808b00b203fc3c8867713de25b445c827714fa227c42a85f705f619a43fa8adb097e213a13bc41b1cca022c02c827714b20aac045805908360a0c45c896d13de03fc3c886770bee0bec334889715b6213c4c6818d142e0884479808d07b21c0a13bce790cce361c67f8a5917d60dd4642864b17fe16140fe83ef153a363c1208d9b083e024c5d88b770c82375c6ef82c908f2164c22e838b0d6a2f4c37282af080237ac2ce8cd3197e0bc45bf8e150c3a15843138e6d0c6209da1ecc53b0b7e1ca213bcb830d1a3a0c74e85310b22101413b83d9136917de261871b0d92292224cc677029911de2da84fd15e9106e52e850300350e3665f8476859337ac20082c885571e441c642158eb222e44b6837b111e27ec3ac896d10061b8c42082aa80b3085400789f11681007e52f8059003d0ae62e9872b0d11085610a8a5e83bf1184535849903bd085615c82150836026452e8461064603cc0d981c384720a0c23083190bf6070a1eec0990646118407981b304720a0c18c85fb038507965a281e509e9070e07981c304720a0c23080a109320f7453581df861a06dc0ef442b88c203cc0d981c305060234047849b01420c9220dc215003e2972050c41b01410f164b685368573085402c8a5d003e085202cc6770e56174c15c84610a9e14cc4d283c514ae01cc38b84b50bee25d44a5805909ee2dcc30643c58ba625b450985370e7602542e5401f88c2153c52c801f017b295c37c820a803f0a0c18e823916d20c342fd84fb08c20c6400f80ff16720f1421580bd082e106c192460194ae0be410543238646295a122c46514ae25d425a871700e609142de88b913de1804299808d011e2afc60789b3182a0e6c27b8bde8c731e44023421591621e444c682148c6f072c27e8360868f074c5c98acd0eba0d1a263c33301ca2b32105c20b14ad00de45886390c6e00dc26346f9896a252c05684f705f11bde31788b48de3100450046e588021b12291c88f0eb225b440185230bcd026e04d857f0af11b462478e7917063a6c3628ab9157a0b04368403d807a296200dca5d001e006a371c88f117622f40e2813196e6288a01ec13d007a04c21abca590e560d5a192c2390632126419246e18b0a2ffc5f58cc7012e0342368c6451cda16ca2fdc34b069a2b322d9ce79091e2372278c89910b20f5c53c437f86fe0dbc278406f8b6601ba181c90b121a195418144b7838a127439c444b92ea0bf2178cbeb17fe07f417242c5889612da0e6c3f10399094612882c5093a0bc2037c5fb00dd1b3e15b8acc8d970ccc56646c98e5e2fe2363c57f060d1b0e2bf8bb6860f12fc183466f81ba19ba360c30b16291af60068acc8d731fac0e546af806604d2127ca5f011e2932008c24f00221a62127c31d0a42093a356c08108b916864c7844f16e6168212dcbeb17fe096a0fecbeb03f91aa6046808f0d31135e26b8dde8d4f14cc0ee439f863e0e7a350ce6d0c7e123c74b46998a42032234bca59089e1a4c035830e8d2729641338691889e083a12dc58504b517d650785f48b8739bc28c848f0582170a347cab91776123c31945ab9cde) (q (ReplayFast.packedGroup 6 0x27244e689b90316020c001889711c20cac15889a9114e10243ae87310b7e11aa019ca5f003e10fc1478181001a297c00f89cf139a119c019828f087e04cc52c8997017e06f438f833d159902fe52e86d50a66223c3a681b504d605541c04033801a272401980e701d6036452c403380661e4420d801f001a119c52f808b051e10fc4e489cf139a033401987910b26366c20d840112da399400f800d08ce297c045858517fe0a3c6f58e151d4627244e789b919fe361c5f58375117e070451680970a661c6c65f841f043e1b8406d85cd0bce1ad45d8875d0eaa1d643a78b770b32375c5e984fd09ee2b2c35f81cb0fbe215c55e8003096212fc363889715b205044d4832b0626244c05f822109f201a402a40cd94b2227406c84c90c06026c38d81b10a661cbc0c3857d04d6033404e81c5114a16c20c3c4c9132e1e444b687df05f615244a48a17013a27fa0c0c2450835055610787a30f760e52099c28f087e199c047808d157d026e00689cd013613f42be85331715026e4cb889d0f2225b417d85e70fe21d3c299841080df132444e879112da1cac33a84cf0e9e22dc2f387d111d60bea034c20f01b101566eb896d0b0a2ffc6f58beb190a04cc0fe821b0c9e0be41208c7116ce11c4736861d0a32189c318806e806725b401980e701d629643c88b6a8067007c006846714be106c4e089c9139e27344dc8033063a106c045843f13f22b040c181b10a661c6c44e831d12da1cac33a84c3076e27e42678b7315821d3c0c58517013500ce0d9831d087e0a3c034801914b207045168055006606dc2418135131a0fe41f285d9181623fa00fc01f093104de52b853b12fa0e6a069c0d30f86072a037ce6d0c7e1a8423c401f801a273433a806f003e003452f828f00de25044a88953126a273433a89c1139e26e423380f306f2060444b8adb0a9e0bec34385e7142e04dc0aa81cb038a21f40e98a990441060600684671372273c4e0806f01e60de452f894112a2254c49a89c9139a0bcc0c3835706e205cc237401f94ae0d7c52e801f01ea09da037c577001a119c0378a571392273452f8a351382273c1d0872b0e4229640c082af0202112a0c0ca5706be297433a83ad00e62dcc25a8717051606021d0c06f14ae01cc2d0800d00de295c1af8a5d1372272438b89cd0cea273c4e088330742297c25a8a5905160eca0c0c67512ea12d43a181cb051a06043a3888d05f211fc10c8862875b295c4c3874f0c010a2e001857f075a225c14543ad94ae01cc25a880107590a2e299828a8743295c4c3874f07410ece00689cf138220cc0378073139a19d45b989c903961d1c13b406f80de022c52f42d3844a216c0cb84e085170a3c2108b8b01c614140f686bd05dd06d652e86d50a06223c3a986b8830f0de40c38a5d0daa140c44787530a661fac0da81cb03621cbc40a406f801a01bc4e784670836108416980e701d603c4076828b06ad0b4e00689cd0cea0b4c4a7853916e50b4e0068467139e106c0378187055e15dc52f8283084225b44e68675146a1d0c4e089c9137214cc041889715b62234169807907661c6c571871303620f5c39783c705f611543e486b311b62bd21e3c6d30d0624121d9c57f01c62e2c31189950156089440b82e3000e0f5c4f4437990661cbc27742d395b6213a041c7c303961cec3aa892f0bda020c474406f94be022c037896d001a28d43a189c1139e273433a851505a6039c0758a5916b2227455184cf16e60a5a169c2d300dd0c9e27e867c83171de40e5875503150c364b689f514d10b4e28a800d1382273c4dc84670f220b4c38d81b10e5e0c9c287807e85a71e4428a814d098601fe4b6849680df297c045800d139201bc07380eb01b22962037ce65001a3854179888f1bae33fc6c3859d17d60dd4669800b071601bc03f841f01262ec422c83ed083610045ff85850e2e31c41978a9d0bfa1b1455e8a350e2618f46f5885715b213e46c789cf08ce1c6c0d8872f13721d0c4468ea3139232fc1d98b7f14322d9c73685191d3619141eb86a10a7618c434d862714722f2a037c00d08ce26e44e78743146a25b4179879105a6223c4e68675083610046f58e651c2a3a8c4e48cff00de0bcc446800d139a19d44b68a350e8627244e789b9029a130c1868c71130e30540d3874f03961b7c17c8489058d0c360068e15083610046f58cff17d60dd42338cbf0102024c5d88d8705e6223c6eb86e1153a17f442b8ad91cca1674669800b071611646c784730a4e1b1455e89b9139e297c3a18a3512da1e4416989cd0cea16145ff8ea313920ecc5bf8a1916ce39b428c868d0cb2123c2cc8e9b0c8a1a8431886270c3a2f2c1a3872b113a28e434e89b280df0abc29b830d18e2261c2de806f0e9e26cc17c84a4861b375c2c28bff1b0e16745f5837519a6002c1c58287065e107c2ca8a9d1762363c2fe845908e6149c42b8ad90da237cc6ef899116fe32fc1d942f3801a25b44e089c9139e26e42338533134a0bcc38d81b10e5e20cc3bc880b10610bce4d2800d139a19d44b689c9139e26e43da814d0cb621944d642d395d615042a181e50d4a0a5e3a782250bcd0a3625a87170c1a18da0e8cdd70bf90666288876d069d05761fd8a5882870c340db83d2816b193c2ed879f18e2050a01bc8b112da196429980370f222ef2006c00d14bd) (ReplayFast.packedGroup 6 0x377c37880d5026103360fe859d19fe2dfc65f8b22803b3a8c00688d3003e297c67f8d8717d60dd46f58401019a007419180d301162ffc2c281951d46033400e80d3001a28d4469816501a63a8c066801d146a1e4452f88d3003e083422382570a2e09e44d882e312da27bc0998adb0a66059c0c584fd0afa237c2958b8b0dea1a6c4fb853b121504ce469801f05c627bc09941658f2205920cacd9b0b2603641ed80eb0c0631c4143832f083e165422e869517621ad45bb8bd30d7e061c4478dd70cc2215c098844700df007c4f7872b0cee01bc2fb84c90f22265c4b6818b05f607e42bf89490ee6056456084f51625061e52f808b0992227451a896d0e8627bc3ef857d0a661ed438d871303621cbc2bc8507038a1d3c5b7824c82cb007c52f896d131e0c7413c874313de2dac30189f90ba6284c1848a8f0b960594171890b121a13d410784f70a222efc099871313ed060633b82b882cf083422382570a2e022c2bf84bd0af21caa0aec01f0802361c34d88ad1bae2d9c65f85c304b62df20a8c533134904ce1db80ab14d203c627e857d1089034e75180cd003a234c06c80c3864603ac3c886770e5628d44b6874313de030c56d888d067601bc4de883303161b1c31286630ae5030e4b687df0a6613ac4f987b4815b19dc1db874313de263c2e98a39070e284c184890503361b7436c82250186242c4fb8b73061902ae25889a5015a13d201dc67709fa15f428586dd106614ac17189a6803b28d44b688d314be27bc00e803b14b233fc6c38beb06ea3214325841f08ba0e2c00688d3003e100413c8deb12da27bc45f80e7011628b459c8bff03fa1c6c0db8cbf0a6616141f785cd0c9e2ec46c7845908e6149c35f8155088e1e4410f85e70eba1d543ac874f093e079428284fd03161f7c25886c7112e05041598a2505be0fdc1f183730dcd00ee52b83ad04161c5c25a85bd0586303c34284f7129e17840cb86ab0a66066c0a889f701a5007651a896d11a627bc33b80ab19fe361c5f5837514b23214325841f08ba0e2c0498bb108b2003433b8cd3146a234c00f84011bd625b43a18e1514be27bc73288bf01162ffc0fe858507de2a746c784730a4e1afc55e80cf1bae17f442b8ad9026204cc52f831d11a6007c52c80e704f2083406a879116f214cc046801d007603c42bf83771362095c3998715077a0272099c2410f2204ca055ca57075a082c38b84b50b7a0b0c60784f7129e178428f86ab032e0544055819b04e905564b689ef1b0e04c432c8857005a0742099cb671cda170c28c86310d1a189c22d861d0546185c20e8c710c8e1c5c25a85bd05863a6c30c851f0ade122436341319cca39e4247866e81e319dc4b689ef03160aba06ac20d14be0c74073801f04f225b44f78533134a1eac33b84fd0afa142c36e87b50a561c6c17181b1134e2c32067c677146a25b43a189ef0a06223c456875909fe07ac2da8b730ff2179c2918195044a15f4285852b0bae1c4c0fb40cd801a204c50940a594b2032c22386ae806f04c451e401f93de29741d58503111e22b441085b516e60bd457e400d803e28ec006403380ea01f45c6401f801a119c4dc89cf1392007c0198a5f006e106c141843f037a1c7c19e8acc81370e8c3b785c0806f01ec03b85bb12da2d5c1964033801a00cc01b8953041500de019801f001a273c4e689b9006e0ec4066403794be026c20d8283001a022c01b803312a2018405240cd879203cc52e86d50ea6223c2818533093e06d410985bf01a9026e019801f08360f742158a58806f106c13e801f087e0034233803301e606cc4e489cf139a254c4a88a5f011600dc34380a50a660334019841b001a119c52f827d003e022c07981b3006e0294047808d0a66033c00f8033001a119c07981b3083600dc4a98a2f0e36026c46640cf899225044a88953126a27244e789b902ce01d403e84fd0afa0dac38d81b10e5e027426e8b9d114a033c3eb8437065903361c180f5119a09ac0e240a5801a297c20d8033003e27244dc846714b228bc299808f011a126c07a80a1039900de0e18a5e806700344e48033006e01cc52b83a316e605740068a5f006e007c23389c9006604cc1d183ac806f00cc0068a5f003e273c4dc84670116055401b8033003e003452f83a3138227344dc80a501ce03c40768a59053222740668331011a2b3456188a7000207b421481c482ab1e4444f806114b228b4299871b171e2122066c5330199029601b8033003e00342338a5f074627044e489cd1372029444e8533011e023456180cd06620a0c4c78155038a074c2118acd114e2c9a0aac0010ede2b3415388fc819b14040da40a58366297c52c81c1145a0cfc33383b5011e02340db8271159a229c5618abf03da0c6439a8207014210e459b8a6b07ea04d41e883e504ba176420183a7120100de00f800d08ce297c0458033139e26e401b8791113e018452c8a2d0a661c6c5c788488107029410780be806f00cc52f83a3006e039c07580ed14b222745668001017d00de00689c9006e296401983a30106036205fc8cd0389020e4e6894f041e17ca01bc96d001a27340198a5f01160e8c10a89c90106227401b8347014a0712041c00d08ce007c516871b0a6607044b689c9139e26e408480350b321e4427e8505001a297c00f8467011a14cc20d828312da))) (q (ReplayFast.packedGroup 6 0x107c2ca888f08ba1a545d88dd70d6a19841f686e50bc900f62c98d9b0b0a2ffc67f8d8717d60dd452c8c85012e22fc0fe841f197e0fbc0ea81ef01b617343218d8f036a1ad45bb8526806b295c09984b50b6e04da016c00913de00b42a78533134a1fa4193871b145e29640e8402d9d46003445c801f12da297c004808b003a27bc33b802d0e560edc44e89f9006a0c8c18e827912da111c12b806d132e023c01e860b01da2a844ae88a700460134250403d863a111c12b8183042e061413c8a8f05be0c6c0d98a490e3606dc26186e707c20e443f4839d000616ba01acb6309a6284c184803502b2127c27a84cf0a222d2c2bc84bd108d00b600688b9003e10044b68deb14be0024045858517fe27bc67f8d8717d60dd452c8c850382040404b81fd1492107c2698a1304220fbc299871b08ba04cc4098595005a0e2c45f80a51762375c0f7845907da14740aa40099172003401e8677142a27bc4ec8825104600240cd403d8012297c01e846d08d2091201eca5f001200f4045879106461cac45c83b712da19dc4f7889d015e01fc079806f143a20cc10e818b0bce01e43a78533018f066c061c51108a901fe395889d015e265c45c80d90186171a01eca5f0116002401e854f0a6626940e8403d801222e401e807f0c160362058c8b9003e25b44f780ab0076062a03fc00d00120c8c52f872b063a22e400f89f904f222740578a35015a00ec4b6801d13de01fc4b687de815f22e44b689ef136e170428881e080ff1e444708533011a062c45380030afe12f4058832b09d900f63c88508801322e4006800914b2040433b8a5f13de151c236808b113e145433b8a1513de25b43c880c701a601fa004c8b914be2a6c70a8e651bd6002467f8d8717d60dd452c8c850c96107c0498bb11b362ddc006801f0802040433b8a5f01162ffc0fe858507de2a746c782410c822b6401e8ea309a604cc057803d1d46296452f810100121e444b6867713de03344a082af00ae21c43ef808d142e056c4798703164a14ea066c00d1026284a057c8bf1cf202bc50982af131a0ebc7368557033a254c0068133117e1614732859319fe361c2ce8beb06ea334c005838b0c96107c0498bb108b2366c5bb8bd30d7e2af43c8896d0e8619dc4f78b830d1a3a0c74e8445054610742c88e970a623a3c748856f0c6224a4066888f10ce24ec299821e819b375c313861d0c2e31c438b84b50b7a0b1c30c84890a3d02be6f58cd316ce158422182f6807b134c70a8d8719fe29645f58375190a192c52f808b0b0a2ffc0fe83ef153a363c20f8093176200246cd8b770482190456c8e651bd6164c2ce8cd300160e2c22c8bd3001a007c20086bf157a04cc45f803d019e375c5b385c3197e178a01ec00d1026284a004ca590202003433b8a5f13de25b445c803d0a8e2854567846d001220940458515018e02bc06682af092d031e03b807b0db6043c3bc403d94be296445c896d020200f4234854f0a662694135403d801a297c01e846d043500f6751800d14be296445c801f080237ac67f8d870b3a2fac1ba8cd300160e2c642864b083e024c5d884591c2a39940fb808b17fe07f42c2813307de22fc54e8d8f040e11cc29386e510ae097470a800d14be296400e88b9003e10046f58beb19fe07dc080808b026622fc5ff858506ea321432581fd07de2a74103885715b239946c3859d19a6002c1c5841f01262ec422c8d8f08e6149c3728abd1d4609e433b89ef07f2085406780d5112e238411a8acd0162031c1c28cbf007a16fc591832b08d62dfc3ae899115be059c638869f02ba2bd2135c67713de00d4157840c84bb39e424785dc82030404073820a849b2a6c52f401d94be2a6c00e42458f22142210dc813142508564098a12840f0dd452c8c850c96107c0498bb11b0e363c2398cd30bfa163c6eb8617088631c20ffc9ef12da22744db85c0803b007426941ef83de2d3467f84e704d2075463741f793de19dc4c441e58686297a0eac8bf071905c60b8849f0a9e26940e5850d0f6a0f043898719114213c20e8c3c5038701f40c041b59cca39e424781d4803b297c045879111a600741dc83bb14be007c13c867712da27bc2fb87df0316225c2bf84bf04420d720cdc89d099d04ce4f78a57075a1c5c16184f70a5a2f7a00ec01d074604cc44e88d3033603340cb419b803a0e8c469896d13de066c5b985b517261dd43d1849f0a6607fa0cdca5f0116234c00e813312da27bc29987c314d215f4286889f078101863c88060832f020c5de860306dd06564f78acf1046133a099c8d3003a04cc1d183ad13de2964516871b0a6605940668195026600744698108832b227c10f8848821329640e0896d13de0e8c1d68a2d02121c6c2998165019a06541d189ef02ca033444b801f14be000c2bf8b8b032e1d740b3419792da22ba0cac3270315059e13c843a82cb25b43da8c0314d2072c5b985b50ee904ce00e800d13de2b3c4118825026622742674133801a234c00e89ef159e20941d68a150cee25b452f8a5901ce022c28a8791113e125c069c29d0a1e159c27e857d0a1e2d1c5c540cd92da1e841bd40af801a007c5688dd719fe361c2ce8beb06ea334c005838b14b23214325841f012627bc5678825075a22fc52f808b03fa2d34057845907da2a742fe86e51b1e19dc44080cd1322) (q (ReplayFast.packedGroup 6 0x1cac3c88adb0006265c13c8021011a023c4f78605098e036401a8690804301b433b80d90c521b1c3284009990605bc34b80d1083e2a7466e85951b1e0a4423982c508b22f4c372885715b20b2c0108323111e297452f827913f223840d28235114e2a84004402184822d9c0378079040203dc2ec802112a601da03ccea307b6170c63883a880df22ac43c884e80af25b402e888f14ba0cec2c28bff0802375c56d8deb001a27bc0018e1514be33fc6c38beb06ea29646428101012e07f420f83ef08ba16541c58bb108b20fb435f806f03822924299871b064e015c52b8c6f041601e40f785fd10ae2b64165806104822d9c03d8ea312a614d2037cdeb00ba223c52e84011bae33fc6c38beb06ea0cec2c28bff14b2025c20f845d071632140fe83ef0b2a2ec422c83ed0d7e00344f78e150006334c54e859d1b1e17f442b8ad9059601bc52c805d112e223c52e833b14be09e456d800300fe01b4751407f80ba14cc6f5888f14ba100467f833b0b0a2fac5ff8a59012e32140fe83ef06ea107c2ca8bb11b0e375c54e85fd10ae11741c5845907da1afc70a8ad90596363c00686770b3a334c080879112da2b6c4f78a5f000632fc2fb898905e20bec4278b7f0bce1b0c4c888d916ce170c31886270c3a131c481406f94ae082c38b806f13222d9c03f8ea312a601da03fc48f0582297c4478a5d04f210046eb8adb1bd6385400685c308b618c41518627083a187432388e1046a3a6c299808f011a2b345dd8e79066a0e14150836506ce1514071407b94ba0cec5ff84011bae37ac70a8cff0b8618c4313861d197e11c2030c08d0a66225c44788e100c2229a03cc79112da231c3a5884e80af297c52c808d011e07046f5888f14ba10046eb8cff1b0e2fac1ba8897067616145ff8097083e11741c58c8503fa0fbc2ca8bb108b20fb435f8279091e38540068143117e2ce40f785fd10ae2b6416580791cf201ec4478a5d04f2225c4708057114d01ee1208b67177618cc75183c906722e2454c8acd16f20efc18b85d5056d01e60a1808d011e296413c8447019209ec0288301151e2184399808507c6289203bc557142501be5bf8cbf05c901b6047808d0a6619dc080879112da27bc2fb8989109e0bec36185e70442236411f835b01ee1764509898d120901a630188cc80bb017452f896d0e5619dc2648533011626740a687de80bb2964080805d0a66297c0e08a490e360c9c4d289ef1062250c33b405d94b204043c8805d12da19dc2bb82af1239018652e827914b204040e080c5149204d438d832700ae295c2de81e3016e046416a405794b2031452e8b890e2a0d4c1aa82b480ab174c509836303022a2a01ec333019100d65b181590611007e11c83510179002651a889d064625b43a1867714be0c7430980090bb2133c3a785e7044a0db43698517143a0b3200ec6771426124c08f40098cee144433a8009137a212c309400994be07ac3658a5c8007093452f808b000600742698a1111660024228801f0a6605c2004c4d314be00240018a590382040452485330e3600d400488b30006134c0844035843e1e4416d402d874622740418823006a0dba00fc3a3113a00f200eca5f0116000c00f801d074622e40ff8060803b007c1918a5f0012000c1d184cd003a27bc01680f312da22e444e8055011e0a14566800100ae08da016c02d003d015e1ac81c4807b065c3cb8b73006b083c466402d80060e8c45c841900d1007e52f8009000627bc52c81c102022924299871b064e22e400f800314be00740048a590202070452483a30a6622e41d6871b011a032c4f7813509a6041c0b28385114e238200fc89f0f22015c424400394be0024045801d13de1d0c4b688b9005a1e4401e800309a619644c68133093e03cc01a889d099214cc00f84d30cb2127c4f78a2f0e360c9c10f8b8b0316179c27b84b1060e1d3c31480be803f007c193871b0e2606c43978a630af21e342838b6f0e9e0d3a00fc4d3117225b432c849f131a1e4400f874313de097c1c1818b0fbe21c450e84b1060e056c32f8a990f1a048a01ac98d09a61e4452f88b9003e09e44b6800913de296451785330e360c9c10f88710bce285c279874f05be0732001c03d117225b452f8009003a27bc01a800300ee01ec2dd81ff16ae1a141964003807a297c00e8009006a0c8c079808b005a132444e84471172007c4b689ef0a66023c04680030afa0c9c38d81b10e5e02745318579114a141c02a8a4e80070c8c3c8896d05f6062c3ef88391292000c3b9815b0b5e03bc54c405583a629442df89b2806b22e44f78a590382040451787cd0e3600d41f5810d020e0efc1c28a98807b00b42c98d9b001a22e400f840112da37ac52f808b0b0a2ffc70a8e6519fe361c5f583751d4600f475188b90012111c02a832301b203ac30184d3117200b452f808b00dd015601688b914be00240458e1513de29640e0810101962924299871b006a39946f588b9003e10042c98d9b19fe361c5f5837517fe161452c8097083e11741c586b5190a07f41f7859517622ddc5e986bf157a0c9c08081c10f2209e44b689ef117e32fc0f78d8f0482190456c84d305f6062c3ef810b0bce12c42bf84bf0d8e225c3a785550626050411084f700aa1a3201ece7909a6123c17e82ab026603ac01e83db0c0631c4143832f030e) (ReplayFast.packedGroup 6 0xe409a81410d8d012670a8e6514ba10046f58dd719fe361c5f5837514b23214325841f08ba0e2c0498bb108b20fb435f8abd0b3a334c52f88bf002625b4751808b11c207f40a88b4d153a363c2fe802515b214dc27e894b18e2291450c8b670b8601bc65f825a803f32fc2ce8deb1c2a297c4f78cff1b0e2fac27e82a118e212045918b7f14322d9c2e1806f0116096a009c013003e012403040638a2a29740018679000207b40448063112e2de415e82b480c725d438b84b506c213dc0a5404994ae25f41058717096a000c0b5867912aa251c4a98a5f017a0a6c44a888d0a662b34000860109ee15540f8859b10b620bc24f401380c2007c001816b02da058c5598013066e194c3668a588027018400f80130006058c3664013803e000c0b58a5f00260d2c5664013803e000c559816b02da08f40798a5912da01840b18a5f14ba022c28a82830cf2018c0dd8121143622c432c8089093e01240098895111a2de429981a3114a29940548575013e0454136812b0ca9004e001867902c603cc28a8a5902d605b411e8121143625b44588659009212c403c88b10006058c50d816b02da08f44b6867900261d741ac803f015623d41744079815614e42e889550c9a0ca43e240498112211c0e58b0d0091018e0478a5e80c3007c001816b02da2974127801f00062acc2a780bd003e297413e80031566153c0b1816b02da08f433c80f314be0c7429981a3011e2b342fd8b69122e080c09089a512da013414f8a1d059e145c04488b10cb2211c0e58aa30092296200fc01f14bd01062ee85fd004b37ac2008856804705f40bd82d6803f007c52c802308d208e418e815b0a662694459898f00a9008e234823914ba007c52c832313de000c33c809500460e8c00f8a59113a0652011c1e504f20c74106815b16d2023c0a88023029a1cac01d848a803f005403088bf0082123c73c8dd717d60dd465f86ad1b0e33fc1c5808108d208e452e808b0b0a2ffc04b85cd176211641f68e1513de000c00f88b313de000c33c85471422254c43a85390d0e0dba00fcdeb08020c740ad86bf004a023c00f81511cca1fa455e84fd0dde252c638822b09ce363c2fe885715b22e0c74d8445035e10742c885b31cda2d9c50c8471190a0742030c46900f10106234823914ba022c4b6800300fe11ec03083a3008222740ca404193de000c33c846900fe22e42a3895312a229740808041135614e4012807a80c30c740ad8533134a0184264872b133a14da011c15f1126111c026802280c311a40d1839f03ca13ec1e6823904f20c6418e815b041a11ec45c810107e627bc33c80410ad204bc0a68b05134e10bc224873d12a217645068a68808308e423d846907e62ac451280bb02be0584495804102762be4142820500c20c9418c875d00c610c45b7826f0b2d01fe234807880f7284c1f9851510460dbc27a81cf0f0e129430284cb0fd21b7409640798472238405e4077990a29642c282f080df37ac21640038006005404c8a5880db1cec5f34061850208da02ec37f0389015e52c896d0d2618e43c880f90e9e28d451889cb0bce06e451c40518c2209b201ecad905962eec31980dd0ab500d65f585850169000e45c8002800f13243c88789132e1d0c33b8a130e56174c2fa89dd177216044f386d71696144425c82e70eda158c44d89c5142e144c0e582eb1276049c00340298e5600a2016c32f19b9009e0a1844716e2039c59c808f011a2b3419a827b04120c044308bb307c60e4c01340298cee13244cb87910e860f641c38a39089a097c33d85291146157c25884e10cc62ee2010c98f1422172404d88fc803313dc2aa40098b0a16746698deb1b0e2fac5b3856106be31c45e540038012000c016400b94be0ccc566400380062a6c52f400394be2964080800b0382292438d80090a660e8c193800d14b2040452f800b0382292438d8533064e00244b684cd13de000c03080bd134a131c39d8228801b227c3c884191422064c4c6818d038a051439d85c5127d002e004800d0cee27bc52c8a5f0a8e0374045896d0f22145433b81010aee0abc24b400980122a6c52f4009800637ac02e888f14ba10046eb8cff17d60dd4005816f083e0cec5ff8057064603442ca8bb1001a002452f808f011a320c6c3845d0d2a11641f686bf0032198442b8e1515b20b2c2c281fd004200a4299899713de19dc3958989006a15ac063402984020322010c33b17fe37ac2478e1519fe3a8c1ed8c710042297c046808f14ba0cec5ff82791bd6385467f8447019209ec0288301151e00a416e815304d209045b3807a804339e43198bbb16ce090465f80b480330c8c4478a5d067616145ff8a5f04f210046eb8deb091e385467f8d8717d60c7401e854f11c200641308e791d460f6c5478c7105c2054c1348d8f0bfa215c56c82cb0c662eec5b38a19197e11c2005ca5f011a023c29980090f22017444b888f14ba2b6c02b8a47064625b413c8003145a1c6c193800b06722e2454c8acd025208845ad400b864628b438d8003132e27bc06c85090c5218d4363884f12862d144df800101922a32004c05d111e297419d80570646000c3c8896d0b0a2ffc2008dd715b6164c6f58e1514be33fc0068d8717d60dd4669859d0e56002c1c58533011e02342758009001a017444b888f14ba0cec02b832314be)))) (q (q (ReplayFast.packedGroup 6 0x1040058deb1bae2fac2c2802318e22ffc52b8a59117e33fc64282690482377c6f98a5d0802000c0108cbf08e2187431381d902c2057c1ba8287083e0a941f785951762198442b85931b36361c22e838b0d6a0fb435f82c9059638540378e6f00761464732848f0071010675185c31c2a01ba010cdeb1bae002c5f58585004631c45ff8a5714b222fc67f8c8504d229742008cd3148a18741ba8287083e0a941f785951762164c6cd8d8708ba0e2c35a83ed0d7e01040058deb1bae2fac2c2802318e22ffc52b8a59117e33fc64282690482377c6f98a5d0802334c522861d0c4e07642ce8375050e107c15283ef0b2a2ec433088570b26366c6c3845d07161ad41f686bf05920b2c70a806f1cde146401d8e65091e0082020cdeb1bae002c1208ddf1be62974200862703b2198442b82c905963a8c2e18e1500dd00861c78021197e296a01dce6f0a3218fc74e848f004100e61c780fb11e2008201bc00b096a25d43c887c710020f6414640338a1603c2011c00b000619e400f402185820e6200fc4b50f2225d430c87430e2e16f445c89ef0ada250c3de81a709ee22bc13186df13061d3c363887d091206742ac401382be297c0bd817d0dda2b32005ca5f0006002c0b58013159a183c20d400b800619e4005801f13e20c2459589f10a061d644b6801d0b6a14e4474894f1222148c36e8af4803f002c46283fc8027000c005850313f619e400f875f12da004a00fc96d0eb222e45c98397003b223c41080368027019420d805b003d002e126800b0356000a005c0030016008400e801302c60edc4b6872b0cf201943a183a3034201140cd8a35052d0086001800b003e297200ec02114b2000c005816302da102c20a8a150746297c41f88b90046296445c80e70039008e52b8073075a018c07e801d8006002c52f883f00ca104c20a816b14ba19e44708533033e2b344d2860f17e6048400e875d12da27bc0a6807d02361f12010c00b0006297400fc413081e09f40b58a5f107e0c745668b69009a2fca00ec96d13de05340c5400b8016022c52f400b800600740af8023003e088c1d1889d0042000c00e815f0082002c52e4021804228444c78a5f0a662b3400081c50b9e108c48f885910be2ed2011ca5f0006007418e8a5d04f2007c45c8022803b297c00f801d111a1e44395801300ae142451a896d0e561d0c001867914722dac42d82250c5209b200eca5d04f2007c45c89f9063a1cac1db80ab003a00ec0018679029a20c200fc01f14ae25d438b8a590082000c33c8033112e297c47081010b7a08d40f181a3159a00e42b681350a0a051c0a782ee806702f400fca590006007c52e8a5f02be039c558805302f205ec0be8135027a2b3418e820305b1007e0018013003e385452f89ef14b222fc0738cff1b0e2fac1ba8c850c96107c22e838b1d46375c52e8cd3012616745678bb11046209422c83ed006608d465f8cc7153a363c2fe86e515f6068c566807700722dfc09a8a19027204f40a08ddf03f61bc456c82cb0086321412d862f0d1e39e413281f2808731c417c82c68067297c4708cff14b22fac1ba8c850c96107c0498bb11b0e375c00186790026007c52f8a5d011616140fe8bff07de2a742fe8d8f0b3a22fc6698cbf16462dfc50c8ddf0de2053422e838b08b20fb437289ef159e20944118e1512da010424780e71d46214429981a3134a010c73c803d0dee096c0248c710e2e00ca021ca5f0d96074c0f98b73038a132c254892f03b9007e52f8cff0026000c00f8795047608d44498e150116014200fc31d14b2039c0208a5d0006007c558815f159a2a24021871502ea018200fc08b14ba10046f58dd719fe361c5f5837514b23214325841f08ba0e2c0498bb108b20fb435f859d19a6238445f80131d46000c33c8bff03fa16141f78a9d1b1e17f40128cbf029a0bc45bf8a191bbe0b24165801f0091014652e8a5917d60dd4642864b083e024c5d88d871bae32fc6638a9d0bfa009422e838b08b20fb428e8ad90596363c0018679029a167466989ef11721d0c7518bff00ee16145bf8a190012170c0378bcb142631c44098717034e28d426186df0db2089402489f700a20862030c1770dd901264b687de8083000c33c88b9009214cc020404994ae0eb438b84f70ad901060208a5f11722974001867904f20c740308795047608d40d28893029a0122030c04114be23844d281d08093297445c89f9076e28d44f7896d0e86000c33c872b015a00ec058818b15b622342bf84bd14720b4c219885a80832bec6eb8cff1b0e2fac1ba8a59190a192c20f845d0716297c024823b000608d44498093176211641f68a5d197e331c54e85fd0dca363c00980410cf21674669888101ce3a8c03b8b7f03462b3450c80391bbe1bc4098826503cd01262998041000619e452f814d11c214544f78acf074622e44b689a502ca2b8c29b857d0dba210c295404199fe361c5f5837514b23214325841f08ba0e2c45f80e71c2a297c73280131d46375c52e800300922ac465f80a5198e173473c808b1762123c0fe84590c9e0fb428e8040809338547328a5d080237ac6eb8cff1b0e2fac1ba8a59190a192c20f845d0716024c5d8845907da1afc55e8cd314be22fc073801312da3a8c0018049046a32fc6638a9d1b1e17f40128ad9003e14dc25881a3159a) (q (ReplayFast.packedGroup 6 0x33fc5f58c8514b2295c45f8c71197e01d200bc00107aa02e400b861a8147124401f40738c4e2eb2017ce65091e02c200dca57117e31c467f8beb197e01ca009ca5d0a06006a008c0b514b2295c0738a5f14ba140c00081c1118a0304047801314921c6c0db80c513e20ff450986770612037451a8a3109861a9408e82930db21b7c0548533112e028c2a88b2d0156160c5af812508fe004401740c1816a296452b88bf17d6321404f8375083e31c4240807908ba33fc5d882bf0b3a32fc2ff886f08ea23146f58e1514ba37543328081018202d452c8a5714be26344628a5d0a06202423286490e3614cc4f8800f07fa284c33b8a3514621a9408e86d90d761ac435b80b708aa222c23f8be6818327c41fe8a130cee0c2406e80c1007202ec6f984b315b20b2c063898d14be231470a8a5d0a06000429986a91cf2038406480ae818f29744f883090cee39942478533029a13e404282a3083a026c06384d0818b0c7452c81c101ce0a3c21f8349011a04fc09a8185018a161a057cbbb0de6123c05740c994ba031e55c8e01091a209c4d240739bd62c84313859d00e503060458a5e817f16ac16080ae806b225c01a40bd8cc6203413640bb9b36135a05cc88905da15fc05c8212816f0a241f440b594ba01a41d5889d147902c627c84d1015f021404d85f08157297428188b109ca2f5405540ad8afe2f22055ca5d13f622c40e584e50eae290c43d84de815302a452f409d82fe1d9c3f7809d142d02a61138a26813b1e54110409781ae072c0bf87488113164c30f40778b2601da041c097013a020c15180891d2e123a052c08301120a8a03ac2bb08e23644117407180ea070a035c06b00e20c3a04fc3750c9605ba04ece9d0cad026e74d8656812f39bc74140959cda18fa049cd9108e5022675185a6810b3a8c22d40839d46167a040c3ed097501fe5e986be80fb121435f407b865e165203ccb4d0b2901de5cd8de080e71884119406588fa12da031c6c114bd018622b814280bb057c5b8405b81ba101a02bc677029a145444f8a15001e012c3b285330d85014e15f85ee80a3146c406885a809b0aa402f404981e61592022c6770db60952021c4b117dd010665f8beb19a61674338403d811a297a01bc677182500d625387d28047025c0b7402194be000436080910641007e0e48441042d007609c86730181002e52f800395362cc2000c0010356000a000c003000219e40a640018016000c0008679003a1e4417d889f109100764f7841909fa1b7435185b50a66017400e808b14bd007644f857d0221002627e8bcd04250006001800102c6002c33c801d1372273400f8be30011007e52b8717098626343c885770cea0bec42e82768013007470a8a35000227344dc800b0b26366c67f8d8717d60dd40018cbf0d5a0e2c35a81630102024c5d88b7717a61674669867917fe1b840148a9d14b201dc6c782410a3a22fc5bf86410012187456c82cb0046000c0008163006a002c0148c851c2a3a8c6f58ab314ba375c03784011cde1464010838f006e1614001800102c616746698cbf19fe002c2c98d9b0cf2361c5f58a5b003e31c201bc48f071100d6000800b01ea00744e689530cea1a1c29c81c48047140c4478743029a19744338315135d0076155801d118a0ff200ec003000200740b5816d14be1c0c001800102c615dc52f8a5708261054205816b1566231401b8133112e1b3c0ad401d9c2a37ac00580030002058c67f8cbf02da05ac5f186e1153a09045b38a5d17d60dd404080931762375c33080250b26366c6c386ad07161ad45bb8bd308021afc56c82cb1566297c4c68bff01ea167466988c500521a4c03b88bf16fe18740378e6f0a32008407d838f1cf221dc3798591080a0a8c001800102c6002c0148c850cf2007c638801c8043000c0008163001600a464285850b3a334c65f8ab319fe164c6cd86791b0e2fac732848f003e1a3431f8e9b18e215ec0eb401d9cf2000c00081630b3a334c65f8cff0016164c6cd86791b0e2fac247856b029a15742b84001800606a4000400d8a0614a40f5884d09d10006000800313e2140c44786790e861e44401886711721fec2948b2d09d21c4c2da83ff003a2762000ca5f0002002c0018679110228d445c84190f221d0c1d1889f0326212400681c509b611da000c08b004229742008deb0016375c67f8beb06ea008c6388287083e16145ff82a507de16545d8866110ae164c6cd8d8708ba0e2c35a83ed0d7e1e444cb88b91c2a2b64165804315b6000475180d9091e00a465f803504822d9c01e85c31cf201bc223861d008222ac36384710c52320a020c00b0992000c33c817b029a0f9c17d87fb03010006021889700161e440108a5d04f2000c000804102be0584381822107be04a2000c043112e2974005802112da22e444e8791099209e4001802902be0584381815b044225242998acd09a61fec3d482fb0002127c5c984270389010e010896d0f22000c33c872b0982174c0a686d70cd101060058021005100ee395853309d500e652b8a59117e32142c28bff18e233fc5f58cbf08e100866f58dd700162fac2c2802318e22ffc52b8a59117e33fc64282690482377c6f98a5d080232fc238861d0c4e07641ba8287083e0a941f785951762198442b85931b36361c22e838b0d6a0fb435f82c90596) (ReplayFast.packedGroup 6 0x17a005c00301ea00044048a5f0462106c03183a48013297c14780a88007000c00a809914b100160e5849f0011000e52f808b001e00040058003000a227c3b8898d032619dc4628a1b0aae00dc51a8a3106de14e42e8894f127e1494121890b121a1cec36b865510da00ca002c00f0002002c007800514be0044001800106160a0c3b8889f001a263450d88c5074600d4128400d8002012c01982e30b19001e33b89ef15ee2a4a002c00f0002002c4b688b10cb20004001889f000a1e4408987ad0f6e1ec401f89110e76127c27e85330aa5001629986c28007297c045800f14be000400180070f2225d40238a35142619dc00081890e860d7c38b8279061616f44f78adf15ee0b8c002800d128600144c683af0396226c336866b0912216c018400d96aa17e40e540078002297c00780030f22263452b800d118a19dc509801703ea00742368a0500b60df42c485b9000e14fc52587bf01d629645a4802a803b00040078a5f0022005c0068a13118a2fac1ba8bff0b0a008c20f845d18e201ec0018cff1762014c52b87910b2626346cd84011bd63854247896d141600dc00f800114be00444628003131a00f400e8629008a17e402a401f94b2321401c88bf04d2024c530807f0112009c012857715b20b2c00f8dd70176010403786f7017d007e447882b0066001417d80430395005e00688c517d60dd45ff85850046107c22e8c7100f6000452f800f000633fc5d8805314ae1e442c9898d1b3610046f58e151cca134c4b68a0b06fa196400b800114be000c3c8898d113a13243958071039614cc2fc81f9015a18a40cc401794b2321401c88bf003e09a40498a611bae01fc04480bb157a00946f982c9002d007e26985e903d6015a006c00f0002297c0018bff18e2295c2328011005e007c01a8e1500521a5c01c88bf0f2226345e3867501f239e40078cff17d60dd42c28023083e01ec5d88d9b0b3a334c016886f17b229840448025080237ac2c9845d00a601fc56c82cb091e1bbc4c68a0b12da00a464288c50f22284c0b98577008201dc6f98ab91776020c0378503111e0034033804e801b1d644478677001a07143e780df096228343a2402f94ae000452f800f00062634505848f1cca11945f5837517fe1614011841f08ba31c403d8cff1762014c3c885931b3609e42008deb061638542698bc70cea03e40cd8a59190a00e445f82690126298403f8089157a009456c84f900ae375c05d8df31572134404d80a51d2e02540378a57117e27bc33b84d318e216145ff8cff0082295c07588b1131a00040b185f70a660ebc3f482210bf200bc4d24057916225b432c8503115a223c30a85b5009d014600084d9055a15b2022c05d0a422b3200cca130cee1e0c38b896f0b7a27bc01b8c1512b2162c0ab849f0a3e2b1c27a84af003100f63958a130cee174c369844f118a26342ab8069146a28c424e84e3177202f408f403588ca14843454027801e10046f58beb06ea2ffc2c28023083e1174638807b0002297c0018cff1762014c03e8a57003a039c00f8677131a09e4185814d004e05840bd817d11de067c34c8b69012200ac602832105a217aa013ca5f1426231401b8677029a27bc073800f000207d44c68279080237ac1858e15004e28b42fb8e79180a12ac38d8533011a177c24f86c30c3e0884012822d15b2074c5c482cb015e0d4c55c80e31be6128c2d48b06803b297c50988c50002263452c82670992174c299872b0c12168c00e869900d60d8c08280c3069d007e52f8465007a007a017c7050282092c1248116803f058c56181bc803b023452f401b94be09e40b1843f0a961c7c19e8acc802f2ae40174011811e297a007c00f14ba202400840138c9214cc38d86c31659004602b8ad0801f004400980010f061c5c52e8503118a27c402283fd01ba003c184881f052628f427a80350151003e52f800114ba0a3c00780a90a66225c05b401380221e0c52e89f1002e297446283fd146228d4008898d0f06003c33a80b3093a2b1c032876d0026285a00bc309016628f2009c677008a27c438b850309862cd40288b2c802316746f58e1517d60dd405a8c85013e107c52c8a5d0a06375467f800114ae31c445f80e7090201e45d8801119a629bc4378013118a27c41fe8a3514620c2406e829310122ffc01c85850aee024c00d827301522b2c2998897038e007400b885701562b645838a771c2a296452b88bf17d6321404f8375083e31c4240807908ba33fc5d882bf14de21bc23a8a5f0072024c000827315960204374808d0622023c18e80e7091e0b0404282a3083a026c5dd85ab1cf214841fc801f037601cc52c80e70c36076c0df856880e70394318819f197e189c4ea825904b500766ea80b514b2295c45f8beb190a027c1ba841f18e2120403c845d19fe2ec415f8a6f10de11d40498acb0102297446285031cca2af400e8cff17d6295c45f8c71197e01d200ecb071be612cc56c802f1572380426a81ad1052290c051401b8026004452e88c507fa037440485770b0a02d401c8bff14b2295c45f8beb190a027c1ba841f18e2120403c845d19fe2ec415f859d19a629bc437847501ce37ac70a8dd51b36199405d80811be612cc56c82cb003600bc24782c1010a0a8c20e809b177616ac73c800107aa19dc4f888bf0a06010400e80728157))) (q (ReplayFast.packedGroup 4 0x2c4e7800d15ca001c52e400d8016004400a800314be00341a5834d159900364e4800114ae297c00183411012270411880e9131a25440b98a351462273407a828f001e18ec1f880130616018c2998221062e00342bb80210cea149424f8ae717a22f72009c00314ae297c000863b137227344e789c113922024118898d06820a3c2308a5d0a0603840c78897044202440f5814900261b0c5e04011801628ec00589b9139a273c00180f514b200044048a5701e6266c52f828f046211844a98951126a1a4c21f81630a660234047849b082e00440018a5f0002295c1e780f314b20a3c230880913360234047849b048e1324118804d0a06063c44883050442027443584dd0e5e292438d811d13be127c053809680232974185806300360884435858b09ba1cbc524871b043d002e005801500162964386853d0cfe181c39387068017004400580078002000c52f82310b7a1c5c147880906160884299896f0d8619dc02880068023002c1af8a5c801f000400182310786040a005c00b14be202420d8001000608c4147830b044214cc361808f142600040018a5711720c2c07f898d068212ac01989ef07fa19dc17185f7081607a413f400d88c2058c37580a103bd002e1b4800114be000c2308a5700162db40048a5d011a023c24d804904a6) (q (ReplayFast.packedGroup 3 0x27bc3c88b0f095629740018001079e13f4019845f05c62cdc2128344800b00040018a5f0462002452e82790616088404886c3079e03cc462898d0cee284c26989ef001629640b4856b0956016442380330e3200140c887bf0f720c0c473400d800e284c46285568017174c4cd80070cee284c0048a5d0006000445989ef131200dc2ab8a5f05260374118830b095a0c14299872b0076229419085a500d90026003800913e2000c4a8895303d60c2440f8539038a13d42628786801323141fe4007800e002c52f800100062db42308a5d0012224452e8003139e27343ad829500060004566834d15ca295c02f8048800f) (ReplayFast.packedGroup 2 0x808714bd0006004800514ae0da4000800314be022c299823104f20c2c11086c3000e231438b898d0166006417f80588013001452b835f14b9001600680dd001229740018001095a297c0018001000a002c52c82ff00122974030823104f20c2c11080910d8603cc462898d0cee284c031831f062e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a00400a00000a00000a000000000000000008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a00400a00000a00000a000000000000000008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a00400a00000a00000a000000000000000008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 157, 159, 181, 183, 205, 207, 218, 229, 231, 235, 243] 0x808a00400a00000a00000a000000000000000008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

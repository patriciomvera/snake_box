import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x149e8c288)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2b9)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1646c1580)) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2b84f) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d63346584b)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1576a7290)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf616c2981b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043c871) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac3184b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x176ee65ca)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xd219431825) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d639c71863)) (.fork (leaf 0x16625449883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21d439835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 47 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f69752c)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xc21642a849) (leaf 0x5602c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21e434865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ba2744d895) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16bed029c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619431843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x116a2b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1e638c59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15e6b5294)) (leaf 0x1622bc48831)) (.fork (leaf 0x10615d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b899)) (.fork (leaf 0x11e23445883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc2782f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1558fa)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d432835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 45 4 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 53 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ce9228a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642b849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1aa34c62895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1101bf)) (.fork (leaf 0xd219c32849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1686c929a)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1021842c851) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15aeae292)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee35c4b857)) (.fork (leaf 0x18624c41803) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1538f6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744a893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d432855) (leaf 0x12681c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1131a7) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15369f28e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xbe1742d84b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c69857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d638c658ab)) (.fork (leaf 0x17a2744681d) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x150870)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3446784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1616bb296)) (leaf 0x16e2d459893)) (.fork (leaf 0xfe17c2d857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x120810))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x15787e)) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1a433847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14be9028a)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xb215c2a849) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43a869) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x63e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x105145) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1656c3584)) (leaf 0x1e62dc59893)) (.fork (leaf 0x10aa13) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba344668cb)) (.fork (leaf 0x1021c437851) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1596ab292)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee37c6b857)) (.fork (leaf 0x12622c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1528f4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xca18c22825) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(finish h)⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14785e)) (leaf 0x17e2c45782f)) (.fork (leaf 0x1b21642a849) (leaf 0x6a054))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b435863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x107147) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2844e895) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe619431823) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d639c728e3)) (.fork (leaf 0x11218f) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61ec39853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x14b866)) (leaf 0x1822c456831)) (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15687c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14685c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21642b849) (leaf 0x85))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21a432829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1696cb29a)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15d6b3294)) (leaf 0x1622bc54831)) (.fork (leaf 0xba16c2a81d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1548f8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744c895) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1488e0)) (leaf 0x1de2fc5788f)) (.fork (leaf 0xf617c2d84b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f879) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x173ee02a0)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61cc35863) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x10f1a5) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1626bd296)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xbe16c2781f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2744888d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x18ff1862e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1458da)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43b875) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2bd)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x164ec2582)) (leaf 0x1762dc59833)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e2444788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d633c6588b)) (.fork (leaf 0x1021c43786d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744c821) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x149862)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ae34c4b857)) (.fork (leaf 0x20220438841) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x10f1c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4d88f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1776e75cc)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e639c718a3)) (.fork (leaf 0x16625c49883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(pinD h 48 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15069928c)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c855) (leaf 0x5d03a))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43d86d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a432829) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x16ced229c)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1c61ac32863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15eeb6294)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc217c2d857) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1857032aa)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c71867)) (.fork (leaf 0x115195) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14d69328a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21842c857) (leaf 0x20238460881))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1161bf)) (.fork (leaf 0x1d21a433865) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c64869)) (.fork (leaf 0x1762744d81b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x168eca29a)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14a8e4)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742d81d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d42a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10f1f5)) (.fork (leaf 0x1622a453889) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 44 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1546a128e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xf61742d84b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3783f) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a31461845)) (.fork (leaf 0xf61bc3582b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x172ede2a0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31843) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718a3)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x161ebc296)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1be17c2d857) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44688b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f89d) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x18bf102ae)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1a433847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x112a23)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c69128a)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xb215c2a819) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1021e434859) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21a433865) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x165ec4586)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1021842e859) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c436851) (leaf 0x122814))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844e821) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x159eac556)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee35c63857)) (.fork (leaf 0x18622c41803) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b435865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xea1b434865) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13a2644a893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 48 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15269d28e)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b21e42c855) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61b43584b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2744a88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16fed829e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xd619c31843) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x160eba296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc217c2b81f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1887092ac)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xde1a433827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b21e42c857) (leaf 0x87))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a432849) (leaf 0x11a804))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1422744d88d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14e86c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xce19431823) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1101df)) (.fork (leaf 0x19e2bc4780f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3346288d)) (.fork (leaf 0xf61dc39833) (leaf 0x123816))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e638c698b3)) (.fork (leaf 0x15629c51883) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15deb4294)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x19226444809) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21bc3582f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c66891)) (.fork (leaf 0xea1942a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22c454889) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1566a5290)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xf616c2984b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c69857)) (.fork (leaf 0x2022043e879) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32462845)) (.fork (leaf 0xf61ac3182b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1518f2)) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1a432863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21d439865) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c868)) (leaf 0x1e62d459893)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2b5)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x149e8c516)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e635469853)) (.fork (leaf 0x106a0b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bb)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xce18c23827) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x164ec2298)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2444788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d633c658c3)) (.fork (leaf 0x10a16f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x157ea8290)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf616c2581b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c841) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4d897) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1776e72a2)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1ca1a432863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a625449883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 47 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14fe9828c)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xc21642a819) (leaf 0x5702e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021f43d875) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x16c6d129c)) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619431823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8a1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61cc31853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1e634c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x15e6b5568)) (leaf 0x1e22c457831)) (.fork (leaf 0x10815d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646b859)) (.fork (leaf 0x13623445883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x184f022aa)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c638a7)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 45 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14ce92522)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642b819) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1141bf)) (.fork (leaf 0xd219c32829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23a473869)) (.fork (leaf 0x1762744d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1686c9590)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1021842c821) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e23c4580f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da344668c5)) (.fork (leaf 0xf61dc3a873) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1151a1) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15b6af292)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21742d855) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18628c41803) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17def42a6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21d432835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x15229c52889) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 44 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x153ea028e)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x104131) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1508f0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31823) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1616bb574)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xda19416825))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3382f) (leaf 0x120890))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1578fe)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62b45588b) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14be9051e)) (leaf 0x1da2b4558a5)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1021e43a859) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x165ec4298)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1021842f85d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c437831) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x159eac292)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be35c4b857)) (.fork (leaf 0x14622c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ca19431845) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da39471865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc32835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1478de)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf21642a819) (leaf 0x79072))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43683d) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11b806))) (.fork (.fork (leaf 0x109147) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17a2844e88d) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16f6d729e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639c728e3)) (.fork (leaf 0x11318f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1606b9296)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b84f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b859)) (.fork (leaf 0x13a2444688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1568fc)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2644b893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 50 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1468dc)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf21642b819) (leaf 0x7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21c434865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422744d895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1696cb594)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xce19431843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19e27c4780f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da374668c5)) (.fork (leaf 0xf61dc39863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15d6b3564)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a899)) (.fork (leaf 0x15226444809) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21bc3584f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x155ea4290)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xf617c2d81b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c698c7)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x151872)) (leaf 0x1722dc54839)) (.fork (leaf 0xda1a432863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a228448889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1626bd578)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2b3)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde19c31847) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128820))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b68f28a)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xc21642b855) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2bf)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239c728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1656c3298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e2444788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xce595242))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e891) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1498e2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c63857)) (.fork (leaf 0x20220430841) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1151c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e2844f897) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x152874)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xea19431845) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 44 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(start h 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 48 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x150e9a28c)) (leaf 0x1de2fc588af)) (.fork (leaf 0xf21642a849) (leaf 0x6704e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43d85d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17a2844e895) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x14f86e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xe619431843) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11018f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x15eeb656a)) (leaf 0x1622b454831)) (.fork (leaf 0xc217c2d84f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x185703604)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433863) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc2b837) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14d693524)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642b849) (leaf 0x5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21a433829) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d893) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x168eca592)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xd619c32863) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da374688cd)) (.fork (leaf 0xf61d439863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x15629451883) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15ceb2294)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742d855) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15224444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x154878)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1b432845) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa25449815) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1161f5)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 44 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x148860)) (leaf 0x15e29c4782f)) (.fork (leaf 0xf61742d81b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3646b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1d632c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1736df2a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x161ebc576)) (leaf 0x1762d459893)) (.fork (leaf 0xfe17c2d84f) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1bc3384f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e821) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x18c7112ae)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1a433827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c691520)) (leaf 0x17a2b45288d)) (.fork (leaf 0x1b21642b855) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1111d3)) (.fork (leaf 0x1021e434839) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21a433865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14d86a)) (leaf 0x1722d459835)) (.fork (leaf 0x1021842e821) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c434851) (leaf 0x122894))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c22844e821) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15a6ad292)) (leaf 0x1622bc56891)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x14624c41803) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x153876)) (leaf 0x1762cc5589b)) (.fork (leaf 0xda1a432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a7) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x152e9e28e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1b21642a819) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1706d929e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31823) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce394718a3)) (.fork (leaf 0x14224447889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x160eba572)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x14227c4e899) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 50 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f69728c)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1b21642b819) (leaf 0x4f01e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102a03) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0xb4561234))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2744d895) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x14e8ec)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe61ac32863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1141df)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0x123896))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e638c69873)) (.fork (leaf 0x16629c51883) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15deb4566)) (leaf 0x1e22c457891)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1922a444809) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1111c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15587a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c66851)) (.fork (leaf 0x1ea1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 45 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x156ea6290)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb614c2581b) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043e841) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219431845) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d639c718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14c8e8)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x121812))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c22844f891) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2b7)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee19c31827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x110a1f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1112183cfc11fad0c1681b815b20710bd686982f485ef309c2b6837282bf057c86e42f582be436a16fc2df18510bce5818b01186d0bc654c8481184d0bbe5f08bd9186d0bb6474870d0e710bae61087ee85d32fa43e18af285cf2f844848c0c85cb2bd46878af885c71c2436542df87aa32541eb42db984615b413342d5a0fa145483f42cfa18e177c86442cd934233ec4cf415fa1ae057c86c42c1911a222c09542b7940e281409542038406308a159c9d913b630da149c4df192a1382147cc27139633ec4e4428b95062a246148289871a113213bc377184d09d60af861084e330843f7426f92ea24c44d0407389b6138c0398511027909ae611818f0ace068a134c40d081204f2133c1fd184509664e68cf713a1095e5618ac5025509564ee89d7027d094e64788a084a3273c6134249a1f244220dec1bd1e69091e0de8f32848b06f47984243837a3cba120c1bd1e5905960b28e48847f0594723423b82ca391211ac1651c8508ce0b28e408303060471d4231830238e2117c1811c6d08ae0c08e3484530604719419183223872113c1911c35088e0c88e188443064470b421f8322385210cc00b1c1907de0d08db683eb06846da41f3834236ca0f8c1a11b6107be0c98d94833306646c241ed8332360a0cdc19b1aed06960cd8d7482ff359c0d2817f1ab107ae0d28d5483c730744ae41e19832250a0e7c95915e5073660f80bb08fe04b20e5cbe7174907261d38128838b0c841b741c38efa1dfc61b41318262307a0e0cf491e9606fe4ad8323184d06f679480011e5506a64f789f3186d068e0fc8c22804b307c0968025026506765b38b651846016c6134197958e2b2409541959b1a363c051c6e1014630a20c8ce110296384a0c0ce2f1c6205b63e581911845059e70f8c751c41059671e81591c7d058e38a8c24823b37f46fd8c6d1ba103b66f2811d1bcd002e0058df71bca379c090800b033e06846fb80ed1b4e36dc6e4800b0342064c6fb80ed1bf237746ef8dd11b8a36d40d48da4824336ec6358dbc81db379c6f28d9d18be367a005c1bd01da06846dc819f1b5606746cd81991b1604840b2816702da06040b1800b220e441468d400b801634a20b1c1631a6d06060ca8d4082db06046a7416782da357a0b2c1651add04860cb8d7c81db06840cf81930332066c6e68dcf1b7636f46db8da71b5236746cf8d971b0a35dc090817f02ce355c6ac8d531a8e03b46a241219ace35846b18121034506f60d0819f032637846f18dd1034e37246db8da9035336546c68c571b1d069e6e88dbb18ce36f20d2c1a51a8605046a241a582ce351a0d1c755183d06866d6814d1b5d067e0c9819d1b31064e0cf81a1032605fc0b38d691ad6358c6ab8d591aa6351c0758d448343066c6bc419f8332361a0cec19d0336065c6bd419d833236220cdcd71000635ca0cccd7f028636020cbc165032635b20b2c16d02ca35720b6c18102da35320c0c195030234fa0cac195032e44148818d18832f002c693419582c634d20c9c16502fe356a0b2c16d02ca352a0b6c18102da34f20c0c1810326440c8808d168327002c692418182c634ca0bfc16502ce35220b2c16d02ca34ea0b6c16d02fe440487f8d1482ff002c691416d82c634c20b3c1651a72059c0b690fd21f634420b6c00b1a3d059e0b18d2c82cb05940b390ff21fa344a0b3c00b1a4105966978163983634aa005cc171a3900260048cc1001505860048cbf0015057e0048cbd001505760048cbb0015056e0048cb10015001e0048c93001500160028c47000d05660028c45000d05360028c43000d000e0028c41000d00060008c3f0005052e0008c3d0005050e0008c3b000505060008c39000504fe60e8c19186504f660d8c17186104ae60c8c1d185d04a660b8c1b1859049e605800a824b2a8c005412392e2001a08fc96d000d04664b38006822b258400341139256000a088c9270005043e49280028217248400141098fae001a081c797000503fe37f800681fb1bec00340fb8df2001a07bc6c3000503ce35a800681e31abc00340ef8cca000a076c663000503ae330800281cf001c32f800481cb001c32e800481af001c32d800481ab001c32c800481a3001c32b8004819f001c32a8004819b000c32980008197000c32880008193000c3268000818f000c3248000818b18cc00440c38c560022060c625001102fe3118008815b182400440ab8c0e0022054c6050011029e2c38008814b123c0044093867e0012048c33d0009023e19d800481170ce40024089866e0012043c33500090216199800481070cc4002407f865e001203ec32d000901ee17b800080f30bcc000407785d6000203ac1a7000901ce0d1800480e3067c002406f833a0012036c19b000901ae0cc800480d3065c002406782c60002032c1610001018e0af800080a3056c000404d81a20012025c0cf0009011e0668004808b03240024043818e0012020c0c5000900fe0608004807b0214000403780fe0012019c07d000900be03d8004805b01e4002402b80ee0012014c0750009009e0398004804b01bc002402380da0012010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x94219dc1910675017e0a180b500bd05a60a581b9031205a21f8c1430d9e1b2a1f3c1430dae1b2a0b0c16118050efe00083f08773052c24e817102d10ebe0a183e6873f0a940ba83b9075d0e660a1805e86d7144c1b54395877e30aa1b1c183073d025e5808b0307320e52046c143012e0e4c04642e78e220d8a171c14305c5002600482e689db37f43bb8dfa89d30ffc64d840089af100c62e83fc83b31ce4668873e835705642898185040e05dc0d541d79842075c63881d881a7053406944d5800224b2269c9c9184d13460b0862e8997235c61244c9944630a2263c16d183a1f3217cc00105f113165128c288983000c35f415b82b62a9a12cc259184d12fe4e98c268973052c0b443d387a630a21eac3d518510f661ec8c28892b056c24a434182860232018c141006107fe0ff8c22800b00141a044b782b206aa0fdc1fb184507760ee8c20896b075c6104081800602020e9c1d3184112ce0ec8c2083b7076c610437186e2309a258c16118050de61bc8c2686df0dbc61344ab975a30aa254cba51855129e5d78c2a894b2eac615449f974e30aa097c12f183d04b60968c1e89331d9c60f449382861b2a236c76b183d088e3b48c1e83e71d8c60f419b8eca307a090c0090c6d036e11180db1c0a04746fd8dfd1c0e1ddc6f38deb1baa066c6dd81631b79036e23681f31bce379409081f31bca11b406d819b1bae36fc0f8842d032a07b40d2845f03d635446258d52824337446ea81210335036e6dd80db1b790d4e7f783531fe112466128ce511ad123e1ff82690816101c10b821b186907560ea8c20869b0d141a68128891b30ac5f4888307b5122e07180e10251122661181b90312068a243c67d05d9120e6118183040e080a240cc1f05ae0154096447d9d02214c7414477894604a2099c133183d117e22f8d6483e707cc6f742cf859e433223ac2cf219511b60f98df0832b06546c8442d885a3682235c1b5036e0722234c0bb05ae0a52233c26118ee0992231d0a716d242a20fcc143073607e2230ced111723b4a214cfef14ba3fc21f6c02502790dd678781911e190b8676f8ee11da23b4c7628c911d7908667ce89df1f3d08062228c65089d07d602e869b183d07be12a83ed027d069e1008c2283432ef45db8c36833f114c233844e832715b40d8854a832330940c882e1120e308a0c8c90b183d06062148a5d1851059e1ba8c2682cb200c402812a826f307c0988c5d026d046e2058407186903b67ce838b1f3d002e0b3846102ca06040cc8e2d032207d40f7800b0326067c0d08e0d1bf6383c6dd81a701da36f46fe871b1b1d03b66ca8da901da36f46dd8dfd1bf636746cf811b0e86307a076cdb71b4a36d46e58ddd01da37ca0f7c1ef1b8a086408e8dd883eb086408e81f51bba37d40058e0e88c310d472b41679cd639a42308e5902ce396a230c1991c5208c411f8227886a39520ccc22708c207cc6fa819903ea377a230ce0b03e637bc6f28de71c1237f46378dfa83e706646ed8dd9034e066e0bf8dc0833305fc0f78dc682ff07cc23084630332066c22f817e88c706546c94461885a368a22fc46108be307c6b0869b1ac51186613846108be307c6b186991ac111866118d6300c2358222fcd6100ba358a003cf1b000e3c7222ecf57000a3d6222acf6508aa3d941a58f6688ab309c4bd8f6688a3114460f902b090a40a2228d02905e240aa21dd09d16a6427a167c2cf185510e6874816121d507de878800921e507d60f78dcb03ee10b40cf8da683df07d421c819503dd10e62168da4886b392c61288068867125c0394431830a081c100442f9846082c0278266885b367405e8d9e885737ec6fe878b0f0a04fa0fecf971f563eb47ce8f9f1f22328c7c341f981320232035cc2303f201ac0fe4425829a04f21f9cc2b178221cc5d643f186320d1417c43ed927226a21f5d07d0a3641fa1f3ca010da61b2a1f2c7470e750f8e61483e11a06289a1f0ca1f18510f7e03683dd816604f21edcc2b174a340c5d641c9874607221ebcc2b17ce2aec5d2408387f2020c1ff43d195662ad40954057984e11fc02b836e87971fc461243c9983e1d9407e83c58ee204fa1e0c237047204a21dfcbbf15562eba1ddc8ed059230821dccc5904c50ed661081b1076330840ba820703b50ebe152817504c9017e11c808c80bb017c02e8c22875b154c25084da87571444289813c874b27b44fb813e81fb307c3b280fd0ec10e865108c28873f0a9414e406d852a0a6c036839d854e04f21ccc7870f1230da1cacb0716062c04582813f0f020e463c18c3686ef41f4584907e86e729d453d813e86db097c629826286d705dc149405f80be1a746134367862e10641fd43658f1a1e3c61b43638da61cda1aecc23184e0bdc2b682db06de07e403f806b027900d601a8c21184a1fba1add0cf0c024342167d0c721920b3c5e28c2886af309447f888311ad0d4e5368a67027d0cfe61287e2867b31e40ff433b8e1a235a19cc94f05ca2c2c5878c36866f0adc5d2433586e6309a199ce871d390cc676882ab1da50cbe3b9877505dd0cb6665876a826b04d460f4111945230a2085c10b02222682195c955051d0ca62e98262864f148461a43259846080c63d826686472bdc67b8afa82bb42c40ae90b2863b3fbc2078ff0861741f483f8b15162e04fa184c449194e)) (q (ReplayFast.packedGroup 6 0x802327c075027918867de8fd51fce1882326c3810279192e83b85a70c321926843908905aa41a48384633814218ca323d07121050876740821d1d05174676888bb1da506962e8827482ff3f3c7f18ff8823b05fc08e81a48c8b3dec7c84643966a127a320cc29013a103416f463f9d02083c741463d9fde107c7f8463b984204f41cc803b0be518e682e90708c6f307c05d812c8c6b3aa4758463382f60972318cac70c5518be76888bd1da50dce7f783731fe118b60bd84e08c5724c426a462986920d0c09446279e6e0c0c79c46179e6e250479c450f8a1e185a310c5990b6a166c808859d048a1882312cfe71ff9188e02c80de814f029c61a46218b42414430c861fa0c2187683a90868303060409e46198a8614f40af8549044e0bd411f46178a1a30d2309c8b5027d18467588ec48c1f268c67889a48c1b19e43b8873c8c17307c3b786ef093118262a981928c0f1bcc24946058bfa063c234460384fa0a0c0d1429b853231e414d42d385a6069a2fbcb5f0beb2d245a145f3984212d463981dc8be330a4180840907b10f9636983e505c5018e04a83c10252018c12e43bb8776132a2f7c2a50306172a2f6c1b5025117ae3f687e90255037624e849b025102561d380dd012917a60b781ad0971179615380b30531178e36d876f0e75177e18b8398842f180425442118422085c13445d5960a2c1c09f43f18dce0fc22e7c1b118420f2a2e6c1910995172e14e8c61053d0cf6611833d04cd11de250847685a70b4c16c8c3481bf00e406f81af006117260bb81da8b8f0bfc17c45c591f6237c26545c3840e082c13445c1831212e22dfc1d318fe07521ccc207041604f204ac0b9012a0e622dec2c906ad16ee6158bbf1562127a2dcc717092516de1a783510251044e55b8ab90255043e089810f15e516d67fe8fff063a3f8c7e28fce8b67416483945b1a0b241b2121d04b203e090a2d7cff5201116b67e58fe48b573f2c7ef45a99f463ee229acf771f190dd67bb8f92848309041ba45319dae3baa297ced71de114b62428ec08a533ab4760451b9d5a3b1a21ac4351d39087e10f8e788a33397c73c4515843e39ca281ce5f1ce513de22e90810a6a41aa22ec4510a6a41ba228c45108ba14c4826445188a2416a22ec45d048614bc810445d88aa14b48054455845614a47fb422b83da146c7f041ed83da14647e641ed838214547dd41c1800e11747d24007800e11547c74007838207b411580071e7d07060e08f7883db13d40f685031e0513d627984f71dd913ce27884f51db113c624284f31d85121624284f11d5d121621a84851d3d10d611984351d1108ce10f82331ce9087e114821f1cc1156e1788a9a88772df43e8443997ea257a167cbff153905fe0bf855a834b05fc6f581a50876380a114c17f045210e46f6415d82ba0b3a2a6c15d0a99150e2a1854c8b4f41ec84645a5a0f242322d1d07b2115168683c908a8b3f414c833459da0a641922cdd015048d16667f690028b2f3fac80145959fda40022c9cfeb200116467e08fd88b1f3f0c7eb458d9f323eba2c5cf9b1f5d16267cc8fb08b0f3e6c7d8458584763e0a0decef70379160e77c81bc8b033b3c771457f9d9a3b8a2bbcecf1dc915c67528eb88adf3a9c75d400b80163a522b4c00b1d25156e6f5822882ff156c0bf8dc28ab736fc6eb41f7a1c207da11fd0df03ed08c687090e4844f437c87240db81b639f20f5c0db1cf5002e06d800b1cfd06660f58e6281b7156c113823f0462036c0cc8e2a8ab707ac733454f83d639920fbd0e303ed057e86a815e859f4314167454da1860b3a23ad0c108e9152685f847482bb426c0ae4543a132057222fd09708bd14f684a845e885b424c216453ba12210b229ad05708a314c48244247a04e091a122d02504890c16811830508a240c2182c305207d14c62978531203a11448164531860a40ea297d0070a5b3fcc294cfdd0a373f2428ccfb70a2b3e8422ecf8b08ab07047ba423b9e8e08ea11acf45046908be7a0822e86eb3cf411541c1800e0dd422a8f3b03823d3222ac45d1eb50dd622a8f68837b3c2c0de42219e1208820f8cf0503e1090678081ec800f140c12080071dfe0dd47884007800e3c7a281cee909ef3b5427acebf09e73aac278ce9b090b3a1421ace710467087c72e42299c02069210fc43b086a08cc1148e231bfe087a21ac4351c9d10ee6f484399b7e374a0cacd53032909266a8819483ef09240fb843921dd07de0fb90f68493092421d843921d910ee0fb90f482bb0574857843b214905760ae90b888bf117c856843b2145117e0ae90b6885b10b4855843b214110b60ae90b4848f091c2289034848f0c148214245848a11448194245860a4102121c24308a240ba121c305207908ee11d824303823d52121c45d1ec508ee22a8f70846b08d411d81c11ea508ee22e8f60846b11547b7422f845e08d40e08f50846b11747af422f88aa3db2115c22b045e07047a7422f88ba3d72115c4551ed506f60de822b06ea3c62115c0071e4d0886123822106ea3c5a110c0071e4907c612281f106ea3c520f8c0071e4507b612181ed06ea3c4a0f6c0071e4107ae0f5823b01b6389c11741eb886a394a0d2c1a5046a08ac1108e24834b10d4728419583e210b40ca81ed034a07ac22f42f185e2121460f44ef984e095409f89a7022a) (q (ReplayFast.packedGroup 6 0x18402e8c1e8437098c62c82648427084c10d82688b0317842b145778b0215dc7688ed31d92324475e40ff8e7203fc39b459d801e004c0e4831908de0fe22b1cc2b093e33bc253440b983e3794350811c880f3e744fa8f9e85a7308c20584070b860b4a1f6cc1f039211cc04183ec848f091c2b1422f848e16720f8c1f1045d07ae0f58e8e8b3f036c74845638ac6167a182c56320c508ee1828ff5201d08d611a861704763e122fcc2351f01171e11a8f7e860b0c142fc4245a02609122becb670afa308a164c2c911ea30821cbc34d025211dc2e3406586860e5c32a405180ca01422e4c5c9184118ae4ba862a8c6325f431845c58b8a3092366cc2b177e2aac5d34653868a194a1dfc5250d990e3e250838f05fe0efa0f0c30303c114662a785188e5f0e3c202472d871a1982395cbe7094d1ca649f8b4b13411c9e5f584a4895b12b425781288e4b21e424f472380b20dba390cbbf18551c7e12d817b1841194e25686528e3b4044122471b95622efc253471993f630aa09acabb185504ce60f8133189a04d22cdc59b0b391a661c28389186910d61198435066618fc736406180c21a6461147159ff21c3e2fc900d06091c2e00e8015073a02bc14d414982921ddc60f47098e76330c39e47079bfa37ec0a486a3183d1c1647f8c1e87133e741c48f9e870b3e7c7ce83850e07086461347019f3a328c7cf438993be0e2461345af8b5e090a37fcc1f08fe016c09a46fd93163e7a37dc37720e2415482e46f9984a23dc47084ca8deb25dc5a98b42839f2d940e7434b869625ec61346f3811e04f2022c25d008a098a377cec51db5187e2b1861e83fb07f434444318862308a0efc03b0416077a1cec2a5073910ce2ee8301086518be6138167192e0cd22e3c319071e171a2e8c5d10c5e04fa193d07d20fe0fac19346cd8a4604f458a86cc8dd7158c83046e981761b8a373c56d034512c64738b5709611b960968c63025d135e0df84d68dc70ffc64b83fc8dc330a41ec8c5507a51b76180813c8daf30942f5435d95fa336c57b4037984600dc1ae43e7817a0f9a01bcc271846014c2b68335006e0b6a36ac8e50dbe1cda364c6c918451b3e0018419027905ae0b582a506d91b36001813e853b255c26a4299853a316c14c41ff984607fc62681a68d970b1412e435d80b60d72015c02b004607fa028c05102d11b2602782d703451b0e55586c28d8f00bc01484b282fb05f425946c5817604ba098c131007e04b209dc13b004a020c09e46c397ce0adc5d846c197d212a209dcc1f027602c4099422d95062a24614838d089d08967408e83044a08b409e46bf88fe0f1605d83f883eb1dbc1e2408d81720232030c06103ea309a35ec0470086096a35dc159027d132653f8a87186d044661481110991192e231864a8c43118c33886271f5a3efc7d38620833309247378c231842396c31f81991cee3a2a30cc4630c3111763388627032a185c124845c8b3719c42cd42438c4e19c4121453b88c614ea228c2490c4e19c40ca861708a241ca182c6710609153e124854e8483185c120422f8c2e08ba11ac6170469161630b858483d709240f546b98492066210fc1950492087a06dc24901b507b60ca8617049207b47ef40078492185c0ca80068a5b09240ca852c89e309240ca84f08457065430b8249045507060ca82490c2e07047dc4515832a092428a44f58492065427a44f3832a09242798eea886b09240ca8434846709240ca8232845309240ca8228823b09240ca811c890b09240ca84851d8d15c600585708adf002c2b7454388c6150a0aec46302b91536231854c88bf118c22f453d88c614f22cfc6270b3d1676313859c848b19c412242478ce2405c12345f98c4e413a2b1c62720a112e63888713025511ee54384b0860725041818c2885bb17e42b1847b05ba186c090418d831a12e235bc12903920c7c1fc46b5827a0eac18084dc8d67075401581da8d6330a409586ab12620e82357c3311dbd1ab609f85d5129e2be2315c9550c551aae4ff8a010255106e614838d04d20b7a209c413083630d2353cc2b11062fac25446a59852116416f46a39bfa1ddc6fd46a19b761c3c6de417f98523f1c18e817e8d3b17f40c782968d37175455583228d2b06541248233066610d423e8e6e8d27026c347c2a704c91a360c781a68c67177431946899f123eb4343cf910d0b3dcc7bd428988b20a22341c6270ce241547c48f7d1f223eb47df8fd31fce3ff4808824520a2418433d905d209e0c148068ff91fc63f3c7de86819f523dcc29a467b88c641dc32485a70a9a14f4337c15f0a920bd4337467796ca2bcc4aa81648cdb11bc1c683f88ad32d2c5a1400b849215a433b8e6d0cea19b4005467783d6002a33ac63f1cb1189e8228ac1208d092670f817d1c4106560ca867f0491185e30b8627185119c680d8a89203119be87381f68cdb066406d466b88fa396a01ccc210072154c334c17b03a90f8653d83e08b93081c2e446678c8217c409e466597d22aec5d845798af2159c5a14663862e102426b411982322bea330c32108de100a32fcbeb0bfe100a32ec7730eea30da088ccd10221196e05186df05bd0f2660f813f0d160f2232ccc1f0ede1bb424c454b8ace152a171c6f105c5195e59a84a882c32d3c0b0465585fe194e18d82f882330464579465188de) (ReplayFast.packedGroup 6 0x1842938ff885870b0c25a480d957a18aa1f8c71707e119965e186648dcb02ec372480b901216aa22dc45b09a1202629a85a8900f24c414e480198560d6c24f472598562f0c39244499f8a1f32223cc250fdd08ae2238ca9089106560ca822b1fb610a42d747d78bde0f7a3e1cbd9094d0926612824918421fba34accdd0d2903ce079873a80db020c03644479512111a224ca8908911e2622f866e8ec319fc541893f13410bce54b8a8f05e51c2631e813d08333fbc20c8ff08d033e247be8f910d011a5606a80e50d291b3e0a683988d633fbc7f8863d0d9e0dca171c6d305c50f8636d83e08cb3107c09e43958c020e52257c16f095d02b660f8903015911b607280d703ea11b4665865885733b4415c8ed28d2b175457e8323129e1f0c09f468397e2073a307c7c3064507be307867903dd0d6e0bd835a8cf72a0c35846718e121cf433f81d48c9727ec4ab8630806300d40184617961a2c4c61b460b8232182a124c2491849167e6138251199612fa2a4c5af032a149e18e8fc488ab41a48388788886b152417a435b8bc22efc26d42499856149c50089ff02c907f63b0835b03f9090e1ad864a823f1f5c08f8434832b1d8408f87d70b3e090c30b81950492115480441bd8ec20d6c0de462786b619ea310c76106b6188230cc35b0ec21a0a27bc7d7023e1a52231c35b0c3111763eb811f0ec2167c22e442d8ec21f5c08f859f08c6092431386710c2e065427b842c88a31d843eb811f0b3e11422d4c7610b5116463b08590860f1d84183421f823e087a0f6c761023e1f5c2cf81ec8a5b047c3eb852c89e3047c3eb84f084571d843eb811f0b3e08aa28ac11f0a2913d608f87d709e913ce08f87d709e5047608f811c86671f5c19944858fae047c24245718fae15c2005c7d700163a9475d415f86b6057a17ac35b05e91ffe3b08fbc8ff31f5c75147f58fae3a82299c7611f7d149e615817b0a4e14cc61187fa8a67223455d856d184e18ac0b245278a66149c55d87f50fef178424f47f589b61b323f9c2bf0412076a269ca830cfe1cda24cc7490e9e134a196c32d093101264ac8afc806301240184613888e31a4227460b9166184a26fc0af025d0f260b184ca8383122c22240ad983e1c34549860b0791029e26f80a709b602b426f40078fae1d8408f80070b521c040e0466f86b6153433747f1805a00a424a47ed96a612d23f5c52f03e11fa655d848c8fcf30ac5e087248fcb012c01986f28fc3063c2e547df956215a23eec17b0f1d1c067c387011f1115be3eb8ea30add0b8676582e0842730ac55d84aa84230844109811a857b1cec662873e85730af415c813c8fb70d2c0b1844508e61c3460f47d9900206cc61145c182e217023ebce97047a3a62357cebd1d921aba3eac4e318ee137a3e9c14f025d1f462398c1e8bdb1bac83a41b7836e17b2132c39f04c91f3e29882408efb117c387877c8f9b16ac2d74265873a04f404f82648f97253c12847c58802318420142b19da20ac476947c19d520cc475886ee8f7f05ec162869288971134650844a8f7b11e406c844882d305cc0b447bb984e15b41a3836e8f73170c0eb435d8946122a119c11f183e37943518232845308a408fcdbb02c636f208ac115023e0d723dbc5c71f2918b62a9862c8f6b116406c844a8f6725f44bf812a8f6305ec3a347af8d660e723d6c12901720fe23d5c17904bd08a6114811d0d46379a36ec98d131e1cda35dc41914ea1aea039c13d060201ca1e2c5fd0789001636e8269000a04f235fc3210bfa1afa3d4c40d016213a23d3cc2511ca1242002c3ab00091e9605d879e8f4707c476d8eee8f431c3c82e479f87f232941fd479d82fe1c3a350c2690cc60ffc058813c844305c426d41f18b3e07c20dec59f0aee3b2c0de8edf0b0a3bcc2c68221060e171c2c98f950b363eac2d08fbf0d421862120c59f04811e6e2cf82208b07167c2c147998b3e06f2003c59f000d07062cf81c08f2f17740bd84d91966136a1fec5fd01660ff235dc6bb02790c3e18782f88f2b2aec5b28b428f270ffc1fe82f1037e12fa325d069060a41d432585a720ba186482a8377210d1e460718055006118d60c7850a8c3f100c02083f88bff17fc255458f950619f439b41fd9ef63e5c0fe85871f7e163c7e985931fce166c7fe85a10e3a187c30c41fd9f2e07f2055cedf05c2118431a40a9815602a4270478f8bba09723c6cf9d13ce3e7a3c4d083210a0ddc82a85b0877f41f483f8b17077d1e1e7ce8f9f01da19323c1c5650a151e0615282628eff098c12f82c901461cda14cc2a9054630d20c3c2a5030e0a623bed05d0c8d0e967ce83a51f3d1dee613857500b60dba332c8730cc91de62ba8c268ed70ea425447698bc212aa3b3c0bb08e60fe23b2c7810f0e0c2a2cfcefd05923bea06dc59f01b61d8c73b40db81b63a3a3b1ce811d0639bc6438e6c8ec33ed41d48fb2877f41f41df907e8afb15f43accb65184d1d5e61383130806023c13b4755860213623a9c70d183d1d362f084aa895f08dc257818c8e9730943fd474781420b1412e87459912096a188c31105f11d0e61181b103451cce613805b08f20dba398c20d041230d2249c6d30925009660f847300491a867e990871fce41d47fe871d0dd5195672d851918423a2c746863f1cda140a030cff91ff610a47ed85aa80bb)))) (q (q (ReplayFast.packedGroup 6 0x5ec3ec8725058a018c1a583610c5210f45a182370f8a2d4c3df83b10fe618ec20b80930821018e6138c2b1576309424687fb18463144237857b0ac230842be883d02f6201440187d90e4a124c16280df017e30ac6138abb091a314461080df08de15ec2b0817b0e4a0b144be87b30582085c3fb80631842037c613846f02f60b1406081f1191208dc1e0825b0392204c2ce809b0eae12ec13f863b073212da0f8cc2102f6309c16287bf04c60a9414c863b06fa2072031c1df0762076c40087af03ce079422083a3039a0f04031871707ce0a5205fcb4316a6077c1d881db0fe6079c0f281f1047a0b043df881f0c6218ec15481bf04ee0df40488c35017e13620f8cc2708de085c3fb87af09b20e8c1e087b907bd041e083834b0c522d0c11b8b530f7e18cc77381df07623f1477787090c7607c440a81fc820f4014613846f184218fc72d8201071a3f1477383071dde07c430c82410a6214a41998503081603643de82d70176041a40ad07d0a4641fa083c10702711ee6189809104ed104626c841110291ebe10b87f70eae0e7409e809b04b51bf616b81cc8387070c2ea46898a060cca340cfcf1fc5186682a86890a663f4c7ed8fe70b32166c83486810c321ffc7f78ff10c7a208c53d83be83df2a0c0f746558cf21752293c9770a4d16a664482968a5f08dc0c4846889ab1df483f426184be31c413044a786663aca249cc21106618fc61290051cb61ae406d856f0ff2374411486550fea3adc2bb8fdb0afa423c61590bb157612343928ebd0d5e3aa43e083310b063bd43cd82350ff639bc4028503066614a429781f10bf220f482a817b094e25dc10c880d0dea17dc5a1858b05822d3c3fb84d909263e1c7ca8fab0a6616447b98f7b1f223e9c3ff8fd51fce16642da859b0e3a1bac313884120b9129e2be8c25107a415472d86b901b61fe46e882290caa1fd475b8c2b157612343578ebd0e4a1f0477a879b06623aa461088330c7e1fec7378503066614a429781f10bf2201440187d90ade15dc2c18235217640148348fdb211e309c7c4846f1f2a161c34485330b221ee42d4888d118a233c16087b31dce24c426a8b430a6206fc5a982410d021ffc7ea88231fce41f483f8599162e14942918adf0b361ac425386191f8a0e3450e861f09a620fa2d4c57d200a309441987b91cb61ae406d856f0ff2374411486550fea3adc2bb8c2b1576123435785831d7a1c943e08ef50f3608d41988ea9184218fc3fd8e6f0a060ccc294852f03e217e47c48f950b0e1a242998591184e3144237883d02f6415440187d9150642ec834908f093e0f6c3fb8bb517762f843d78803150640147ed908f16a62d0c7b9897d0f663dec25c86d31f221bf47d387ff1faa3f9c2cc85b50b361c74375862720ba1c3c03085a90a6a090477385308f5f13644218c2b15760f6c5f0849f17762ed42be883d0fee396c35c80db0ade1fe46e882290caa1fd475b8577091a1abc2c18ebd0e4a1f0477a879b046a0cc47548c210c7e1fec7378503066614a429781f10bf23e247ca85870d1214cc2c88c2718a211bc0bd905510061f6454190bb20d2423c4be87b309721b4c37e8f731ef63e447d387ff104641fc5868523102e1ebc40d484396862d2442182a5054e1e1c7b98f7b1f223e9c3ff882320fe148c56f839d0c621acc25c8816908730ac5f08e5b0d72036c2b787f91ba208a432a87f51d6e15dc55d848d0d5e160c75e87250f823bd43cd823506623aa4610863f0ff639bc28183330a5214bc0f885f91f123e542c386890a6616446138c510afa20f40bd905510061f6454190bb20d2423c773853104821a043ff882320fe2b7c31884b9102e206a420c70f00c216a429a82411dce14c2249cc2b1576201440682c107b62f8424f8bb5100612e40b28493017a123410b8c210fb22a0c392846f18a20da440b83fb10361acc049839c907f0e640eb46fd8dfa101c47087368f73396c35c80db0ade1fe46e882290caa1fd475b857718562aec24686af0b063af439287c11dea1e6c11a83311d52308431f87fb1cde140c19985290a5e07c42fc8f891f2a161c34485330b22309c237883d02f6415440288030fb242ec8348fdb211e180410b84a7111a231446782c10bc21ecc773893109aa2d0c29881bf16a6090426c86810ffe3f544118fe720fe166458b85250b361ac430c8fc5071a28743e284d30f7120f661588050d9a203c4be82c0907315a45a18b5309b520de60f8de50d461212419cc2518461fea418c3330a5120be1c683dd84d20f72203cf9d1f3e101c4f88c368fd33fbc7f8863d0d751bb63f48c2a88db1bb4236482d88ea0bd235dca7b0d7520ae7d387ff1f9d0e067ce83811f3d20a634087fe8fcb09dc3f283fa904f3e4431048239fb63f5441143dd88060ffc18983dc904b3bbc0f848239fce16642da859b0e3a168437590751043421c29e866e903f098c2c085ca903b0c4c13b415382a630d240dc1db04b6079c0f280a3052e19c405d865d183d2066610820b005a075a40bc2c9100a30ac55d82c102ca127c1ed83bb0b9a1b4c1d78bb517c20f9439d80bd06ca04ba40ac5d91869204e18c82f8902306441dd480f955215a227ac4f50481187607080b70259118e30e84628efb148c292813c83df09540f7452795522d942b444b58efa19ba030cfd11fc6) (q (ReplayFast.packedGroup 6 0xf464bb8b530aa61e52199c2290a9e39dc083850306660f4475484f106621faa22dc1790a261372089cc2b177e044a165c5510c2a0b2c22d464d82f61b2a089c113093d0e2e1c5864c90af0cd403f836e8a170c542854835832220d242ac2c1093d204e1d1881290a702c40974851860e164a427c18909150ece0c1813c87070e741c18298840b06c41cc820481db02fc1d9838101da0ae43e7448985ae122219fc33f1cdd070e237805b01760b5c2458138833730ac43c8bc3027503f60cd80fd0385053e60f8149029d21362fe884c82d308dc0b441f3844633640f9484d864218d2425c09b01a5212609483c102d11c9e61588830e4d211e0dc812900b209aa10ac21502792116245844c8e371c6c615484385ae09aa0dcc1bb03712106037807503fd20d60b6883503451e3660f805b05ae1e3241fc185040920f64e289c1106520e602c862e83872c0458181c28ddf3ac4377882486f7095c14e407d80fa021c1bd436d854a0db23c6cc1f08fe107226fc4df20f9070623c81c0837306e4094436d82f20db2252cac30c5504ee2528d0f093d036660f80d9183e0b5c05d8473027517466158aab091916267c38c270b1a16247ce8f9f0f1a3e544f285c70ba21c5e76d871680cf04740338de690672bf466e8af88fe7171c3f940d595520352413c6790ee21ce236ac7130da9053e0a7813c90471c3437248218566167a40fc6790e712076615888317d2084a40dc017002a006431d48179f5614ca23ac97708e915263e784610f2507b60f685488493092401a4201984e3dcc10c8f7b1f5614cc10048138686204a40acc271f0e08644044801817e05363c3814d074907be4bb81ee8cd30b14334445b8bb2116a118c23103ed1ffe0df89590ecd09167fc82448ff3018412246958bf23e52257c03b03ad124e7fd8244877b124c1d241b5836a12ba1d9cf7d1ee61e6211fc3b3077a0ffa024cbe70091089e113823e81ab1a5406a406d85ae02ec239806c87431b4c1d046d5950619cc36a47f5823a140a3f9cf950f8f3eac3ab47c1a0be41c4844853d02ba08c40fb882d0a760b5484147bd9ee61e623dcc09306260fea1e8cea91d62146c1e847af92a618c23d6cfe91ff91e6e05d81328903122c240479986ea02fc2e082191f1214d217ad08305e91e4e75484f106621f3a2c1c0c702c911b62368c1e846b160c11a47798f3208d22c2c5830b0916463cc85848463057c118422782be089a299c5330b211d962998fd48eaf14cc7e941eb83d61fe206dc0db0ff11c5e77a879a8e0b3a343fa46fd8dc61e4a0f2c1e51849030611b80c08c3b187460f46e583ca309234fc7f31841160620685fd071a11bc0598321080910ce00e80190865152e24b81b10aa6152a033c5811849019624d806480a3019c028463193fe18c2296c05d183a1a7a0f1c1bf03c50186030817e848314b412046bb84161092356c0d90e0a132a30bc61720fd192e33c81d8806b309401a8c2b07ae192c4468164861b0c3417c405f8132017a341c7c70d051a2626a90868cb306bc0d6812889e713cc12044d589aa41f226fcb0d20fd052660f814909bd18ce76d87ea872341f483f8b1320fe0c2c3b28b0d0721189e4d38cfd133d118e2d084628a630ccc28d452d8a5a0cc429846218a7a0bd230cc1db189212ca0ccc1990fe917067d487fe85532d2c40188050f660aa22c0c70d11fe07922b7d0050c410d9e1b386588ad3308c737863f000d139e5a788f308f5138e6fe814f1bf511d6558856885eb057429d815f08ea08c417a81f68977138c63984dc82a723ec265415182a2054a249c1590f0d11a632e82bc88831bf460f4137826e0902212d07d20fe0c2c2928523084910763728c1e882f1c3c3848ff8882b2c144a78afc88230b5c09640d581ce035407286ac8817148c27143e7a0ea189c2d3905d20aa0ddc41042c384120b0a0f3c30520e904de418853081e703cc39b40e9837e1e7a053ce5b1842308c737863f0d1100d66158abb0069018e7c880be806b30840318c2518560d841f381370ff6308c2ba8c270ae631ec40287d902f603a42fe857d0dea1f540f387f3014e13ac288823d058211942e085e500020eac1cc80f9006a075a1f3c4fd00c507c64bb834b0ca2309a074c063184a30ac1b08c2102f603a42be87fb184615d46138977157607c209bc17b0ab2176426d40e98afa2b0407486f50ff604da1e8c3311db50d862be8ab10ad21fec4bb813685530f445a142179fde3fc420a841d186908066138f870432209a0fec38d0236100a0f8c581107107a6779879a83cf05ec615849f0fee0d6c27384d883cb21b447284ca82df107c35d41378ef2308a083ce8b0fe903e60e487ac81d32b0427385630bc21362060c16f0319018e610857d09260b146158abb00c63094246872502f620343fd86f50fb220140b28c2303b6075416081e703ca07a410b87f70182322412d8297014603a407c80bd0b7204da060c469052a097460f80bd014616e205fcfa70ffd018e6158abb2176308424982c520d23f6c72d86b901b61fe42b7857d211e309c7c48c25091a1c9475e8ea906623ad42bf8ec91dbe160c41e87fb20aa1f646118e6f033205ec62887f51ee61f042c28ef50f36171c7ca8587012a40140838c2b157630942498c270ff6308c04a846f0af61584610857d107a) (ReplayFast.packedGroup 6 0x140a126c18f0bd1092e126824b0b7d1d6673b810689ff0c4c3ac4275986a2c2413a41479d923b7a069c1470846034a031cc271f0e086403144f989f213fc0d148f18cba19c214fc347053d22ce1c688b28e831b7c3a0447b91de11ea199ce6f1846308472d833291db07d42f94505868e221227ec4fd0a0923ae2648826905f02cc1cc40fd81fa307a3c0c39911711dee30084aa8bab060c10388b885cb1754172472b8e5630aa2f9c8e50be50c6e613831b0ef517a6611857503450d2e0c485e8853f0d2c407404782da22e201fcc2311720e6401f8047053d010661188b900820e6220ac41518550cce31f833282f305e43c047d388de20ba3a6c6010e99181e2f0813a8be71b6415e43b3983e013c3e940239846082c2f98023064908465038606832f2b240cb82b70c0d01d610883b280df01d403788b8911f308c105888e90270bfc409488588de08b2186cc29071a17c217ec2fd0619205661088e90cfa2054541826f0bd50c3e3398728831b0bf4187417382e60632205c3010815210e61287ee813b30a404e888480d301a42178268814f30943f7406780ce029a35bc5fd0d6d06ee61181bb00aa210a473cc230b8622e201bc037184d201e55e88069173308c0d38c5104050a5e01f8047052d105655888b886a72d9420a418186a6000c0c04113985627fc089435186a200c245ccbc111710eb617f83ac91c7178425548df9bfa053c6fd48dd8fb215f467384dc91b7308c0d782d700aa120a46ccb65009116a6614838d10e90a562d4829491af032406381648a0b14140d1472b97ce1cac67584a891ab04f41d584ba91a730843ec87fb0be6170c61148d18cfe269a467c87911ca173207cc5fd01f1024e044809309b100265b9800887cb28041f248cb8aa60daa462c61b1189231e36882bc80132a5c004468d9846159c34643f387e626a23e8c1bf12b21f12225c1630e1a1f4422548c588e20482010c1d700420cf2460cc29071a23043f787fb184630843ec8553118630a42ee84590ccd23064608c28918730840bb82070c3123063f787fb18460e3422c8641003221a245fcc2b0d561c9227bcc2b056e0f5a12fc5dd04bd047e27b811f18410f2e24884cb1846064402d81a3079606cc61048bd8cfa23a43a041eb83d63a0406d86b91cb639646428e8287670ecc611414f8eee053a423c847184521260dc88489177059461240ed81da309a1bdc0cb06f51ab60b186ac8b0703242c141f9847207e2443c0c702c921d64438c288cd32f9c33448439086308a26ec4dd1845213643a8c228d83239436046cb91d21b2a14ecaad0539058654381608f8315d442646218f821882403c9f9100d22e661584ab1a0a127a433c867184105a6251816883e707cc60f46238692188a252c9ff0949139e5de84e6830306047f7472b8e5630aa19bc0c9019a30ac5f38336916f006400a82148e7717f41fd45f596ba17d2338c73b059219c23cdc79b183d22c660f82d7116122d62fd85e70e6122ce13487c483f302e40fc464f89c2193c0ed402786f2009c1b748b1983e02ec01248ad991209723f3cab10fcd16fe2df8c208daf1b4c36b485590aa30aa455c877073922a6613827718a20de209dc13b18551e9e61288790f4d22962ee82ff10dd228e84190bb0f11228623b8608913f02641e9489d813208e412e489ba0d2417c22a907121121e2244cc899184913064ee84c09133281c5028164809b115c22987308083013402082968a1f115c229850e89770c0425d40ff933209544cb80fe8efb0a9410384b68eab1df43aa813c912f0a940d5489582f617743a287dc86230a9c18841819fe218f40c0489383623082448c879178212aa327c6b30c9d1cce61383470e65223e02982668e6715b43994845983e11e402d81308527125c287829289a31854268425f813e097a188c09f04b50bee17d831087e733144d2407389560fcc2f080729047208c612451388f221121d9c33d034e014c1d941d398420b140bd851318fe074a41ac83503f731fc0fd4887813e221620683d48e4f30ac3938d0b0d4d220660f847f025d098604f826090ff309438687a6853b24cc14e487d9ff61c3a43dc029004604ba43bc05305ed0df61be82988cc7308c0d885670cc610bc0c244af895e04f20c2cc23073204f40c281fe8543063c16b82a0840b060c10248678362219a43ac2070306069a3fec1b10ffa308a439cc2511be23dc2654871984606c42b684dc84c70afc131486f82f60eb2310d06920be41c422a90890c411226611856d00b61222025c04b007e0ffa055ceb10d5e3b2c055486d80360054058826907fd21ae0b1844490d330842a9817b073206c430c48678aa61722432c5fd08090f160e483c490c7309c190846f0ef602dc3144861983e02c4274804b025d0b0e1618c208cdf14f4337485f8916017a42ecae120d121664cc87388c2f02541a044f39d7a13ca208c61720f902d660f80b50821186630c8c20909304a42db8790902b2a0c17347eb892e0eac316434188ee2122112cf731029087604c8340842b3a047418225184211f4611821d04291c7e47285dd013e1b0616488e90e3d01c661588830d8101a6034807103fd1b2e61082c902f60752334c6010176020a2a8c23d10f20982289c669184100e661082c5007113761058053067905864778bb902c1))) (q (ReplayFast.packedGroup 6 0x115c0268c350ac2099a21fcc27068e00da21ecf7b120d108e472874083bf0b140bd85530362077a1f7c7850db21cd21f4cf7d06e9079648081e487ab159c31a43a19842154c3594013983e3794276801287273f6c030438b8f0e1c0a1c0cc2b140a1a9a1b8c817039a14ca18dc5cf18461f8c3fe8c2082a71c34470815285db30a4398804d08460f52157c3210bfa11fc3d24261854a1eaa124c2a704c108ae736847c843b1f1c3ab81cd8e023e420b3c167193a0dc20e3c2c518421fbc61240898236179c04441a581720e4c10e4101985228041d04089855e147c0d24087812a04a2009c4a70cd61462008cc2700260044314831a807f23a461085530d9500c61cc81c70602024426c4029873204f401481d6805f02ec3028c890d39003661281cd1dce1fbc61083a7074600bc1a0800d02f60402017d08f18560e3461487630dda2aec1d487251d521fbc72d86b901b6051c2b88ebd066215fc0f482351842022416b8031111a08f48348fc52176016c23f8f730ff6171c0cc83071d6205ec76287a31ef62434080852f03120fbc1f483950b96068c101803f1fb641541538165049200bc1c084d50c56021c7c482771f2210f42b741cd8fde02241c68c2905ae00c411e8c2b0dda0ea405d888d0746016c23f81c3027214bc0c4843f07d2172c1538c210ff6068c101816504920e64406808704ed04063f78c2101120e3461482d7006208f461586ed15760ea439285ef074e0e8c02d847f0c52072424581410f22188c0e682c10c5618c4498870d0eee19fc54181bf0c4e076439e827707160b24051868e81130e9c1d1865918421fba018cc2b15760e346148031184a1bb43b586010a5e07240d78c210fdd00c661282ed045610f46158abb0ed62fa41d484a9071a30a424f8bc30a5e0724018879101760a540c1805b08fe04e40e685e107ae1b3438681010eee19fc42181d918420b240bd86bd027a0c4c3dc80890fca0f4426c42ed98562aec1c68c290746122c61286ed0ed61804297422b98562aec1c68c2907520e9c02d847f184a1bb4392876b093e18042f080bb039a14bc09c862903921e4438687770456040433f82ed0e7a076461080a305921b040bd88ac8d9b0e3461483a90d991d8e612838d1852063c16b85fd0dda02ec14a42298452041c38287630a05068e0d18c2280eb01d461149238fde3092490c7cf042a20c248fc53106621e8a48ecc1f1bca1a8c28a491b820e19d408e43e7860a0f9a395c2b70e5510262378019062622ca03ac40d081201d248cc1a105de12aa48bc8310cea14a2362cc1f05ae1b123a3c3191151199e2ee8746870f082c10387d2870730a41c6866686fb0df41c3839c86fb0df41c146af91a61aba48ac50310610ca661a82990651244e614838d083617c4021813c92233af41988ec50e2d19ee33d8c28823b047408387050ec61fd223ec90b1cee1c1423e8e5b0fe9243e28d88d30aee1abc487421f9216087a3abcfad0ead1d967d687648a673eb429945f99f561d922c3c5f90b0d24362fc8f968b8f171c2c349078b8e3e5a412cedd104907ae0f58eb4920b07ac75b400b83d6002a06dc0db1d69234e06d8eb68a37036c005411f823e146a294c11f0a51146608f8eb2845308a428c454f8452153a08ec11d0a3122463f788d2831731ec61381c5031618a2011c0231841088e1118c1e8dcf1b9c61144c5898a308a258c891185505ce11b817282272f3425840cb8196044a3f3c7e7185523f647e8c2a877306b41dc405f81c2017a443c7ef18490cb61968c1e819b032406642e394020b8a201c40318450d2e11b834a86a3038c1a8480792fa201a3bcc0c9110d019e73781eb03322414773877903d224340338906921f07a43bc490d9d6e1aba485c11d0a9d241e75b8eb305c1051e75e8331028d24160058eb70aed240e15b86a691fb2aec038482391fe208a449c1eb1d52002c75a857691131fbc449485f836a1ada41acaab0ef51e3e30082128097307c058804b025d15260d68189040513ce6128a0113fe0592278cb65101d0ee60c583b8888313c4220405f8736017a05acc1f08f202d222ecc23032205b441a40938602024c1e944418a9213ca05acc1f00b602d21fdc45108ba4212090c56b0241022e045864e8513307c02d844081130c4c04483fa8117022c26d408d88de0a24046862886f7309440240cd819a0adc1bd47619fb605fa399c76109651c9e050878e8bb7307c613873300b6110418c848a8b83307c058804b026507fe6118731036207fa29ac0bf0b821c0429a44ff9856281c39344bf984a1fba171c88905c5109e5758aef097d0d3e1a7885f0b6d108621384210e6113462ed82c708ae1342262c05b05b5100e0d8801f0036005c2b3818487c709a409e84ff080507ee5448670834707ec0d1436f8b0e3dcc2e3425d8c52144a0cec55302f60974051867080ff15f45b38b65033a0cf41b78c23066a01fc1cc437f86fe0df20e2cc2708de07121adcc2907c61314181835a91f323e40cc874a91f323a4612431b984e11e418d48f5984e1ccc1a3847900b601fc17b4345984e0c641a2836e88fb308c736847d0eb112a630084a8853b25f414e42238eea2a3c11146e783621b9a468c30311a123ce2f0881c8bab1754611407b863201ec3e2458b93721e522c3c5870b161c047ca45038452) (q (ReplayFast.packedGroup 6 0x5b45798119021e078a058cc1f08e6064431b4043983e11cc00d80b1008604ba126c14b20d220ec0788923184206cc40180ef119a01740de9055200a064447290bb09ee080447e824d0d5a10dc55d8be911c606f4614838d0be22d944918c21183e11cc0c886c5114e120c0a7810f09520592126c05d0322307c2398636848730a41c685f1183e11cc217806b0d3a04f2100cfdb1cde379c4858e77123624144918c210c7e396c3fa84a705c23b9c0f4806718520c747e38abb183e11cc75e841d017618dc36284831d8a10dc31a86cb0b0e0c1c2c9859b03e2423c02183bf0b4219bc84390750dd61c747fe8fe7043a3dcc7bd4043802a010c20d41f198520e3423985370c2a186c217826712261d34247414b924630840d9880301de017441d81bd18520e3455d8c1f08e6064419285c30bbe052a0dec191083a1b54401851c82970c94103820b183e240c43086a107320eac27c874d097503c60788c2a821b063c2ba81a281e303c40868bc1106a09c43a48cd9029630a41c6883b032201740de814b01e233643a484e7021a2ac45a588fb121225dc258852717b2230415984a902ca24cc1f941bd984e06cc07788030d86120c1c387d305b623743ef82a903e212a2086c83b1cde002c078875d1bca242c73b891b120a15dc47f86af029630a40868c271ee616147c48ebd00ba064466c87490fde396c3fa8c210c7e129c7629055063a3f1c80290bb036603bc4018483049a3b9c365906903d2161c34a8f7b09ee0c1c2f78f911fb616547f3859b1ffa1c7437582010d46239446081bd068e22144134201a11e090c231870f20fa41fc3b08b171001043661580f10d221a2c4bb88ff1d7a20ec737875d1bca01740c8814b185233643a4875b0fde396c3fa890b1cee246c610863f094e3b1482a86af0d4623ec484838d063a3f1c80284e70366200c2418ee700ce1b2c0f48587060e2aec5b290bb09ee3f6c2c9859b037a17d448c8a7f13b2056c207810d09060f7c27e824d064a109c1fe820b0ed22352086d069021a11bc4e187c506d2117426e82e515e504368478c2107a230a41c68f870b3e1a544aa87d102ca11c42548459021a0802172c6010fa506f67ed8de518520c747e390051cde09ac46090691ba217cc120830b1efa168410e8fe71ffa1c743759075210e1e24841907120ba1c3c3de876081e303c461541518e0e0e2a078c15101e22f04138814b1076017407788030d8606cc6148c27178209c40c8818b983e11cc1c680bb0c6e20d4374859d109e239a0a8c97701e22f045a5814b18520e3460f84730f6a20ec0c8805d0ca2054455881910af2063c0d1415183662d9446680ef10061b0c10986010cd2012c1cc86c509061ffc1018635027a05b400182e481e330ac3f78c21036620ec7378de711ca052c614838d183e11cc0a8818b15761fbc72d87f5121639dc48d8c210c7e129c8348f892176139c82a8f73120a1ed402e81910c3a0c747e3900500160bfc84788cd01de200c3958ee71fb603c423088f7120220745db8407037a137c264850707220c2a17fcc27183e10fc1a3813101c622820c5c05d032220ec0c58c210fdd054685d84e71ee620ec7378de7029630a41c68c1f08e61ed47e39005032201744bb865115761fbc0d98e5b0fea0dac83488cd01de200c3958ee71fb60d9455d805d1076052c3288191100603bc39588cd03660f443478c1f08e61874071847718520e3405d86c5090605442e1820b07fe179c2fd874d0cbd05463da88e50406099c0c4856b0aba14e4245861300020bfc22b81650da205421b2d08f0bea03c440e8be9176e240445386c50cee0d942544391872217ca078d055063a20ec737800b1bce242c73b891b120a15dc31f84a705c216140f485c7060e164c2cd819111ca017475e86c509063b1431a857f1ef608747f38ffd0e3a1bac231830b0cf21af4078465f809a244a1b5c1b307a2307c239838d07be13f419288d710060dac2e1820b0e56177c32f886100e5177e60f80bb0d8a063c2fe8865052e177a328c7ef1841062e60f84730c3a062c00886588297239436f86cd19b21d245418423057a22f4075867f184202540e98c2b07a2066c28e8c270752052c31486508ccb0d1c45044f389e61992366c05d0322107436a88030a390876486821c88472a0c21143eba0fa41fc26f830b162623aa086c3eb084a206c01d810c8d973b9c2bf451d98561aac0cd40f1800603c4134851c8d7b2a2428346a78d8e244a34ec91310a51a3e60f84730322017431b451d8cb61cfa0a8c2bd0faa053c28e81508d0f28040cd45e984ae12320c5cc27031617a231ac7850be514267ed8fc71ee6171c183859320d23e1c3db87c71fce3ff438e824707ce1c3c3b080bf1f223dec77387a28a0f03c440f42c398562aac258410d9852043416f82c305a2046a16dc1b105b50f7e28385090345024e0498c2886c718041b183de8457308409481b70071004e11580128c5713cc5d840139cda308c6f28dd10d46145400941379d7a0cc409b45ef8d0e1d5a2e5c3310ddd1666762857f86621e8a2b8cea9123d107660f8473083915be7be8f8910523e447e787651fd216641178ffd1ffe10a4299cfdb1fc5147e1ec86e107a6028c54488e50e6d1016134838d080913b63d9872889532394463449f8416014c040447d88a6) (ReplayFast.packedGroup 6 0x239c02682de814f029c610404b811a0094041887903661fec07f870d119e175402583870fa622e4029816d031e045c05e80bb0446054c2738977157617dc386800916ca0ce461b82ef15f619dc58881f5095102363f780250e1a233c04187fb10f206cc55d80ff081e04cc45c818908b217541c6804b02ae1d34140809d011a110c07a881a82af17541c6846f0fa6014c26e803b022e15ec2b0835f06d202f405d849f0f8a1ddc0ab811b03e60b443f6858a826711641c683870416081c3a6809d0885009607f8abb010621e460f878d051203a402d847f05ae02ec0b184470f4e30840d985d5022e179c2fd874d04860da401288b2822f19b41c3836904cd03fe614840e81d3200c402851c81b30ea42dd40838fde30840d98c2712ee03644728c2716ca2aec02588790f2a020c004870d0bee2d3c20384a902ca2554128899710b1020e6138b6510061e5408b80d911ca308455d804b183e0b5c05d8473071a05dc01280830c0203a43888163097219dc099895504a22bf44cb899913ba04241f784ee81d32aec6138b650096239406c81170f2a307c05d8473071a0b5c0128083200a180472d86b90a36374411488d30aee308431f87fb1cde140c25382e1081e05dc7b985850432379c85d831d211e03a40df894f11660564158842b090a06f428440e9984e094457e8af3021203fa041cc1f184e03a44368083132e266409e815901fe09540b183ef0265009660f8c2107a2082c43d8025076612cc0b180e101c605c42548129000205920d0c68702c9045e614840e81b3309c4bb8c270f2a2d4c1568abb009621e4461840f08b217dc5a780d90bc22edc1c1881b01ea22c4004870d0b8a068415981aa81b321e455d8c27169e0e345a988c30ef603640a98009157621e42038117151e2462156cc29081d03a612c825105e203a20d5ca8f04b1069e026865a82ef0e3405d847309d2170c2fe876705ae063c3fd81b3064a069c02785730abe13ec275844d02ee06ac156811b0bae15641b084e0821f02f437886e302ca170c473826702da15f408742439852090c133406b832221b402d8267111e01ac22e85c307c6135c5794243809a090a02ec0e71011012e43c805d0096239438684ca889b0e3423986a08887102409e42018882089202ecc1f08e6017443c804b11ca0f24100443b82fe1e82155ced305563b4221cc01f003a0e2a073c0cf01a20e92072c0e501ce0e92213c015002e0e2a211cc2b17d20b0a1bacf730f7a0dd43b2439387261c3a20ecc291f8e0c743e6428d851a0a440d1441587321cca1aac41500ba1c340b18354882b052c4728c2b10f2132a207cc2b1576200c46b88be86d711bc1b5440798561dd43b9891887bf396c35c88d3184218fc6f287f5094e0b8428d857718520c747e38dd1106e06f411a858d060e164c2cd82ff0b4219bc84390750dd61c747fe8fe70f8e3dcc3db439189ba22ca1b5c34706110bfe83e907f05fe0c2a1b2c5310afd0d5660f847304010bfe58a8b1711d9081661583d7140e0812172c5351f9d0b6e73b891a84d719fc424424d81ca23b2102cc2b15760cdc0b24201983e0b5c31b40519d7a01420f8c95916ca2bf408481ce83c730ac55d868309ed06f60ad84610e2d062e102813c82b7129c488414b8096232205acc1f091602d4094411980be0d02089c80309ed04167b980b881e30d1c0c940ef86060fca075ca7f13b2268a06fc6950bdd02e67bd821c80cf10ec2634051894e1662025c83b0322017407880670096242447d8cd90e922d2c13881b301d630a41c68c2b082a0b0c273860117b203bc1c385c3184e2d9429389770566151429f85370e86046402883f30dfa06fc4aa83030172059417c80df095103be615892318520644138848304ce15f429b84750552309c25484090101037e06f812881d7012c66c8749084603ac0338aa9117e200a025c06701e220ec0c8805d183e11cc61587e7082a2f0455883a9095618040258271037a30a405d86370d8a06cc21b84430316120c03f81f108ea309a058cb011606025c264811280cf03c4802883b1cde0644472805d20aa02c4484875d11f63364351874911fe1d6c6f28ebd121639dc48d86af020a30a47e3831d217603bc3f788031dce019c6108e5b03d218fc0d984830fea129c76286cb0b0e0c1c27b8fdb0b26166c0ad8c29063a3f1c48588ff1cde39dc48d86af1dce07a43f780671cb61fd475e8c210c7e129c76286cb0b0e0c1c7ed85930b3630ac55d81910366139c85d86a319b223ec48488e512ee2d9408b8dd1095217cc120816507d63df44aa821d1fce3ff438e86eb0b46046484785f70cde246484389d920ea052c2cf415b984e3e2408684090d2a41a42f78fe71ffa1c7437590750b4e02046e885f304820fac41490870ec212d2040c46f184230a41c684590c8204f401d808082970434834411996ca25dc55d8191090609ac29b845d04ce2bcc105860117b21f4c4104117985625dc55d84e718520e3446085f7123229fc4ec815b081e0284352410581621d2466c842301d61474401408198420e6409e863b04ce045c08280f501020d5422640b1985620ec82a80f1200a064402e8923157630840de8c29071a233407788030366052c834824d0a5a1aa421c90bb09ee02c421b804304022fa447e88e30be2090c1cc857d0406))))) (q (q (q (ReplayFast.packedGroup 6 0xf72023c067009603d4351870d1dce01a46e8854f1cb608a44878f730d5e07a42e38c210c7e3af48348c2b10f2401447280171fb62aec1bd81530ff6132c2e68e6f12122cbc401850307d601447bd890d06e202c40238017165e1c341aa88e50ea21d7c15e84a90dbe059461481170656309a023cde504821ef4061871d048e168428e8c291f8e05fc18e870f060a41d4035838d03620d1c23788710baa067c22788b307ba115c0df8601116a011c579406b844a16ac2d7889b2175019e7738dd10a9e01a472d82290d5e07a47b98c210c7e30ac43c804b002e21fc737850300a2243c2e38f7b121a0dc405880f50e1a239426589090b8a0fac85d861506761a8c0d88ebd06aa41a48028fdb06f614dc5978803109a14746148fc7063a0e3405c8fe71ffa1c7412385a100ce0e340d8884d08e61d4405d875f085e22cc15e8269037e196c1ff828f08a622d426240679bca09043de817f0e1e0c1483a908711361e242d790830b5641c4112905d08de21c41ee90550c020b0a025c10918520e3400b8c1f08e60b5c033810b1856308403581b115762d940258163089621ac3cd88b1014a115c29c80ff0ff5012e00b80691842019c035897716ca0424614831d1fb608647b98ee71ba2153c72d82290d5e07a461580e91f0e1edc7e387c71fce3ff448785c7102e164c802871d048e0e3460f84731bce154c31f8ebd06aa41a443c88e5092239bc28180511ef63e4405f817f0e1e0c1483a85a72176226c2d785ab044a09046fe8dfb0e0e138c04187850096056409e88b30cd20c04042817b0bba0b0c26c410b8bf60482084cc2b1842019c00b806b094a0682035c553184e176c25180f080cf005c6108c2b00d603a4033801700d612940d0406798520e3400b86150c3630ac0348c1f05ae11cc0d8835510f2239455d853716ca019c0b1844b1162114c3fd80ff8176213413487d107fe18042f38af302da07fa033c97716ca14dc1c68c1f017611cc2658491085e213440182690fa20ffc128828f0c022764093855b15e62bf454f810900cd03a600b88e510f2307c16b847300b60a2430e80e307923394244839701d230a2035cc1f184e176c24487fa80d31fbc4118c1f08e6005c6108553036203fc614838d18562fa41aa8879157623f4211876900d21c442258a890216005c07f8c29071a3084034844b15121c446158be9157621e43b4842311fa154c0d883550a7e01ac610806902c60a22035cc2716ca25dc035410b822e21ac3ed8c270a822d94035cb2502ca25540858afd05d2094433f840b04aa1b3c0eb4069985620745db842309ce307c07f8c2906aa21e400b81e510e62cdc5978b25024a005c6158b25165e2cdc372819110f221cc0f2881d176e2fa455d80ff18521da421184e70ff6307c239855303620e341aa853f0a6e328403480170a6e239461586e517d22aec07f8c2910f21fec60f847303620e341e5829100d501a661382b304a203bc0df822100d20be4200851f016e09aa092c117184e0acc12c825107e6253c4aa81e11176251425482cf024a156a08bc55306d60e3c1ae80f0821f1f2434d40ff89e630aa07ec8a50231012e0258c2680d310bc03482691082139207ac70d01ae0932061cfdb0b6a029c7f340b19fb6165c2c98fe7063a3f1405c40a78bf207343b240839bfa1e2c6fd408185e603f200bc017185501c660f80bb08e61202025c2550f9604fa021cb170a4a1ac2016c41720b9005e00b8c210fdd0096059840d0dc5005e0d98017013a012c1c6808308de02046e8854f0a360c7431f80251f12423c7ed88030fde1fec4028e5b033239bc2ea808d0a06234c1ee88b320d242ec28e84a70aee18047e382e1058641548028f730b0a00b402d8359106e3e740de858d0f6e0c1c3e385931fce166c7fe871d07ce1c3c0bf80bf1f221b2c7bd402d8096005c04e80830ff617541348805011a200c237851d10f20e341ee878f0c020b0c22185e70bf600b43868abb200a41545db8bbd116606fc85d90691cde1fbc0cc808111ca00947c4908f1fb6010c5798afd02da042445c814d009a196c26582bd0ee21d441ef40438afa2d745b1833d034e11a2016c46f183e016c02186c5028a11f200bc083002e014c04e820b084e000c025838d010237442a7851b063a18fc0128f8910f2423c7ed88030fde1fec40288dd1cb6066473784dd011a080c28188d30af61584834816d0312129c2bb8abb05c24014053870d05fe42ec45f8fc700e21c3455d816d11ba1fbc1c6846f11ca21e45e088350962203c14f82a916962f8436884a90dba1dcc0588af915b206fc13b87c5005a22440be80c3057e07f2038d0551ee616142c683070b26166c2d0866f210e41d4375871d1ffa3f9c3e387b702b623fc5f4829100e2043c30588ae814f014c2378c1f05121b1430e848b006618a43a3409d85ae1d4c46740818106012c3c687fb10f223940d9870d0b9a175455d8459071a200c402809d10f22394041878d03661fbc3fd804b0e1a17342ea880510062aec2048053117e020204ec7d3088622fc3a6809c811b11bc2ba83210721012e6148803100a1472012c0a7157621e4025802517861dea012c08d004a020c472887903661fec07f870d119e0e340048abb009618043bd85fd0bce17ec5de8bb712ee17dc20384690952028c33b816d1172) (ReplayFast.packedGroup 6 0xba616488e903b50096153809f004a15441334105a0aa41f408281bc819b13dc44682c10f6603320c0cfc7185241540e6907f162e14940c085950b360b7e82a87ad0b5a1c7438a85ed053f41740bfc5a50c9205fa069cfe30bda41f483f85a50a4a2c5c09386b101a608c20accfcf0b5a1eb4122829e814f379c7548f731ef63e441ba80a70f260b4405f8dfd1bf605643c283a485871e6405f82d105861e4a16ec5dd08b60f3c13042d9884e1a22168cf731ef63e440a842cf87264172083c107072d080e23c848b061105460a887bc832b16bc2d9817104a5054605f8151088105de82a85ed0b4a3f146148dd10e2a41748388649024a080c113907d20fe048458a8b1708be10ac0ca817685870564072842a81af035c1de41fda0d23f146149055084a1fa47ed8fcf018607f215fcfe3036d0ac623c832107890ab65da87c28443104411042ab8d02087a154c2670b39035e06b842a852f3aa44048439084e0e2c15c8296854b1f1c2f78439084e0ae43d142519ba2307c6f28250853f165438a859b034d0a5e38380068523374448e41bf855e307a0c2c185037e0914148880884973aa421288b704950a46754863d08320aac490428f8d0a0dc213bcc250ff5061e8348fdb20aa061a135c3310e2d06267ed8fcf1fc641a482a87f90b5617b42d281270462048429e90870c9241f483f905d0a4a2c5c358817c830f030c7e78fe3031104462fe80bb08e6061c39d879f06ce0442134cbb50c55099e30083da84bf308c07f41b7a0d24154754871d0bda087c2d288b7084e04dc40485ab10fa41743249071024a080c118907d20fe048458b845f06e606da10fd06920aa17b43f484250e2a421c82e905520d2109410f42118da608420fecfe303f9025e3e480970645090e15284b6834f417412141898b361c742f685a50312049c83e907f044e149458b81210d62069a12cc2a704bd094e8438202849b189438e82470b5616bc7f18715049909463518006849b417c0b883770335072e55581ca849720c419887ce848705c40cdc173033509062bf83650cd603d2057c2dd015d002e82e831d001506de2d7817681a7069c09040af81d2154c21981b5114a05ec2ee805f036e04a41a887eb073a02bc04f8311057e034c149423b923e1e8c28a84e30571088e2d2862082bb3dec847905509ee3f6c05880c3200a0c747f1859b0e3a0572110d08720ba087e838820283ff423c40781fe806700cc0b3420382be228a0ffd055037b3f6c18e81bc81bb12742ba80dd0c521c8a0aec71520ba05c4324853d024205720dec593037907f6122822f030905fe093817e83ef048411840b5984e307c00880b483e717b4843853d0b2a1c542cd905d02e641c417a400b87f6002a08ec11d04510796847853c83c30d3430441bd8b3606f20e8c399107e04f20e6c31d034316543d6822f0341066e093819a82ff05fc11841bf829616ac1178493030905760ae8230823b19d43ac408d823a19d404641bd8c4a06820aec15d035716940af82d520d1069e38a853d20ba19220abd05d02ad06960a58fe30b3605140d0c5a10e3a049c2f6819b8462421c0bf41898b361c740c2c5a10bda049c843822702ff14f4090417d9ff208ea0bbc5b1210905ce18285a282e30c1483b415f8dd6168a0abc6eb20ed054e7f48ffe82973f9c2cb41459fce3ffa099c51b0aed049e85d8542824b42ec2a64121a17610d2005c42d03d61ae473b85030e0a3ac417081e90f6e1f1c7f38ffd0e3a1bac83a8ec50f463dec7c880bf1f9e3f8c7fc870f20ba41c4844845f105a002c2bb85850b8e0c1c2c9859b0b4a05740fb815f21cd02060408c1e8063074401840298052308208fc5e91855020e4818c2a80c317ec030407181063092007c00f00e1042e16c810a822f1524611410d86fe0df2084c01f0811004e0098c1e820f08e40d2410382a6309207fc7fb184903d6052811e81d3155426840cb893a05ca064c0c9019502961148518813b30ac002887907ae281c55d833702c9023610f8106808f3dcc02340839212132a039c653108d01ae2138808809f013c101406986860d2405a406780b20432030c2d91189010e24b85fd062e14441ea4017a0d23f6c03085ab0e1e417483886490a7a0574113882d0a76420c22a907d20fe010c2d74005802e00144608c2b03361a1c4ff816480a33dcc6138f8704321fca023cf7b00c500164438c2b000a30a4028870d10f22394541804707ca132a023cc21185600146148bc30dbe0144386804710f2239400b86d509a619ec2658357020606442a9825304961f82002c88700a21c3403384a9002e30840d880470ace30ac43c88e50922132c0c8814b08621a34046820b0b86309c3a7838d166e2cbc24c8259037e277c1fe800480cf308402880470bfa005c0d8870d185621e44728491013a012c61380510e1a30ac43c88e5099624242e2801702ca255459a84e7166e2cbc2cf89db13b22462017c2d7005d01463f78c21008e005c60f8c2b0aa606c424b84730ace01440b1806718562aec00b8047183e11cc43c8be909e6108c3b58c2911961ea4458807280cf17f40c7809d0f3622c414b83ab07aa0c5c0c287fa80a330ac02380170362159c43c88e50922132c20188051006064421784730a3a30a41c685fd0d41011e023888680970e3423788710baa)) (q (ReplayFast.packedGroup 6 0xf341e184dd0fe215ec14c40f184be309c00580e3184a052401680cf0dda05ec12c831d0bba41547548dd10a9e1fec737811d1d62036c05589111ee60be42c2836f1f121edc75e8ec506623b9c3d1828f1ef618fc38687ef1cb6140c4188091018604dc1ba8a83211e3f6c83485e305de0ef44048fd10ff23f8c80281f2819f3dcc6e8854f1d520be406d825f184a00b43fd8e6f023a02ac2c28eb1211e052431f817b01c63e246148fc70fde396c28180350a620dbc18380f11d7a096436588311dce037c0489005019d03c661287fb184e038c614825f029205ec005870d0b7a06cc10d827904da09cc049c387117100b612f814902f6002c612870d01c63f6c7b990691f12309c82a8dd10a9e3aa417c80db0ada14142a981b101261fbc1788e5b0d3e08a475880ab0b0a11bc1a380f10dda128c2508ebd12220cc40308ec506de1edc77387a31ef60a3c0588f9102a23f140c8814d0ba6176425e869920fa02fc0618fcf045e3f8c802871d032617b412983b5005a41c20a6c25f0aa606c461387ef001611bc1a381911dce3e247b98ea91ba2396c1148eb10a9e036c05586ed12221edc75e8ec5054a0cc43d18f7b1f2215b4030817b0d3e1c341789055200a166c0c98045033a0ed41de87710eee1c2405f81c30c4a3f3c11982be8127097c0d88553184e14142b6817b0e1a30a42ee846f068e03a41c687ef029a018408482590732075c33f877f06fa21dc0494193984e3e247b98ea91ba208a4758854f01b602ac48887b71d7a3b1415283310f463dec7c8800b0d46097c16482c7104e1fa4312871d043e3f8c7e78091017e14a41de86991bca179c3854191984e014c40c82f682a3309c12f856d00c20d1c23781b10aa605ec2ee80e9021209641cc81d70cfe1dfc1be88aa829b17740d8855302f6309c02283b5074216fc0ed813d00620c4c4544149984a30843f740cfa0aa41a4614831d1fb618947e38fcf1fc609142f68593045e07cc3ce83bf09aa088c06784270b5e092c40540e39856002c0718c25100e045e386880502ca0b0410840e39ee641a47c4825f20aa37442a78ea905f2036c6148fc7184a40140a4817b0c7e0964773859101da05340058c291f8e097c0768ebd1ba2153c7548f731dce0cc431f817b0bba1a8c8348f89184e415406d834702d2154c1d681b101d2080c6f2808d1d6202ac0f487b70fde396c34f823301ea0d941528f7b1f22038c7e78dd10a9e0be42c880db0d46023405581e906de0c1c61383470ada401418e838d00c216543d6819f064e166c38e85ed04a641c482e8715022e16b20a6c147211e1fec3f781e91cde396c0cc836f0f6e140c75883070a620d9409b82a510520c747e785950342166c0974149984a30843f7412f884e0bd208bc5690ff503b644188050225038e75480bf0f7a10e4053c215026d02467c488250c8a03b2042cc290bba027c206838d07a501fe5418a890b51002e0058c2a80d30e2c34c82b504c500d6754853104d500a63fd81b30ba9006e11e83d68017097c0a881b304be309c61281510c7e37442a78ea901b6006c0a382f91ee6161460f82d706623af402d8de720d23e2482a8191211e1fec737848305b63ac476289110b8e1edc3f78e5b0a0620c4319828f1dce038c0538137052e3f44802800b010a309c3f78c1f08f21fec84782d700b641a482a81cd20fa41fc2918029002a04c415381490e3e10940b1864a80530e64014811700d100a683e907f0a46307c16b8c2700b61fec241807f09aa25f44478165005228042678034810b3f142d6856f02a6062421482de80173f448348f89184e41546e88c291f8e073483e907f03022c5458b8fdb07260534215800a80ff177460f82d7184e016c2418abb02f601fc5a18b5300520c0426c8085012222a2014cc27183e016c01480bb025d064612f8c27183e0b5c02d856d0aa605a423c834711ea0cd43f78819031604c41a2848a82a3309461087ee8037309c12f801b0511038e7c48f731ef63e447378dd10906054200dcf73184a097c121863f1bce307c7c48c271ba2153c75482f901b63b9c2c880ff108639bc72d81990a063ac4055891f03d2161c34a828f014e401407080e30dda20747e385e10322005400d863d0e0e0b443c98fcf0342423c2a9834708ee064c21b85a88323090c12f81b3183e097c16b825f183e090c612888302c603fc4218c2708fe0384071881d0bc2093c0c8908f0dda3f1c61490051ba239bc7c48ee70a9e3aa406d8199015607a431f8eb11cb6140c48f8695014e0be47b985910b0e0a3c6f3906920aa0bfc61288fd15760e04503816485ff02c40de8105063a166c26a806f084e138c16887931f9e0bd20d0d0550b2a166c83481a105be017421242f590120b7a0c8c17b087e23d423b81910776193a127cc250dda3f1c61490051f123dcc773825f048618fc75480ff108606647588e6f1ba2396c281891f1ef63e442a780db015607a434a80a705f216442c3828f1bce307c83490550aa6423c1278c2511fa2aec1c08a0702c9093e05881bd063a166c26a842709c61e4c40480bf05e9090e610884281270e741278092834b149412140d39fb641a482a80c31f9e1c7406981a485f3036c09942f59f9e0b7a179cc250ff50b762ee825905ba1ad2178ca830db61dbc33842ef877e0c2c02282c9104d) (q (ReplayFast.packedGroup 6 0x39bc2818831026e02441ba80c3045e034c55d8c21184a3e2461385dd071a0094802806a81a73f1480280d281c71c345418679104e183447780a303521b043138a110fed00c66108c25184e00c4408804a8153002c01689231842097c612805d1f123dcc7548dd11cb608a4758854f01b602ac37689110f6e0be42c2836f1d7a3b14198863f20d2415480280a9200a309c005802d002e248c610817b04be309402e846f1fb63e247b98ea91ba2396c1148eb10a9e036c05586ed12221edc17c858506de3af4762870d06622a0c83490550a5615142a3861b0c2a054434f819105e23b9c7e287a3054a0c1c7bd80b11f22166c0c9886703b61c24106862506521c741c285ed017e3f3c7f18715043e417430690710146094c23382a709a902a684787fb1cde140c41886331ef60a3c058859b01523dcc1988ebd0c7e3aa441886331ef605ec7c482591dce04dc0488375018601aa054cfc501be034c773809080d706f438e84d50bda109c0bf8809059d01764038116805b3dcc00590691f12309c12f8dd10a9e3aa417c80db18523f1c2ee802d02f618fc61289231cb608a475880ab0b0a017484787fb1cde140c01a853106de1edc1838ee70d960a94022813710523f3c03580150c7a40140d0406b9f8e3f3c7bd87b7185241540548c2920aa40140e6907d09aa01ac0c040a99fb602c4061831d1fc608bc12285ed0b4a05fc093905d046205f409085ab0a7a0b6440440458e1a16f4076804503660c4410d810904da09cc3c0407b8546098a02ecfc71ee637442a78ea905f2036c00b89231cb608a405585851dce07a41b783071f121edc614852b005a05ec2ee853f09b60c0412f85470d3e186c07483ad0a8a3ac40058c250e1a18fc8348c2720aa0c74237838d03220ae40678ebd00623b1416482a50f4616547bd8f91200a166c054807b00b902a67ed86250e3a17b403f825320e241743ce8091017e20c41c486990466046c05486e880ff109426a807f104d01ee11e83c10282044a02ec61b184e01ec02e40cf985205ec2ee84db06021c342de835703b6193c04f82ed05761c7a04ccc29071a177443a830d027900c60b485dd02f60eb40d88553184e15b444e81db03aa0c441a0834d006220e2049c923184101ee0b48c29071e177402c80530682041c04c843704c2106a02ecc27068e11bc2b687bb0c5e0fdc1fa810d053500b64918c20802f30ac7c48f7304be005c02e8ee71ba2153c75480db184a08f401688431cb608a405581e90f6e0be42c8836f1d622aec31f807b1f8a0c1c0498ebd06623b141ed87a317ce3dec0589005019e415400b823d04be309c02e8c25005a2aec237809307b62f9c7738dd10a9e3aa406d88431cb608a405581e905f23dcc2c8836f00f63f1418383311d623af476287a3016241a411c90050b363f6c7c487b7054a08dc314863f0ada06c40f08665094201643fd8857067a39bc1cc85030c7a20c431280910e3a3f3c7f181b701ce05dc6f2800d0381033e84787fb030e39bc48a809081273094376407b984e3094237823d15760e3411b823904ce0f6c3148be7070e113c3fd823f04f609fc0d988b880bb30947e38c2904be00b431f8017047a3dcc8348f89184e41546e8854f1d520be406d831d1dce210c2c88e5b04523ac405581e906de1edc1838237047240143fd8e6f0a0614c448f82a50b2a166c022813710523f3c0498c2700ba01ea049d08f025e068203dc89907ad0116076804480bb30a4084838d08de17742b68553036203a4085839700420e1c1cc85e7013e0bb2022c283050e09f40d98092805b308442140179856097c0a481b300f63f1482a80e31d52097c6e8854f184a00b43fd8e6f023a3ac406d80ab0292033c37689111ee60be42c2836f1f121edc75e8ec506623b9c3d1828f01623dec31f87ef1cb6140c4188091018608bc09b908f02f6053402e807b1f8a41540718ea904be37442a78c25005a1fec737811d1d62036c0558149019e1bb44888f7305f216141b78f890f6e3af476283311dce1e8c14780b11ef618fc3f78e5b0a0620c404880c3045e04dc1ba908f002e13340c4907d1012039c07840178292053403d8fc520aa038c754825f1ba2153c612802d0ff639bc08e8eb101b602ac06786ed12223dcc17c858506de3e243db8ebd1d8a0cc477387a3051e02c47bd863f0fde396c28188310122030c1178137211e05ec7ed9069008a05e41c588090ff217b42d29005002d0176359818900ba07f20a6c07b01c63aa412f8dd10a9e309401687fb1cde047475880db0156002c0a480cf0dda24447b982f90b0a0dbc7c487b71d7a3b141988ee70f460a3c0588f7b0c7e1c343f78e5b0a0620c4048813706ea2a0c84782c9104e178c18580f19fb63f147e78fe320aa030c117906903fa109c0c2407b984e038c0a480cf08de05ec12f85dd01e201ec016825f0292309c00580e3184a033c376817b04b20c742ee90551d5237442a787fb1cde047475880db015624447b982f90b0a0dbc7c487b71d7a3b141988ee70f460a3c7bd863f0e1a1fbc72d850310620244061813706ea2a0c8478fdb20d20b242f182ef077a20247e887f91fc640140f9407b8fba22741e1865900f6204a078c25f184e038c6128149019e05ec12c810907321fbc23787fb01e20b2417487dd043609940ee85590aae) (ReplayFast.packedGroup 6 0x30ac0048f731ba2153c75482f901b600940a3858505ae0cc475e905508e600a46508ee7002e07a475885c71d8a1e8c7bd890d06e22aec40287ef012614ac2a3853f0a6e396c31f804f02f611cc0b485dd00be229426d884909160c0c33f828b164a0b32027cc291f8a129402e80b90e960b048028fdb016239bc426842f02060f6c2cd85030e1219a45ec81370c4a0e743cc871d01c60aaa019c70d11d2163c36b4029804a02ec12f8169184a3dcc6e8854f1d520be406d81470b0a0cc475e8c2b001e002c82a8b6512ee2aec40287ef1842396c31f82291dce3ac40f48ec50b8e1e8c7bd890d06e200a412f847302d20d3c452848b088900a66148fc5094a0174160874b200a3f6c05882671cde166c3ff8503026e1e647e780c31fc600a47c3859f13ba06da014c3470b3a0702012c025075223f461240259856009455d800b12ee2d9400790691ee6097c6e8854f1d520be406d8c250e1a23fc44187ef0dda1fec10286f51842396c6148fc71cde06640d9817b0c7e0eec2818eb1015640142df85c90d6600d42c285c7060e00a404c81ff151200c2014cf731d5202e4773891e804b30ac007800b04be309438688ff110620143f786ed0b9e3084614817b0aa603a41dd83a103b6219c04c8453004a186c29f80ce804b078c2398c290176042c45a848e802312941718164801f30ac60f800b04be00945b28abb184a1fbc46b8c210dea200c0bd8011094a1aac0b282c10972181c0a183af017a003c46b84a505820812007c47304ce1234297800f039204a41fc8079009d00467b98dd10a9e3aa417c80db004a002c5b2825f183e2aec61287ef0ff6066405585851d62308431f8e5b1cde140c01a85c70a62200c0d986f511ae0b5c198908f1bce41a482a8c291f8e0c1c0148f731ba2153c75482f901b600940058b6504be307c55d8c250fde1fec0cc80ab0b0a3ac4610863f1cb639bc28180350b8e3f1c1838c290bba14c40bd81b30dea0b5c847906920aa2fa4441876b006602ec8028ee70d96014c12f8c1f004a002c5b28abb184a1fbc37a8c21036630a401988fd01ee1c4480280bb08e63dcc6e8854f1d520be406d87fb033202ac2c28eb10c7e396c7378503006a171c7e383070bba14c40bd82d7211e41a448f80b9020a0044037805b021222043638913029e07ea029c0b9020a19dc0de801100de05b483f805b1102239c45c81a30a421b1c48986e3018a0132014cebd106218cc7bd80b900363f6c0588473063a1894773822f026e1e647e78fe3048a17b40bf905d02fa16ac112856900b6042401488de809f01dc26d401b8bba05ec16b8abb17ce073c46c82b702da006c12c80530eaa082c027405382f6081c0d24033984a220c1024031884a13544ee88d1010900960058c250062129401282c10ef1009612f816900b2003c0e48c1f017611cc16b8031184a00940b187130e22047c12b826700660a52012c25f0062014c610800b07a2016401284a5184a0592019c5c10065009660f8169001e03f40e480bb08e606c40bd82d7150630940a18a010da616dc1a084770c0e19c40c6886f06b60ecc03b87c5083e00940b74059984a002c01884a500b20b042c1405993f60f5a029c7ef184900ce0c183ec8063307c12f8c29006222940b4800f0231004682a8fdb18520c742c98625045e379c60f8ea9037a1c7483e907f0bda148c0bf823b002100c661287ef184100961cc82e901e5006633f867d0cf21aec2594011808e10ea005cc2b04be309c005857500620044190846f005a063c44b803d0bfa072407c861f09360d0c0138024802300640088c25006500f60d680ca8067201c08b401184be309c00580310aea307c02d8011007a014c245832110c600cc37f403d84be002c01e803080a706b4065403d807a06bc0d680b4807b307c008803d01960b5c6138c1f08f2016c2ba8845025a074442b80b70c5100f624581ad019500c661282ea803f3aa46e882291d623b147b98c27012202fc29480e501ad006612f801f0016309400c8c250fdd006661087d9184e308400a80190732014c2ba833d0ff5007e615801f184a1c3461485dd0016309c12f80650062027c02c817b054e096438f855107821fec01e4059984a30843f7403d8b9a019a018c25f185217740058c27075600c40bd8897027a1ad418a8c29184e14042378059080a00f406e4059984e0c8423787c103f20372022c17b0bba03fc0224031984a30843f7402d984e15d402c83490389007e12f8c1f05ae309c60f8479184a097c02d800b005a04c4018801f112e04f2018cc210fdd007e61485dd184e15d400f8315060223540b380dd011e0e6c44f402d983e0044070848b093a00b461087ee805b196406040258756142c09e40179ba2153c114811d067e396a005cc2b1ee6002c8348f8904be41546e8854f1d520be406d802d1246308472d863f04523ac40558585066230943768ebd12223b141b787b700ba3b9c3d18f7b051e02c4012800b005a2aec12f80171246308461280a9047a322408183db17b22f84071805d1d52374472d82291d62153c06d80ab0dda24446138f7305f216141b78f890f6e3af476283311dce1e8c14780b1046e08e4314826708de3f6c386863f20aa14ac2a382f3032239bc01890050fd2140c7e2859b1062037c04886251f9e0afa012d08f0ff6)))) (q (q (ReplayFast.packedGroup 6 0x51c2c28ee703d2171c1988ebd002e3ac476287a31ef624341b8817b0e1a06c402982f10c7e401435182d520aa07bc06880310362125c402897702f62a0c3868797004a1fbc18180ef05920b34401867f0d5612cc10582dd047a040c038864317762ed415940319f8a00c4541867d04de00ca018ce5b00621ebc08b40319fb602c4021802f0b36379411981370f32030c38e80310ad20b241c985ab074241743f48194807f255431840318bfa06c40c784910b9a1a34417829480233094005800f00320042012c797079e2252011c00b184a00646108b511029006682a8c29004a0c747ed8fc71ee637442a78ea905f2036c12f8003001e309401880190fde396c11480ab0b0a3ac401189110b8e0c1c2c98ebd1d8a0cc4351802f1bca14a431980b90c4a08bc7bd8233211e18fc16a8ee704ee04dc2b487991fa216b42d587f902fa41740b8819a8047000c12f8031112e002c0078c25185200643f7817b0e1a16f40d9889500921fec0118099078e1e5c5a9803e809309b413e821a804b3f1c7548dd104be000c0078c25185200c400c87ef1cb608a4758854f01b602ac02489111ee63af476283310d4600bc6f285290c6602e47bd8233063a0be42c285c7060e4014847863f05aa41547738277026e15a40124049900a1c3444185bd112a028c0cb8803010500fe4bb87948033309412f8003006205ec61485dd092e159c0d8855301d218b446587ef0d3e01841498465003100c66108c250fdd00963cc8158801f003c615401b900e0592007c00f04be000c60f802f184a1bb2007c25f0006307c012802f003618fc0078c251ee637442a78ea905f2036c6148fc70fde396c1148eb10156161477380ff03d239bc2e38503060e247c7bd803f1ef624344418fcf006100fe0df80628063235c401815c804b307c001825f005e309444182048037309461087ee801f003c6128c1f0006097c01786ec801f30a4001800f015e307a00cc50d1852177434f850f02360a4c353809910321252007cc2518421fba001cc2b001600944bb8b65001e097c55d800315061294612870d001220145a182eb058217d437a816503662d3c0bd86d30ce2197419782688007002c10c8f731ba2153c75482f901b6097c00786a30036379404680ab0b0a3ac40128b65184a1fbc610863f1cb608cc01a85c715761fec1998f7b121a205c7e3821d200a06cc0bd8e6f0dea002461485dd211e41a482a831d06623b9c3c987991f9e1eb438e803100523af400385ad03e641f483f80190a46000c36782e880633094005800f004a4014614831d0d462d943f7801b1bca374455d87fb06663aa412f808d1d62153c06d80ab184218fc72d8233006a3f1c7b98f7b043a39bc37a81b31dce1e4c3cc8fcf0f5a1c74198821905f216142e3890d102e00242ee908f20d2415401881f31fc616b47ed8569007e3af2014c70d005100fe5f48abb12ee2d945498959009207c437b868304aa2754348868b056e04fc0918a52804b30ac7b98dd10a9e3aa417c80db04be003c351801b1bca023405585851d62002c0128c25007e308431f8e5b046600d42e3817b0e1a06c42a982f101ea401400484a520d2415455d8805058212341ed8ebd17ce2f6419885290c663b9c3a581030f9e3dec2b48799121a0dc41c980c301624174117871d02e241c4129830b077e0a9c071405396a6154c40a403182f60064001830b05d2083c018403f894a2a0c33e88e905ce17aa018c771009d00960128c2a805323fc23640258016003c612800918523f1c7b98dd10a9e3aa417c80db04be1a8c00d8de5011a02ac2c28eb120aa0c744bb87ef1842396c31f8233006a171c1838ee7123e3dec05c8595004a3f1c7b98dd10a9e3aa417c80db04be003c351801b1bca023405585851d62002c61287ef184218fc72d8233006a171c1838c29063a3b9c48f80b90b2a3dec0d8897700121c348349055110603b407f83570df23f6c7378b25200a23bc01f86250f26166c38e867f0f3217b4075879d0441009675e813706621e647e787ad045e00946108553036205ec61485dd20fa41fc26f80191626000c16488e1007e1acc2648030804b00a44014003a0fa41fc58b8b1503ea2c4c26f870d00fe1ce415e8003004a1322014cfc71f9e1fbc72d8c21100a2aec614831d1bca1a8c8348f731ba2401438e85ed04a641c482e879d0e2a3f6c2d68be703e203342b481150159009647d832d01f60c2a00dc00f1ee6002c12f8dd10a9e3aa417c80db1856009475e81470662161400d8029001e097c612870d004a05a47b98dd10a9e3aa417c80db028e161416b83311d7a30ac005821920aa11cc1c683a3074e003405d81c918523f140dc848b10923e1c02a8351150619fc2c68139200a0c1c3bb848703b2308416488f902f6154c43381db1d623b9c384820f12223b1402887a30b2a011c2cd8fcf0f5a1c74027805d0a66087a00dd08f16ca25dc55d8c250fde1fec004870d100a2d0c6108e5b1cde06642fa88030dea2d3c0bd863f0366140c758815b0a6220c480285c70c663dec486837100362a0c25286ab02ca0ab436988f080373dcc610863f1d520664758853106623af441886331ef630ac0d9906920aa30a47e3801b01723f6c058831d0b363b9c31281370e3a1e642f6879d053d013e34584c08053003c12f8c250016) (q (ReplayFast.packedGroup 6 0xfcc4998acd02ca20cc41e86f113861db2012c011184a108c6128011183e23fc3868c2b00ba2fa4555806d00ee309c014800900f61f2434b810f012e0c8c012808080f701547ed831d00ee309c10c8f73002237442a7806f1cb608a446981331bca307c35180a505c2161475480f50b123e1c1198c21184a097c31f80350f6e205c2c9805d200a39bc1998f7b008e030c38e8247009a0894773879280ef30943fd806f183e30946108c2318560114008405d8e9601bc610805d071a01dc03d405d80ba1d2a00ecc2b177e2ac400e880280db2ee45ab847a80bb307c61280111856220c02e8c2717d20024109816100d330ac5d98c2712ee2d2c60f810305662b541f9405d80aa01bc0358c20809f30ac004888302c22d2c40e8b3702062ecc1598ad507e5009633c885b009d004602a8c250022001461187fa80233dcc6e8854f00de396c11488d302661abc2c28ebd00aa30848028c251d520cc475889111d8a171c0088ee70f463dec48683710162017461280250ff50176613804704be030c31f86050e3a091c0268225026e140c3fd8e6e809b0ddc83485a11fb60e4c0f39087024a08c4090845f002a417c20e803f9856200c4028aab177e1294355885480630c747b980b11ef63aa47ed8fc70172189438e824700ba05ec3ce8259014e1ef2012c0250c363094615806f184201540088aab068e308c4388489036215b416b800d00da213426285e70062003423988b3009a0c64289403198522a0c5df893f04ce0e54080888b13fe04ac33984ec804b30ac0378c2100aa004461287fb08e60d1c11680251556308c438848900f215b416b800d00b630a45a5806d03821b9c5df893f0c020c641a2816d0f8a0b3419180310ca9009635f82af036a0c841d4846b039230a41a88bbf127e0442008cf731ba2153c0378e5b0452234c09986af0b0a3aa475889110b8e3af4762833100aa3f6c8028c25183e379435185290c663dec4868371016201f477387cf0f32030c38e8247002230943fd803e8023309c7c3825f044a08641c987fb184218fc0d883311d523af472d8e6f03da417c0b8837702e6421c092852b0a6e08c4090845f002a17f40c780110086225c1cc8025027900fe7b983311d7a37440378e5b04523aa47588ec51bca307c35185290c663dec02a854f0d5e2444486807d1dce1f3c3cc80c311a604cc2c285c706e202c4802871d048e185430d8c251fb630846158c231cde15a40d8863f072600fc4388c230bfa0c840c780110a7e0eac3c1403fa0d20ddc2d081e7210e14ac09282310242117c00a905f02f61a7c0348b4b184206c44bb803f184205ec7ed9005063a042412c85af073216ac3998fc6807f30a45418bbf127e00fc080816480d33e240f6838900d2085c224407d80fa30943fd407d80aa37440378e5b0452153c3578ea91d6224441988ebd1d8a379460f86a30a5218cc7b98f7b121a234c09985850b8e0dc40588fdb184240146118e6f0c7e13d43cc80c30e3a091c03f8c25185601f46148a83177e24fc080808300de308461183470a95020e61384a502c901fe83483770b42020c1bb83311d7a37441148ea91d623b146f28c1f0d4614a43198f7b0a9e1abc488890d0186234c09985850b8e0dc405890050e3a091c83485a1184618fc7378fdb068e21c477382510726079c8438125044e048422f801520be18240bd84c300661c242d785ab1f8a042403f4083984e3e1c11282190726079c8438125044e048422f801520be3b9c0f6407f84b204f2019c183006501f6611806f18423dcc1988ebd1ba2396c1148ea91d623b146f28c1f0d4614a43198f7b00aa153c3578911121a18fc73784f50f32030c46981330b0a171c1b880b1200a1c741238fdb063a01ac6138f87044a0e4c1bb8ee702e608642fe8011184218fc0d88c1f0d4637941988ea91d7a396c7b98dd103da417c0b89087169625dc09282270242117c84184511f8e154c0bd8043082901ae0748c230ace06c4438806a80f7308c2b381b1031e06d40dd807d00be1b24256812905f60e72034c5dd02f601ec12c838907160224034407d817617f41504079871a308c00582d7036202ec23983470912131430982030b86013418c85e70e5d01566128c2b113201541eb8779058101de0da805f0b6d00de611805b08f215b461481b110e20b5c124833d051a1b9c01b818b041208340b6827300fa108419183d908a609d2038c779022501be61287ee80d70e342378c230642063c3e288b305a6145c01940638e3a1e7403140678e3a018e123805d83ce066a02cce5b0ad10156502829c803b2a0c615856305c60074355405392ee13c2024c9770f2900ce0ba877c80630f84614402b9ee63dec7c88ea91ba20b0a011cb070c1d00763d9830e8027307c3518de51ba23ac404680128033396c0528ea904820cca00ad06906ee191a008c015003a179463c87d6801f37446f28291122d002e2b58060800730ac00182d51ee6097c82a8dd10a9e3aa417c80db184a401419880230c7e004475e81470b0a002c84787ef1cb608a475889111d8a171c77382770f4639bc7bd8503121a0dc409b87990056309400c800f00b900ae05880c3005e166c38e82510726069a012c02b03ad002e592800f0016309412f80030046201400c803f0e960b047b98dd10a9e3aa417c80db0022) (ReplayFast.packedGroup 6 0x8c0068c29063a3f6c7e38219001e3e1c7b98dd10a9e3aa417c80db184a097c08e80ab0b0a163418385931d62149c8028b650fde03546108e5b085618fc28180351dce15c402880470c4a1c7402782471bce0092009c00d18520c747ed8fc70432003c7c38f731ba2153c75482f901b6309412f811d015616142c683070b263ac40018009200a3af448883311d8a014477387a30c4a011c38e8247009a089402f87ef00621f3a007cc250ff600346148c250006001c0078c2300b60b5c611852700be06cc37382810095003e6158013001e0172009c00d18520c747ed8fc70432003c7c38f731ba2153c75482f901b6307c3518de5184a097c04680ab0b0a163418385931d62000c00490051d7a24441988ec500a23b9c3d18625008e1c74123804d0ff6017c3f78058801f30ac61287fb184a000c0048c1f00260034614831d1fb63f1c6e8854f1d520be47b98c2500060024773859101b6307c6118017015607a42e383070b263ac473786a31bca401475e8331001e3b143d187cf1ef602e43cc86250e3a091c026805f10860162009c97716ca00a440e4009801a000c003801d001200640098c2a8033309c11e80d90d7d004e00e8003184a0024003823d183e1c340068c27064211bc5588bbf01b217fc1fc80bd075e08f40648164801300746138c29001a0abc0068c29071a0074613832108de001c029800d18520c747ed8ee71ba2153c75480db00063094004801100260b840f48f731f8e307c3f78de50d46396c119801901720be42c885c7003a3e243db8f7b06e2052c7c88c27211e401475e83310b02007c7e7824d0ff615a200ec0030a4e002600680070012309c1908565068e007402b8237056100763a5800d006e00246138c1f097e3084612846f0aca0d1c19083790006001c611802d11120074611846f047208dc2fe818f10be0724330827b011e010201bcc250ff6003461480091846309c0038c25005a308c1c68565064211bc11c82370f8a00dc03086b70c2a09ec18d807480133094001800900aa1744017825e80ab30943fd8009001a11cc614838d0f5201540494009984a000c01f8c1f184a30ac0048003000e01b411e8065001a30a40318c21184a1fec035406592ee2d94081806904262f64577882080c730943f7405f98421fba02ecc25183e0024001806d00063094003823d00d22072029c5fd050a0fe201bc5fd068e0c84237838d0cda1cb4227827b076e01ca018ce5b0c7e2452015cfdb0839004661087ee801b30940018007047a20140374007800e309400680050ff6308a006c007184a30ac43c8204800f30943fd80110006001c2938c26800f000c6158ab1184a001c02f8c23000600446128007001a3f6c7b98dd10a9e3aa417c80db1cde047405585851d624014847831d00ba18fc77387ef03d2396c2e385030ae23dec48683710b2600ac00682af006d00ae834805306ee17447c48fc70bde1894033879d005600c46f3405f891a30a202ecc2504e100de61280110006001c0068c1f00fa1fbc3518dd11bca0ccc7b98f7b0a9e3aa406d8c231cde04740558eb1052218fc01a890d05f216142e38371016200c67b98f7b1856308c0d9870d0b7a00dc7ed9005185604241cf803106c2160426e813c80630c74847906900a60ddc2e888f31f123f1c1248f910bde0e2c3128030806f00746144031817e018a006cc2b184a001c0018ab1070213fc0b240079856000c612807b00ca30ac61280110006308c03d800700ee3dcc6e8854f1d52036c737811d01563ac4488805d0c0a014c7c487b706ee41a400680bb08de0be42c285c71d7a3b1419890051562423c084805f1dce1e8c14787ef1cb6140c0188267006e14bc2ce825c80cb30a45418bbf127e03240808164800f01ec6158003184a01fc61180110006017460f807d0c7e37442a78ea901b639bc08e80ab1d6224441988ebd1d8a379414886a3122e18cc7b982f90b0a171c7bd890d06e202c42378fdb200a423c18e8ee7108604dc72d83750f32001c312839306ee019c0299069064200f4032807880ff30a45418bbf127e0324080816480fb210c610407b80ba3f6c7b98dd10a9e3aa417c80db184639bc08e80ab0b0a3ac448885c71d7a3b141989005002230ac0018ab1184a2d2c402908f111a222c16087b3000224cc3f78b4307e6308472d89b11dce18fc46e87d90a063e243d18831026e1edc7bd828f0122030c058807d07261e7412888090d561c6c16b807a80fb4014237837700ce41a419080cb00f101ee21c836280f300b407c405d984a201402e811280ef30843f7406f9856072c15b880280bb30940018c2b100a222c16082b70539015661182d70bfa198a01bc267047d004661287fb184600440018c25000a30ac43c880502250096100804c802300946148c250dda0042012cc2b184a00440128bc1103900963a580551fb60c740128c2704323e1c7b98dd10a9e01bc72d822911a604cc75480ab0b0a16346108c2504be3b9c0f487b7102e164c31f805d00223ac48028e6f0a06247c7bd804701861c74123804d044a3b9c6158be91556008c6128dd1009e379c1a9842b0f2500963a58011184a174402e806f184a30841a3802501d230ac0088be915560e3447980790c3600da014c883020623fc3868bb316962fa4555806d004600241a982b303ea))) (q (ReplayFast.packedGroup 5 0x11bc33086290039001602c8fc51842309402b8003002e3dcc7548e5b0d72036c0998ee70b220b1482a863f00b6051c44b81e90b8e1fec00c8e6f0332014c05c8005184a200c02b8805007e003401d8656800b01747ed802f0e12001431281351bca08bc1ed87f5026e004c7f19005001d0036610855300060b140bd81b103b6083434f8039059600f4021861700160724434831f0019017638c83d680b73094376805680b33084001801701420b1444a40579842005c00182c51852028444a4011984206c4008405583be000a029cebd0b9501460288c21184a1fba028c003185202841628c25112a005c61187fa809f3b9c3d1404d854e096a00cc7ef0031008e0118c20809739bc6118017112501267378c23002e3aa40f54047985622341f8401f803e30aa022c049185501062528c2a807f1aac615403b97ce30aa01bca01185500d64468c2a806330ac4468a01027500663fd8018805b000c0e3402b984200ec0e9401180063084162801080530b04615402787460632012c17b0ccd008e16281b1076a12ba010c02d0391007e2528164803b22a401386f280331f6440d8c22802f0274612401581be1c043e3400990a20022008c55302f6022c316400781be1914002882b1fc6054c1228006801b104c1fe40098c4a166c38e8010800f1c5412381e70b4a001c118812100121bec006401387d20b92008c5ed02be001c00481f6801f051438e871502ae06ac003823102420024006907f10ba18e2006d08903c9002684381e4800f423c0934005860e052a001cc250ff630940038003184608f40028070800730943fd8c2b184a000c003823d001203242dd8a0102c90026612800d001e309c0038c290012308c11c828704fa0a141418011070e167432c88b880130034614831d1f8e3094009908f1ee637442a78ea905f2036c6118e6f023a02ac2c28eb1001e3e24001800906ee41a48028fdb1d7a24441988ec50b8e1edc77380110f460c1c152863f01621894033879d012220c428187ef1cb5004e0018c250026001c11e85bb019228040b24013801e308c6138007108630840d880130ada005402d8602802b30a40078c23184e30940228c1e8027000c004837720d20034614831d1fb63dcc0078f891ba2153c75480db184639bc08e80ab184e3b9c0f487b71f8e3ac475e8ec5054a189417c85850b8e0c1c2c990050e3a091c2d083310f46001c11b82390ada210c6108e5b0c7e06c407488710a0604dc414879d03ce421c09282310242117c00a905f0056154c1cb880904a2236c0108385116a1f4a007c003001e309401f400f985630943fd8e6f0012000c555801317d2) (q (ReplayFast.packedGroup 4 0x308461287ee800f30940008003002e004461486230012004c0018347184a1fbc2a981690c460064003401380261efc38c80b30029006630b81c909420bf2008c0170021005611e82a9078100460128002800b000c00b8c21000a0042009c00302f60b143df801b047a1fda004cabb1855001e61083990045001604d801c8003003461180171d52012c02480510006001400088071fb61bb43f780411d7a051c6108199005a309c7c48331002600f4308817b00121c5c11b834b20d21c9c3498f73046a0dbc8028fc5000e005c1b684bd0065001e384838b000e3b9c02940138006188c043400f8e4200c2004c003003100160068c23002e0cc40b280c702863aa4025804900a2000c09a86ed0fde00dc01880351d7a051c6108199001e17841ed83d70c220b140bd8f7320aa00143d886011fb61c5c2c290691f8a171c00d801d0146007c611801700063dcc61082c51d520664308833116a6004c26a804f200a10f400a80090e120ec40d9401f808a309c7c486230f1a1edc02385b9200a0efc1de80bd0f8e167400481290cb20f0420c816b0c7500760bd82c50e8a193200dc09b0099004e0018b5316a200aa007c051005216ea006c7fb1849001602b8003002e30946108005006a08f41dc88970f7e006c2fe8095003e309c01085750642) (ReplayFast.packedGroup 2 0x5100023094003800f00820592000cc25000230943f78003012a00340b485b700160b2c610822b02f606c402a85530942009c30c839d000a08342e98008801b309461187fa8013000c10483990e6202cc20981551096000a003cc27000e308c0064007800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040020000000080020000000000400200880100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040020000000080020000000000400200880100004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040020000000080020000000000400200880100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 91, 101, 114, 157, 171, 205, 218, 231, 235, 250] 0x4000880040020000000080020000000000400200880100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j11.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1a224447889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c69857)) (.fork (leaf 0xf61ac2d83b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2fc588af) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431843) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3345686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc39857) (leaf 0x106605408))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5588b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb6d66234)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a452889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0xf21a433865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235c64859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a859) (leaf 0x133836))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2c45682d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2744680d) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d857) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13625c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10d1a7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43683d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10c163) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbbd702de)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2b45582b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1942682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2a452825) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a228448889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021f43d875) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc39857) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b826))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842e821) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2022043c871) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b44682d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c53867)) (.fork (leaf 0x15e27c4888f) (leaf 0x126645488))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11e80c)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d81f) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1a233c668cb)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0xda1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10213d) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0xee19c2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227448821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbdd742e6)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xce19431823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32855) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3546685d)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb4d62234)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b235c69857)) (.fork (leaf 0xf61cc3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11f80e)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2d857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224446889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63cc69873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c69857)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc4782f) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc33837) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844f899) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb7d68236)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0x122814))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda19416825)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x2022043f841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2a85308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1422744d81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235469855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x15a2944682d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5602c)) (.fork (leaf 0x15629c51883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc0d7a2f2)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b899)) (.fork (leaf 0x1be17c2d857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a626c49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x1021c437869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4b81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19431825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac6786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2b45588d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422744c821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xbcd722e2)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe619c32863) (leaf 0x123816))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1d439865) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a432829) (leaf 0x12a824))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11a804)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744a88d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1ec3583b) (leaf 0x134838))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213425845) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde19c2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021f43a83d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b4558a5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1c22844f891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19626c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45a839)) (.fork (leaf 0x1021842c821) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235464859)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc2d7e23c)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x18e31461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea19422825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635469853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x20238440861)) (.fork (leaf 0x1622b45282d) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x85)) (.fork (leaf 0x1c22844e821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11d88a)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431843) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15226444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb5d64234)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12781e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13a2544681d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc2d83b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14224446889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce19c31847) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63cc71873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae34c63857)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619431823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec578ab) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11b806)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a839)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x1722c454889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f879) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1de3ac738e3)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b45282d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x4f01e)) (.fork (leaf 0x1c629451883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a625c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1101a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8b9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xda19431845) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc33857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f4768bd)) (.fork (leaf 0x1c22844e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbc5712e0)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd619c32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a31461845)) (.fork (leaf 0x1d21c434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23746689d)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb355f2bc)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10914b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b452825) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc3d802fe)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021f43d86d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc33857) (leaf 0x132834))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb956b236)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842c851) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214427811) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb155b2b4)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1a433863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2f45682d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6d05a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11e88c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1be17c2d81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1da3ac668cb)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xea1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1b23542c855)) (.fork (leaf 0x1622b45288d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5)) (.fork (leaf 0x1822844e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe61ac32863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b45588b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb5563234)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b235c63857)) (.fork (leaf 0xf61cc3583b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc558a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x11620c05803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f88e)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1a224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1bc33827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e638c69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae34c4b857)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1de2c45782f) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234467891)) (.fork (leaf 0xfe1dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1c22844f899) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb8569236)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e859) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1d22e454889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043e841) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1f63cc758e3)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba35469895)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1021c437831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xba1540e815)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2844f81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1de39c678c7)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1822f45a89d)) (.fork (leaf 0xca18c22825) (leaf 0x12581a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2b45582d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb4561234)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc4d82302)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac718ab)) (.fork (leaf 0x12e25449883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda1341680d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce19c23827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021f43685d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10a163) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ea1b)) (.fork (leaf 0x14227c48821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x17a2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x10218428821) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb255d2b8)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xde1a433847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f63d479873)) (.fork (leaf 0x13a26c4681d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc357f23c)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0x130830))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a452889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a631461883)) (.fork (leaf 0xe21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e27c4d88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762744d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd219c32863)) (.fork (leaf 0x17a2c45688d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbf57723a)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd619431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62bc558a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61b435863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb6565234)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee19c31827) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be35c69897)) (.fork (leaf 0x1f61ec3985b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x274c5444073874e01cc1d642c9857a1242163c77115c901060f7813b00820342162c8e911d604e2161c4a3094a04ea160c11d044d0abe57684a5023a1192155caed094a047423342a9856a128c127c49b16561252019c03315ca093a124ca4b04910a6e6928d3a81bf037c5714299910218e4122423d955208f2149c4b715ed0a461198906851f3cfc0ab8f4085173a541de8e96851303845714287910222140bf40a7814e190457142859cd239f2141c72f14a6237c13742819daa054476b427f9ebe09fa06dcae304d6036a12ac2551ed109fe12a8f6684fb2ab45528af884f70aa457642798a762bda13bc6570c2d09c61c28b43070d09be5148ba7144d096678784a71e21095e7a9853f1ea909567b1815b1ec909464408244847f08fc571424f84362baa124ca3911be08ea122cab50e161ff211cc961047109065638ad6847f1ab45bf86ae847b2ac457c423b959a274c516422384462baa11cc95f027103ee07d810d027908ce49a893715f108ae3428b7f0d05089e2328b4308cd08964938b991249088e4de821f866e0f9a10ec4971692126210dc5810b0a086651c872f14a6084646f8a26841f056c2b2420b84d6090a104c2db05ae04da032caed08c211a403284a30275081e55b87fc83fb050c37686e683f72a7454541f782861bb439a86e683eb0eec1db813a83e7207c0f8c939126604f20f7c0e501ce04ea0ebc343067e04da0eacf851f2905f60be8dd683a705f46ea41d182fa374a0e7c17d1ba105860b08ce2839b058467041cb82c2337a0e4c16119b906ee0b08cda82d305a466a41b982d2334a0dbc16919a106d60b48cce836705a4666416d82da32ca0d8c16d196106b60b68cae835705b465641a982da32aa0d3c00b194505de0bb8c52834b05dc62841a382ee313a0d0c177189903160628c2c82e305c460e419f82e2306a0b9c173181d059e0b98c0c82c72ffc0b1816717e1066e0b18bec83332b8c0528197883e035a0cac7a316ea1e820c8c34b026d05fe06d8ae282fb372c0008dcc82f732d43798cb6803f2b8c06b801f01b905e64ee89df027105d66128c2702df18b4574416d994e050c65441699992332c3864165996a2c9c65b415999ca339c0ac8ae50e61058666b814f19b1057e6498c91164231a2005cc57001605ac0bb8c8d02be310c6298c63001605dc0628c8d02be323c63a8c7718d2317c6288179187d057e63f8c7d186a2c7461b400b82f605f40bb8c5502d6311c0ba8c3302e2308c0b7816102ca05a40b6815f00163e4c7c88bb28017002c5e0415f82be2f3a0b6c16d17b105a60b48be682cb05945fb416182c2301a0b7c16f182905f662b8c6682f705dc0b580c518f231ec6348c5718c6314c6228179985a309458c8c2682c7058c5ed813f17b9058e0b18bde82ef31240a28c4a82d703140ba8c30818b05dc0bc816b02ce058c6008c0317f62fbc5f88beb17be03145ee417982e630420bbc171183d05d60ba817302de304a0bac171184105ce6048003181505c660b8141183105be0b0816b180905860b2816117e905960b4816517c905a60b6816917ad05b60b6816f1f223e3c5d8416f80162efa0b6c15f179905ae0b0816717e505860b2816117c505960b4816517a905a60b4816b1f1e3e345d7416b80162ef20b4c15f1795059e0b0816317c105860b2816117a505960b281671f1a3e2c5d6416780162eea0b2c15f1791058e0b08bd102c605947c48f87175105960058bb682c7057c5e2416182c2058c7c58f891755058e0058bb882c32f1c0afcadf1785002e56d8bb4801300245b4800a82bb00245b3800a82b700245b2800a82af00245b1800a82a300245ae800a800f00245a0800a800b00145848006829f00145838006828b001458280068007001458180068003000458080028287000457f80028283000457e8002827f000457d8002827b2b8456e8af482772b7c56d8af282732b745708af0826f2b6c56f8aee826b235c0034133919a001a095c8cb000d04964518002824322640054119912a002a089c893001504463928006821f1c8c003410d8e3e001a085c71b000d042638c8006820f1c5c00340fd8ca6001a07dc651000d03b6325800681b3192400340d58c86001a069c6150005033e3098002819b184400140cb8c16001a063c603000d03162e180028187001c2df80048183000c2da8000817f000c2d98000817b000c2d880008177000c2d680008173000c2d58000816f00242d3800a816b00242d2800a816700242d1800a8163167c00440af8b320022056c597001102ae2c580088153162400440958ac60022048c5610011023e2af8008811b145c00440878a2a0022040c42d001101fe215800880fb10a4004407b85a6001203bc2cf000901d6164800480e70b14002407185820012037c293000101b6145800880d70a1c0044069828a0012033c143000901960a0800480c704f400240618276001202bc1370009013609a80048093044c000403b821a000201bc0b7000900d60598004806302c4002402d815e0012015c07f000100a603b8004804f01d4002402580e20012011c06f000900860358004803f01a4002401d80ce001200dc025000100660028023000d005e002801f000d0056002801d000d004e002801b000d00460028019000d003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3c3478d44279e163c6a212ceeb1df9108e7758efa88433ae40e8441d9d263aa220dce911d5110667498ea6882b3a4475344119cd239fa203ce3d1ca5100e71f8e52880338fc72a43fb839638a20becd9b02f90fde6ce817c87e735cc6c3436b9ae2361a1aacd731b110c8e6a38d5c864335246af400b801634ca0e6c00b1a6106e664181a882c706e40b18c5c8373316463741779eda05da0d8cf6d1ee105c60b88d18833705c468b400b82e2002c68e4173833633f20b8c321036207340dc817302e23312190c19b1a050c760cd8cfe82ef3dbc0bb42559ec2095212bcf5104ad0c6e7a7825686333d2c1b5428f9e520a3a186cf27051d074e79181d283a33b1c0e841cf9d8a073a140cec305020c64767428185023b6a0e5cdeb039507266f381c8836f378c0db41b59bbe06d20becdad02f906ae6d581aa834336a40d0419f9b4a067a185cd390607348c0ddcd0d0367056467b41a9992e05d20acc2f502b206ec0d98cb9192a06a20acc15919d10bd664081d598b231aa0b3cbeb02cd06965f4816682ef07540bb81a51ef505de0bb8f8283ab075417a81a51ef10bd60bb8f80851f0a3c79e830d1e650a3e1478f4683a7074c79d830d1e61074e1478f4483a3074418c8ed283a30a0476f41cf839e0c6476841cf85023b720e5c1cb039e0c2c6fd41cf863a38220e5c31b1c2d07260e481cb061637e20e5c31d1c0d072618d8e14836f06dc0e4830b1bed072618e8e04836f0c6c70941b5836a06dc1858df4836f0c7470141b5863638420bec17d036a0d546dd41b5864237220d5c1d303560d546dc41ab8642371a0d0c1d103420d546db41a1864237120cfc1cf033e0d546da419f8642370a0cdc19b039605cc65f81b683370564676417582ea07240da81ab197505d60ac8cea82cf06841818175033e059c0cd832285e727342118ae285db2024406880f10160bcc45f813d0bd624a417682f4825707c409e890b025624aa174c273058a04e42f882e887df2b8c43886b102421e6a172ca39042104560a1843902360452168c1410cae0b92160cae500860b42120caed094a0b02004c00904810fb60a0827687d7324c3618c9082af13dc0ab84a9065214621f4c3ad16920eba1f3c3b116360eaa0a3c14f094a049c0df811d028d0f96445800914b6272c56b4227844e2bb21f1c7e115d10f863ef8ae8800f001c44d4001800222aa0adc15b15810f7e1f38aea87b3051432a429580020a521ebc46115d90f4e0a1811487a3054421843cf8282020a1e6c13f005d0b5600282d4879711a457643c988be2bb21e2c46515d90e8e2318aec8743053c0a3439f82ae14620c5c18b15c906160c28ae480f3000c03c418183022b920c3c18715c906260c48ae4873b050c373428d800e0a321cdc76f15c905760ae8ad487271f7457440d781ae2b8a1c8c1410c2d0e3e35b8ae2835b1ab457141a38d5e2b8a023c0470bca2b920b9c1ad0346326c0af8c91192632743618c7f190631b462b81728347068c1c781a318ae05cc6378c5903420c0c0ba819f02ce0c8c0cd8be9161a2faa1c7cc6918da315c0b9438d95d218ac54e86f30fb9060e0c18ae48717212c315868884eb2b8c13a805901ad0dfe68f87af1a410de619b81f50715037606e8ae286eb04fc47085f30b9d0dce526837194562e6c511432386462ff212bc2571eb10dae12b8f568347068c644417582ea30a2181c30318710d9e574880d0fc10d8e28484f715ed0c9672083251c850d766ba88111aed0d6e3dd81e5027a0d5e002813a86ab36c40d38dae86a7360c6ba8b3f1aed0d46720893b1c850d3e19b83f107110d1654d8a9715f10d065768a9f054e118219ac23d15f22a5c547433194a60b14511432b95da0a8c2518464859318fc10342738e6a1cec09c41a784e62224571416d8e921d2c09c416b8a1a0b220b4c13f0b9d05963a2873f0271058657684a1044d0126024806f026d0386571817f16360382062c3b9076a2bda005c165065605840b48171198e05b40058c57018a317c0d3815f18e1002e0d3815f02d631d4645800b19490cae0ac8cf082cb341c682832b19e6059467a432b82e2330c0dc81cd03630564677417183620cac0d18c8b02e205ac63b432b9942068c6438c7d18fe327c6498b231921068e0b88c7318ae05ce0b18c5a82e3058c0628c6082c7068c195833102e205cc1918162866305d4615432b860630ea191cbf90bf22fea190cdbd000e36fa18ecdfd000a37fa18dce0b11c6383218cc31915c63b2c2118ec886333b244e68eca861b3cac51d8f2c84af095c57641a59eea05747bb41779efa00247bf416b818a31940bb830302d6310a062c1a5061a05d4062430d860630fa185cdf1057e37ba181cc35014e30da17fcc9119261b6436a813c85f738ec7278e511c82390c71a8b511c590be6406880b03e10a7600082dd05390bd64a38af885e7249449785eb05da04f449f8af885db24f4176429d853a0a52178ca2b173a2892177cf0f09663c42176c94302790ba632c85d30b9d0b964ad86210c2d0b8e32b8659027103f65748a9d0fbd032e3ce8107019604f206ccae301b203f435742db85b6208411941e783ce2bda083c799020e1e7216dc825105207c216bc8810e0a1e62169c09d02750b460f28180859f2a245cf8a9083230d1c0c842cd944a2e3c51642cb9566) (ReplayFast.packedGroup 6 0x103c15e83ae81332b8c04c80dc8b4f0cdc29045a5834e099c3fe45a38bb6242a2d0ceb5039d07ee4ef81fa8b3f17d43cc459d92aa2a7428b459b93a6149a2abc5ef0aad159e57180dd1622037a18ec31d0845056601781590536071c684428995c60374589828885033a7c2b38eb10501036e571805f01b503ce6498c9101e6150457145999c822d44721459791be28ec516459590022e143ff4593894a04a424c459195c6099c06e458f82a6055409b458d82ca288a080c49702020414161458b9ac20d742c4cd691afd0e6e57285df0735161e0e1818c8013222c00443539b0a0d4c6b08d6885df0f3409b42939e1e3c4417782928aab35d42aa8d7683c72b94125818483bf077c0f18af6823f047c3798ae48b0702841e7457f8aca3bda2bdc2a5070515e615f83e687070e2458b83828aeb0a9409d4573814a0eb2084c1090f3d15c60ef81e3018915b6572811f030d00b60bf802d01ad047e08f8aec80e715a400f8073027515ae1a88e4a8ad32b8c072809b01b914c668f8d2103ba079409d452d814a0e9a031c18300c60612295c70d0e161252210c0e901d62bda03dc07b02750fee01e832382aa060a000c27b0a62000218ec52b08410a06295828082f705ec18e419f8966067a0dbc4b3036d072625981c8833712cc1fd417382f6066a0b3c17b02e5003e0b3817b001d05c60bd8170836705ec0b381b28413059c0bd820882b305ec0b38158805f05ec0b3802e835305ec0b381a882bf05ec0b3815e8643002c191430d80160c820d2c1a50619095e0d282568637069418d41d3834a074a212c52d0849108e2968422839f14ac0e741d18a563aec0e845678a5a3b9a2b2c52d1dd105764dd815c8ac7197432f8178898f131c51d826e8ac304dc0c882bb074d157e42585508abb060c01281888aaf19643a2844e8aab20ac413813c883f2b8c20f80dd02fe028402d81368aa321e43a188428987230c261454f92b2256c09c454d866e07d413843c78bea296449243c187820f1c57b454985ba0b8409b4547956a1c2c4014449959611222a2c3f504e1150664986c3192114fe57585808737216c1cd453782ce05ec017829b06fd14d61928e350a673864710421f95d60fd410f452984aa0c6413f85288a63237447081388a4f16142be82ce839b103c19b83a6801705ec0e685311a1214bc293800a8a63066c005452f838e33ca296cee113c23b8a0bdcaed196a32dc296817b15d114b608f8ae4834b3cdc529416782ce178c0d2452b9d7e26f475e45299ee605da293c17302e102c624884950162125a28cc1550a3d06b61bf8cf481a7055428c404f81a6033c0d64033809e00cc1e6450f8a1e1404513443d837e10f223fc93908fd149626f84530275148e15a83b707cd148615e840f0761147e02d851980720f3228bcab7095d145655b855b0761144e5bb868688e318cc23845118d7e1b0457c43ed8c720fb2284c85b0bbe08aa283c40f14a612b2282c85710be08ca281c29f057113fe52985f5124904361c9810d07c50ae615c829489fb00f41e6423f95c618fc11f4085812e021227dc6c70d8a2be204fc09f010513d612c8f1681db0b8416e84be81ab03b406a81a289e7049c252821c89db125c107c53b041d05d67448e9e82c718e43fe415f82c6057c0ba44e99c4238d2273cae502961372270ca21143a2a2a26fc08b077609c20e3cd1f038e348226ecae5027610c401f818a88ef24e423b44db827e04da24cc495168e126226cc0a501ad13462ad854b095d133e6a68d54899b277426144c985761242261c8b1000112862a184a10929130617582e7026d12fe0f481eb026d12f64948b9512550a0e51c8282896f347c3da8d208967376413d8dda892f128424b44af951e2e9c54644a79012129a232c2f908c912b61798413125217d457144ab8576093a254cae304d6035a253c80f15f110fe7468ea2810b02141e7405d80ba10fa043c08715ed128e0f8813d117a24ba24ec8c7149624ba24bc49f15ed123e1368af68917099c57144859aaa35a223bc477172a11fe2f68a53125511f64838b93121111de2f68a53125111d6311839088e32034400446b893e13e424c4469936e177c315885b0d09119e571826701ad119640188010e0218cc0f844638a96156c544446193ba05e40b6816888bf12441d3870d014e201222dca4508b328c451644438a72110a0c5cae5030a2c940c54453854a0edc1c444518c661aec35c444f8baa05a2226c7410e7a04e2099c925125204cc065444b887210dc09b44498e86294c5114447885e14e454744458a3e110e2178a8a888310ec218808b04e110fe01c814d079910f608e8188887706fc0e181f4886706045978182886306fc0e1813a885f14fc576442d95ca010c0e18186885719841c8435b85163a8a185c4a10a86126a0dace1d1c6d067e0cf81b4860735ec6c741b38366359217acd511ac90a3e6a88d6a82b3056469d400f801e345213bccf91a2908260078d0e837733e468741b383660c2c6a941b382b20c0c69e4159805e06ec693402f801e06cc688400f8352056467d400d801e003409f805b041200ba041c141011207ac04141d58f6a07741ad41b992c2187c0a0863b04ed058e0b181b882eb058c641817505ea32620d4c163035207546424257851e095a18dc28f06350c36186831a8853))) (q (q (ReplayFast.packedGroup 6 0x8ce552887116e208cc321827c8d6322d4499890a8c9f2b2c32741f395d207cc28283e28d2316142be8a9d1515190654e86408ca7144407d45738ca62b8a2aacc6919ea2b945718c7d0a8205621abc41307bd085e2098572842b35d46bb8555042e08541ab42538382094a176c4a713860bb229bcc6919ea1a4414d80050a6d1abe46183c6810f047404346ad8f6e001a317cae5049618ba2b5c56b0c751a1e71a86808c430f4c71a8686847b26dc310897516b6169a08ccaa90c6a17d408c823d0466190a323c64715c51aae21885bd080a00c22eec7050bb919ce20986728d4f0cdc06283e88c5f2b94022862e8a3f0cdc06283b0884b10940d4851f18d11a9608181008a330bac28c46a38aae1a8608781788d3f05e434dc16506e101ee237846d094a01ea1fdcae509e20fea34ccd9703551a5e69485288d2713c4576469198d233d4572829b02b21a3e25b82fe8d1b054c097460f8322183a344c1d51a411a1e1c5865b0d03392c31d467f953a2a2a33cc04503c519de57184dd03de026a33ace751d1119ce05083a6897312e4788466b8536355a334c3710ba6289a333ca2d14760f5a331c29b05e90b4e19b81f505a5198619b83de8cbf0bd4051465d9c9618ec73a45e98bd21e6a1fdc3fb15c9196e7408e7b0635195e744828085a70ec41d682b105a519566c981a0883b0a6c6ab8d6880f70ec4018807a836731a45718c7d0a8206ca18dce8d083a0d6c18e85a1084e15fc7838f1703a60c6a2f8c2b7052916fe1e08097075d12ee05080d6897312e425d813a84a7094c0c2409b8136159a0b4c5bf027217c40b44653814a035a328c1ef0511193e54e8a8a8c9b35d44088d768c972a54257439d8e0a0e72077c3cb078a10bc0774649814e11d2323c42101c119162f98168821f18841f64109821e042226cc41309b1190e4e189288c832ad4257461d92562dcc49743198be2113a13fc31904fd171612382428a6f34dc30e41599a6e315c0ac44119a6e315c29b438b8b8a1042142c5c50509003e62b800e8367315c69b81b28413315c104402f98ae00ba0afcc5702bd0a6e69b829a864334dc190400b9a6e002c6a38d5e84ab0e2c12a427f871609fa31dc5c51cc116ce69b8d428a5334dc69f43d38b8a399216dc1f1097907ce16d81f3046500f643c85ef0b65003601e800c84c3046c1e94059807a0162077c11f0725026613080ef0131023e4e384fe810f0f1404383d7011e0f1218dc38b063614a219dc33b0b950dce4e983728c6b17d4529879c8c632b940228ae5023618be2788182822f048c08b83d28c332b941258a3b15da10f427345998b3238b21c5cf5b0ab63d72186cd371a860c321a9cd6f06a503ee3448b6d0d19031e3e9838b0d0a031c07d40bb817617cc30c462d8afe3c1a314c74306e5028e181819e8107028c19e80828c4f0ebc58f83b08c470a9c1e4461d98ae0dfc572853101e6056230dc11d030d186616284bc8c2f0d341f883de8c2b315c5718c7d0a8200ba0d4cc570351184e2d78e388c23239447381388c1f04dc05183a686c30d841d841a98352057c2a08c7e866703dc19983d086472b9401c83228c1b2a74268460b808e0114485401f95c6099c00f460795da04ec15280648a5b156429645758aea07d4303813a8c130eec04d83e88c0f0b0c16a4605834235fc6c943a987520e9a301c2410c010ea65a983a88c0307d429183ad013604ea2ffc70b13dd0d9e576811d094a0f22086c367021912ce08d83d6806f0e0401b8388825f04bc08a41a1896606820cfc4b3033d06ae25981aa87ef12cc1fb417d896605f200fcae308260cdc05283e9003e07d2177c4c105dd0a8609d81f505420e1a2fecaed026e046c2fdcaed08960b0c11345f78e8621e43ce45eb86720ab414a43cd93a6292c5164057875a0eac17982bf125d013602b804d0311016602c83cc8bcf00fc0f281e28bcb2b8c2c8c0a50b211636529858c80630ec401883a68bc7152c2ad8a9089532b8c02f84a88bc3196c42588428bbb030405e85f50b65133e6c1835306ba133a2edcae300be03822eccac915622a3a2e9ca3b13c20f5a083c5f510f2041a2e8c8810e16201a08fc11f15d1173e574862307250186030849a8b9b157c1c945cb869a2a222e4c42f0a722a42259cda10abe367a0b8c4b302e2171c689417182e234b22e3cd1f1a422ce468445c59cb20d3472b45c38cbe113a2e0cae9153a18ac08f884b0725146e217851b152116fe3308663027116f60e281c115ed16ee5168b8d144516e65718413003d05ae0b5850d057a2d7c24945b78ece1dac1c945b599ea09dc5728d291a56071c68481ba821b043409e45b382ca1e621f9cacb02da21d432d8842869b0d34575423f95c6271c11f435587e60d546ba8d771ada2cfc6b045658cc2198c0bc442598fa315c0af442391ce24dc52285f10979009657683c50312060c01282c283a3074421241b783a2108a0d0c1a1036d05ce0b98d2c896705c469744258aca10920e5c5651df107260e484b3039638aa2d8c1c91c4d16be0e48e24839f3adc0e7455f90c22ba2281c65b0abd0cfe173833f0a0500265288008887b10f457244c391ba130a2d6caeb081e0b641ef44cd91ca1332256c40f095910ae311842a8aaf239c2ab429d886e0d1c15d829c8b5718bc30d842a84ef05ec13b45a9866e) (ReplayFast.packedGroup 6 0xfe42d6407b80f60f4c52e84cb12b625645438a850d350a6e32a8d550b1501ee57683d314ba132c03d8aeb13c2256c4ac816506e216120f2cab50b3501ee03d8b4715ca0f4c4ad895914ba132c57585850d3e25542ab8ae308260d3418983df15d60ddc1f984fc80f733d40b38d091a260f4c4ad8a5d12b22bac2c284cb0d3e155c63f815f037604640b288e704de28ec4aa8ae308260dc44e98eff0baa3c7c755834d1e92362c716835106ea358467a8167029a356c6b684cf00160d5434c819b080e3bbc12c8e8115ca2ba46a5862b1aaa162c32a85b11c72393c0b8822b0d0238d47118233053614dc68f8d210ce2079403d80ee87a70f4c0d843f78e862b2c224884b0ac600f21e9c3d30b3a2ba21f9c46d07950fb6516826f0e8a05e21e9c4cb000508ce6b08232878b1fb41f0439181420fa20bbc633100905ce0b981768717076409d43498b6238e219fc1f1094617b425e431b814e0912117c22f15c50c662c58654852f057c0dd42959c7209567278168847f069c121423d95c617d4440823e84672ba46a5835d0cbd072670c81c8845f028406f422b82da0c6a043c8c1010d07867478ea2839f347c0f08d20839306d41a88680836315f457541ab8d12347a0cfc8e10cb20c620cdc3f7039105f60be81c8830f0fdc0cd417582fa066a0b9c255036105c61e9838a82db0f4c73d416987a639e20a9c1730b6505360b885b2826b36640d541199a5614a2083c88b046502ee05c80ba817f179c57240b18776156419b840f013a0af41d94001817e030400040ad93c21112055c57d15d502a630f83ec81330a5c2f54095886e0cfa043c959099900360aa800c80ff2b8c21080dc80b30b840a6805880e712e4787403d90e6210a012c09915c5006e14d828e80072bac19b801b01622bb4574864f13a6277c4ee89e1153a1344565800315d62b9452e802509f2142c15488df007a0afc23783cb00fe143446f8ae914ba1874215807280ff2b8c2098ae315da2b94125814b04d619dc2b482af028e18642778095144e10840b6883d0c92159a039c8df02da05a447d850e807b006c0588aed004a2ba432789d3153a13444f0800315d62b940398ae90c9e2774565842b10ea00f2039c07f015602a42e083d6807b05b42f0402580361d0c0588ae90c9e2bb44f08a9d09a22b2c0018aeb15ca29740568025057e11bc15a82bb057a0f2c05488df144e28ec15783c50236041c5718413010e08bc025402580361d0c0588ae90c9e278454e84d11596000c5758a5d007a2b8c209803111be289c5728a3b049608dc2e0802480972b8c2b4807301c204ec050804b026d041e46f87430aca187408385f511f607c42d58460818f05d40e7403d803602c4574800315d608dc565864f0aca1544426887913ba277c3a18a9d095e2bb44f084d115ca29742ec842b0c2205e4513803d0bde28ec518852b0bee04642f3840f00f502c600d8a5d15da14e4565874311be1704334407f8552142c59584f915c6104c1f384a1092a1aac210807b007e014403c80e100fe098c058409183122c2c0c340578b6a14a2001caeb00362ba452e862b109626dc02b8aeb0692152c574801b15da02444db884b0c562b9452e815315c6104c54e80030a720f2a02bc64f153a13442b1839307c61a1406385d5066e22d40bc897508ea08f45ad8135014e237c02b400388de01ec1f38003021a22d44d6897482a726dc574884b0c5608ac21585d50a722b2c2e083f30d422394333409193c210d4327408d95ca092c0a9863080db02a40488af6803702b40cf8559052a2cec0f581e9044208c4575856f15da006c5748aeb0d461a4200dcae3014a104c23380dd0ac2006c0c5808d00da1a9a14acae90c56067c2ac86b315ca2974575858503f610b43a3837113c2237c26382af003e27744f0815302aa06442ab82e302f20e440a080a7052a163a216cae90d66067c3158a9d085a2ba43598aeb0b0a2a742ab84ba885b2b8c13382430abe10b214ac56105760f6c14a44fd866e0f7c1b283b089771a84545442d895e1fd41f1430d95d60cdc181c3f107bd05765618a3510be05720d0cae50496052c15484dc833f2bac19b8d8b15d20d7467a816702e216cc6a58d591ac235b46c18d9703561acc5758691060614a46aa858b1b2606842d88aed04b23bbc2c2830d06aa05f40e486411dfe3d2478f819f085a2ba4575860d081e0c4c290836507bd10b61a88e191d5638b42018e2105f61882181c5b502be1a8c63f419f86a2237c574862b0d662bac57682591dde15bc2c28691015a1ad46a58d8b153a12bc5588aa90c823bfc3068f4915ca2974278829d055e1af47168eab0d86104c0cf8b2b029609ac21682bf08de0f14077811b0a0a187449585f9097613f20cfccf502ce05c418685b31ab20d540be835d1ac235b46c18d9703560724203860d15ca3c7c68486a318fe057c2da81bb0a5235542c58d93034216c471c8e4f07a60e2c32d863b1c9638d4711819f06060bd414d8d1f1a42079430046c395c61a8a27ec1370a9213f235ecaeb07e216b235bc2b5027510b61548ae509e200c425086ab027610b4021811f0b9a061235acae913c22bac34846b395d615f22eec8810bb903e664980f91921190e2028af687972bb41e58b2507450a1e2108286810f2bb407480eb010e07ba215c6390855)) (q (ReplayFast.packedGroup 6 0x16be5718c7d0a8208222d6c6970a5e057a2d5c23909990ac620780150562070a2d1c8e307bd0c3620782d90619166e1a2827d1521164619b852488a710c41df83c30b79065e02f8196806b0cdc2a68453006a04ea0afc15f0d2e04642e38296864315946898119030a33d414b407b95ca33cc1bf807a82170c84085417d851e0f9c1aa852b02f9003e2b2800e82d339440b4416d9ca205b20b8ce5102e1162e727816c880316c420045898b6238ea2c3c5af0801160e2d78e3a82a7054c6ac453d82a6356a005c153001505360a68d5887cf05346ad428f829a002a0acc159051d0bd60ac82f484ef05646ab41a9835209da0bdc1a902f5057e0af82768717189c1f341e38296078a1c0c58f070102d605a838a86830d0457640818e56020227cc4f915c50ff619e83fc8293052429e434b8696160a087c95b021d0e6e05e839a8af7153c34845738b0a2baa2b6cd4b06b1042e1aa810a8893237c224417d8d3205f2085c10b02f9159e4f0832a8acb057c0bd4555826205aa295cd6106ba14aa2a8c0e5011603420c6c4f103190216042813a8a972bac2be453d825a04521bac37515d514e61db857a88db11b45764425857a0e9a164c8810e0a0b2202bcae5084a015a289c2f307bd125609484a509290e0625f812f026d07f6289868a81031c140fe406d87020e1c040806c898b238c1ef440b8982102a219c5f50865082e0a5820a88a32aa432543e7875e0f9c053855b0ff90616684837f079d042e1ac869880430444085879e803b007401081848807238c51d84c50599100620084030b3238e20ddc1a9037504ce2fa888108a204ca219c9c70d710cfe46f833e879f344c34b41dd81120f3a0c0cae5086606040ee863484d32b2c4e9862884b7096c1348af68a6f2b8c20985908a63220431f87fc8a5735b46c1428994720a22294c87111162be228fce2d06a21a1a261ca530b3d0e2e1db85710715102620483b50c4d070e19b84c2837b29342ff405580aa070c0de42d3881e0b4a28dc55b0a3510f657284f115ca10f421d81f50086062a271ca3b09c628aa1a7c42f0a72132a1a3c2a7069d0a7e14f83468a3b0cdc229450f8086161a285c42f09a10e16045838483c704ec218803f03c5140e2ac856081b32b8c2fa80d888d304b410e42c788d2216c3158b7f058d14065758413061913f61fa854c89f3099c2b944ef86c204da1e5cae3014216e21cfc241079506262de8188837f24ec1cf418d837e04740c644e18b022baa26ec42f0a3a2a42267c9d31496288a266cab315110f2e576813b05860f2a208c5590c1d0246572811d037e0242165c23905950566208815915c9113e470844e891717e42fa848b01ad054e0a98d1f029a059c67a8cf3166e34821cdc0c10735132e5488ba115150176175805c836325640d8415d95360572263c6430a3d004600a80110855005e00c801708550d06217834116be188a22cca4308b10aa62ac82a8898707d431344b985ce0bac25f82e70982163c09744b395c602942dc443388662b92251cacb0a050e6e572827314720e6a1e5c2a507951266575858082032bb40b7808b058603ba07fc1010d4a03fc161439b8dda0e6a016cae3082e017c01642db94a60b6a247c3f501120e02112c5f314a60892237ca91085e181a236c29f0745102e575841707bd0e161dd838487fb02242c1406180c21242159c3fd0a7a0a9c1c440dd95c603ac20580dc85470acc09d406595da04ec151806486c312cc57643599aaa35bc267433986b20d8215dc33905760f9a233ca3b14720622230c40f057a00c2226c5e30ce5094e1298ae4888b0aec296443795c6105c25444359272168a04dcae301ca026a048c09115c90cb6196839e885714c4572837e87a72b940fa843b0c35098e2b7857715ed05fe46f8a3b09ca0f3207acab50c66201a028cae30586125c028826301ea05fa159c2c30566126a163c9b70bbe1a0a144c5df058d024e57181ef0276024c144429191be0a421a3c34707a50f4614284148603097424742fb89620e7a14ac0eb07a108ce09381bc80eb35542c4865480e301c403a831e8457049c25284988363276426141359afe04d20cfc9e1144506762d7829480f706a4215400394ba000c0ce850100f5067657488df07ed000e001857d15d5000e574807b0362000c7a4859d069a256c575858503ca3bfc7558e8115d20d746b08cf502ce05346a58d591ada360c005836b1b161a640cd85011e3e14347168ae5038e2bb47778259033e2bb412c8eef1dfe3aac5758e8115d22a741ae8d6119ea059c0a68d4b1ab235b46c1800b06d6362c34c819b0a023c7c2868e2d15ca052c0e38693033a2b940a58434833b31a431581a904ee1a5c6aa858b0caa16c471c840105f608cc2aa819d08260c041f9419f9c320d441b885af080605e471c8e4f02e208ac3408e351c4219542c58d550d2e09dc0af819f18fd0c0617e830107bd10d60ce83f88027004c008801509b910b672781708007000c575857c836706cc051835d15d1000e001895912b6059217dce2305f638d40b8842d0455000e574859d153a1384001442d86a21a020d8c4cb03621674001442b84ee1a5a1fcc67915c90fce0c5856d0b990f4e17385f0874326044c1892486ef07641d0407b80f60f4c4ad8a5d12b211342658acb0d3e17cc46f85c286eb) (ReplayFast.packedGroup 6 0x274c52588e30c31022e00980910a490196046854880832bb475585eb00ca0d4470c82590afe01042ce84d71e3e3bfc2b98e2d06ba35846c5808b19ea059c1478175080e3bbc077809707ce14ac34c8613062e0c646a58d5481df15fc471857309ae010454e8a8b12b625642c6409799ea057c63f8557021e05e2045c4d7050501965758621031a15fc020859d0496052c1ea856f0aee0f741ed80650c420104315857f153a15cc04585b7070d022e020862107aa15dc2b7824b008a18ac278814b054e216c1c680ef0a1e03fc08080d080cb004c317808d0a92019422b845501120de2032c621049601140a5818b038a13c4129862f0026063404b8543169216f42df82c300ca078c229845d0115025e0d083c1012e0eb2045c32f05a9010657682e906a2386412c8e6d09ae3c7c77f85731c5a0d746b085eb0afe362c755808b19ea059c1478175080e0a141ff804113c2135c2b988e30afe2adc544896112be16321ffcd4b029a14ac34c819d1dde0a82174c0410c42092c0a5818d15d60a9c278843907ba1524044848f09fa1154287404195da39b402083511c5a38642f58d8b06ba35841748cf502ce0a3c0ba8407050a096426b8f1f1dfe15cc2bf8eab1dde18a41ff857300820ba47778eab1cda0d447168e190bd6362c1ae8d6119ea059c1478175080e0a1412c84d71e3e3bfc2bf861b07ce14ac34c819d0516106418e8427034a05cc13f81d31e2e18b42d081e11cea147c18c8d4b1aa918a6150819d0d3214ac6a5814c8c3733d40af8c7f081b06e42ab817887ff15cc02082e91dde3aac73683511c5a38642f58d8b06ba358467a8167051e05d4203828504b2135c78f8eff0afe0ffc471857309ae15fc55b8a8912c2257c2c643ff8542067434c86290a550ba626b828285433a04145840c8117135c141406d956e08e454440418c42092c0a5804509e20a9c0368aeb054e1884278818d07fe135c2b9824b02960f74170861b13ba277c42d808b05420054287811b0a92050404482e9008101b6046818b04a6071457583ff0aee0f742a4808900da0342020c04115c50a861ff808b0541186e47185bb14a5134e22a8590870f238c4f084d3144a186c545408b81160eec1c3463b956a0b3a318caeb0b6118a66a5814c8c431884575462395c607bc2dc42a182020a82310cae50435175e46f8a3912b6153c13985d705ca245c23e461b8e761cd42a7428995ca216c14441d186ba358470c8d550632388410984190cc6028c0e48e7503c216840e88427034a05cc13f81d31e2e3bbc31646198b0216142dd409b95c6104c04d44f5856a15d212bc2811de60dac27a81d304fe095a29ac33709bd106e51c86110599103620a8534862f3864740851f1c42103425a835b062e106a2ffc27f02e5001e43780068b170564302457f95d615f2283cf1f03a5119644084ff0a0e2634232440d86a2162a075cae3081a03ac06d4535863a14d2032caed09e20192119c431046604ea297c28b085310640f0841b836e10a2188c1a508350a5618883070529095e12b8172801f057c297800e8a6b10fc214425784ae13b612c835486873bcc1a144e59c5a0d4420343a39c320e8a214c4270b420694316841b82e63c5c0e9827e8397072c214436b83963c221aac57f08510d0e2bf8f08862f3a3420d428f851e0daa005c00b06d50c0e14783548563002c1aa41a59e92069213fcf4904fd02ce05984ec83c7078c572421186062baa0c6c14b031902de27282108033006415840b5816e02d217dc53515c509de27582fa82b309dc0ac416982d2177a13bc11904ed0a261448ae4813f0d0c04f422b8a1a08aa007c00f0d2d0c3e18b830f07bd147e70c85fe8747388428f8e7486070b6418141fd8a2207f213dc27b0745065e05081968bd717ac270460d895a0f7a0cece191c5a0d440ce4327864e04ea300c44706c117fe710851e80eb352c03a45f79a9617322f8c933117224aa1adce8106b605b474641999d020a2c20a416d8b1606640b645ef8b2e024213acae3014a104c13a45ed851a03122efce2d0692177a1abc35715d5132622584c888d310e4234403d8e8600f22f5c8df07ed179e339844a8ad7388c71a856a831b092c022818c8bc30cdc209860088832b94220818a8bbf0d4412a41b59c3207240da816c82ef20340bb45db9a960a6a2ecc6c10d7e166a2e6c01b0b6516b668985ac8b8f0d7409a40d795c6105c06b84c08b871a040b640d78056035a01bc037073d152e1a1838085bf0b7c2a5422b84560a8a0b4c34902d1084e71082128aab19ac00d40f78ab21552028cae3058603dc02842138b12084a2a5c8e31496288a26ac9e10e8e1354511421194760842104ca3b09ca0b320d4cd09055608240d44535855614d2167c2cf0a9514d66848c7d18d2150410483ea82d3095429a8168876707d419b83b28b8314ac6a683588b732b8c13585da89b31364571459985ea198c07981aa85f7076c17d43eb95c631f41f581a8896b10b40cc81708643129419041858232061467a43218252124a186c30d15d50aae6848320842709540b481998b3238d202dcae300b60662107c213096a083a149caeb0b0106a633581ad04ed03c603980f1052504660d486970232171c0dd4065855601922d9c5b315d116d600d85b386ba18121f9cae509e20fca2d8c5810491)))) (q (q (ReplayFast.packedGroup 6 0x143421d83b9076a12340fa80af00a906d62a08c69001e362c0da83191a9635520dac1e115da3bbc6c58e191ac231a40bd835d051e05d42a0800f07ce14ac34c858715d6160478f85731d5638842c484b504a6084c0da8e6d01460b1c67a8d4b05e906ce684809105f60f9c18c83531c421a642c4858701e206cc1b9863b0e7e39b404ccd4b039239d404c41b39d5638646c58d6118d205ec1ae828f02ea161c710858901e222045758581057a103c78f8573066e094c0fb82131cda2a740d985e308c206aa0e4c1c901460a0c06140818102106a12ec3511c3238b4309842d15d6160478f85731d023aac12b81e51cda0a2c12c815084af3bfc12c831684a73bfc12c82a08367358457585811e3e15cc7558d8b058e079467a8eff036609640da82a0849f02541c0412f85d60b9c20782bd025e1042115c33d0721084612d85c483ef189435d8633101a11c41ec83bd0a29056663485cd0d1e05620f1c5cd06fe193467a858a83c315f457541cb8c6e20342ca40c79d020a2c06341c598d202440d4866b0383324c64880f30daa06aa0d6c6a904a1068646f83cc832f1e3418d84a8831f0a2c0f0418d9a1206ea06dc4b10791008e011818a805b2b8c209826b086e0af401680db074a0144127418983ae08420a8c16902a106161f8866082ff2bac0b6c4170421057e571826b032d03ae52985f505ae153c52980ea82af053418141519c4210fc71a85a10d0219d4039412d82da0a82093c7bb0bd1030e6848c6915ca33d40dd80c280e71064140831d00e5044e63485ae81e310b425a83250a65030e33181ad0185026e2b58e7480e73bcc04d402595c6104c080853700e60094078410195c6099c25940ef853a0e02075c6a1021e177419840c398d2198c25b82f50b32030c17f409d95620f9204dc36b03960c4204cce211e3e3bbc57682cb1d0206641ad8eab05163a2418e85a104ad02460bd8184806339b42728030811713d409d4041956e0102009caed00262baa02ec4c9026d00c62ef8285054100ae0b28372802700c4009802b07ea14d2009c03113a6004c2b9863a8057274c2b9863a80271884018857302fe292c4e985eb00560994125814b048615dc2b7858107ea237c1e685bb002602440f184fd0b2205bc217853b069e172422d8a3500ba12fc156808b03861154202818881170ab404c83db03850176125814b00720c8c0c5811f0b7a0e4c1f08151022609f2018c02b01ee00c2020c955151d00c646f80410056156419b8031013a026c1dd83ab075a0afc17984fe806300ac2ac85eb04ca1884125814b048616042b9805d153a00c402e88df0b0215cc348895b12b21632018c9e113ba0aa45298431011600c4172408b8026022c0c5405d87ea0cdc020802b0ab217ac13286210496052c12181eb0b0215cc02e89e1055203ac2c0828281d7004c220808b858600e425584be80bb0fd419b85590aee15bc125814b0436017422580390882062c15a85390382071429d84c680bb294c2f781a0808315fc020833707ea167426f404191be15fc3108573005617ac132824b0296090c0f5821b0b3a052c125801305860fd419b855900ba278415484ab0082110202ec14b0496004c1fa834f0b220824048404180720e02018c7570ea6173c139402b95da2bac2bf802b13a615cc31d8ab50b962a4421785390c420fd426f824b029618c4273817f012100ae57680410afe022c2ce80eb02d6049c09682bd0c422bac02e840f0b020644018802b13c20684141402b808215fc045859d01d605ac096862115d601740c885eb057a103c1d38031076216040938573153a092c0a58a8b12b62564077844b0056090c2b7818f0202139c1e183bf01660c02077c08b0afe2a742b98a8b12b203ac2ce804115d6103c15e816b025a188402e819100620dd42c081270e1a092c0a5822b034207dc0774101947209cc17840eb8ae6022c54e80410a1a18842a185530bc613444f089df0a9e2bac27980eb0aad03be2eb801281d72b8c075862304d6017c2b786470b7a02ce2758156815f1434136825d0602125c196409795c609ac016408b95da1884020857315d60fd4286824b0296160415e840f066e137c10f830701162784279857500260a0a045c04115d6103c10f830707ea0cdc26f82bd0c42092c0a5808b15d61604141408b802615d42018090808301044e9808b0c7615ca045c04111be292c4e986210ae615fc55a8aed02fe2a44217824b02962bac24c83f50b76004c0488590808317ac0208aed15d6160478f8eab06ba35840458cf502ce0a3c6c580b31c3205d47168351080e096477785730afe025c2ce8eff043e104c0578c7d0a56057c34c8613062e0c646a58d548167022c5768621029618bc08f8097153a010431583e110222bac2b7824b029601140c581c509e2094c10f843d080a098c2a180b2815f059c6a5814c812f2bb457583f50bd63aac736835d1ac2022c67a8167051e3bfc0208e2d0afe362c12c858111be3c7c1a88573012e38640ba8407050a0cdc10f835705e62b8c63e815f07ce14ac34c819d08ca3bbc15040978c42052c125808b00262bac1fa8041008a063427883f904a6071421e8337043e164415980af080a09e2045caeb05061602020caeb0c4215fc020857313a62ad4576817f152210bc31d85cb0496052c1fa808b0082) (q (ReplayFast.packedGroup 6 0x26663f81c506a61a643098257003e005c2fb407d80ae362c57681e100ce274c7778ba71d562bac571855702f201f478f858080fb0d447168e1918d205ec08c83e7060605d4203861507d60d4c34c8613085a2b8c08780f480f72bac10d805706a238b46c58e191ac231a40bd835d051e05d420381e100f61674736828500ce2bb44e982591dfe3bbc5d3861b07ce14ac34c8e6d033a2bac7558d8b1a9616046aa8f1f06320e8c297407b95d601ec67a821a80f7078402b83511c5a362c70c8d6118d205ec1ae828f02ea101c5768eef02320f9c295869900f5015e5768aeb00ce27844e98057081a026403e40b383c607042e6409995c6105c15e85590202029424a83b280fb2bac2c0809915d6160414181e100ae16747368d8b1c323584634817b06ba0a3c0ba80670c360f9c29586990b0e0a1467a8aeb081a160478f89d315da31fc12c8eff1dde2e9c4f08eab051601f468481bb038a0c647108213085239d46a581c881330a0c572405780ce2bb402b82930166274c575809881670a0c572405781662bac10d805681672b9405940f59cda095412940b395d6086a02bcd8b00ae31fc576806713c207844e9807d1a1233d463481bb038a0c6470c8e2102f602441f3852b0d3216247558eef1dfe096457585811e3e2e9c6b0835d051e05d42c384b503320c7421381a502e609fc0e98f170c5a16841ad8d4b039101f65758ae3057a103c2868149012e16e402f820b02be0cdc279830b098201ac126857707be0c7c03e80290b7a2bdc059813a80af2bac0f0806713a62bb42c08f1f1b1638646b08c6902f60d741478175081e3bbc5d38eab0aae22040bc81410c3e043c05486391cda29f43fe80950e1a163c08a84c1026e088c284805707ce14ac34c8587050a094c10983191a96355203dcd8b1a960a6c12e406795d607842b9858114a60dc439f874500da078457585810ae601ec52983511c5a362c70c8c6902f6086c67a811907ce0c0c0ba840715ca165c7778aed066e019c07a806715d607842c0857300f6001a07acae3082603d408085590a5a120c30140f59b1614ac34c85db04b9023e52988df0372023c460869a800f17d446f845b14a6057455a88810e16027454882ed0bb22a5c07a85d10c7200ac35788c30be2270c23f861d037a04f42cd85050222001a033caeb03c216042b9807b14a60dc439f8745066e0d447168d8b1c3231a40bd821b19ea04641f3830302ea101c57287470b2e237c7778aed027e2b8c209812f0ab2007c1338217014a14b409484a50482090c1dc83b5041a122c15f847b048e098c03381bf125504be1a88e2d15d6160478f85731d56362c70c852b0d3215ec097413f95d616042b98a5306e21cfc3a283511c5a362c70c8c6902f6086c67a811907ce0c0c0ba84071e3e3aac09f86990c2610b4129819d1cda2a742a784ba827f05ec08c83e71a960d62097c6131cda10b40ce825280f72bac2c081e10ae602bc03d40c186e61cfc3a285aa817b0c2404540b9956e18fc440806d09961cfc382839d0faa201a057cab71512257c4b08a530d3501ee57580af00f62bac2c0857315da02641b9874715d60cdc207856f057a1a342ac85a7012a04bc20483b90c1e00cc1ef82d306720d7c1b384eb0422098a057c21b15c9026619b840f0ade0af434685590b4e025420483b90c1e0bac0aa803305a60c8427b821106c502062ab85810ae615ec05e80c114a61a6a03dcaeb03c2160478f85731d562bb46c58e1918d205ec6b0835d051e05d403d8d8b1c323584634817b06ba0a3c0ba81e115d616042b98eef15da02046c58e191ac231a40bd835d051e05d4575858103c20af4207815d1e3e15cc7778eab15da155c44080af013202bc44081e10ae6082c2af80b904a22ad42a3869d0d2a2a443eb80fa8173362c70c8d6118d205ec1ae828f02ea2bac6a5814d0a561a642c3858103c23c7c2b98eef1d562bb405c85810ae61a444ac810f14a61a6a05cce6d050a094c10983191aaa06cc08c40999a1202441f3852b0d32161c19b860903ee06ac0a18e6d050a06d41298a4d0532094455a8547035a1a6c34e8a91101e002447287d10fae1164329408195c631fc0408d8b1c3235841ae828f02ea2bac20785810ae6057c6a5814d0a561a642c380990b0215cc348895912b6294c34d40999cda0a1404c819706e502665758d4b0296160478f85731d56362c70c82530292025410984c1026e0c6410d80571aa90206684809107ce14ac34c8587027e16c41b9863b19ea1cfc3a28e6d03760a140e283191c42162404c407b95ca33cc03d839b06fe0924397808107ce3bfc1448371017214ac12c87870af61a641458d091cda161c0dd82851a96074209fceef1a12362c634817b01220f9c29586991c3235841ae828f02ea161c57585811e3e15cc755826515d6025419b82bd081e15cc54e85270286178c28a813f11ce19cc1b683690896082427742659cda0a141298213063207140dd8cf506fe06d66c5817b07ce14ac34c8e1904260c6433581b30375050e5758337081e15cc54e85270af6178c28a81430ce60d9420541b3843633d2057caeb0b02155c6c58e191ac231a40bd835d051e05d40f085731dde2bb463e81b311022bac2c082bd0ade15cc576814b036a293414c82510a8e1a6c053881111ca16a40e681470412) (ReplayFast.packedGroup 6 0x31a40bd8d61051e05d420380250ae62bac2c0859d1cda0a147558eef15da3c7c1418cf502320f9c2e08699033a044473a851f0632352c6aa4025804a016c01383511c5a362c70c8c6902f6015c02f8d4b02ae05d4203814d03d607a42b98ae900e23c7c5758aed1d563bbc1418ae519ea04641ac8d550d32184c12b805115d2009c0128aed1dde04fc2ab810f02f1014663f805080e31604575405f9b16009c1a88e2d15d23864634817b1ac20d741478175080e017c1418aed1dde33d408c83e70b821a6412e83191a96355202fc58115d5016e2b989d30c750096740857300ae362c01383511c5a2ba470c8c6902f639b4145805b1e3e017c0f481eb1a9605340ab8175080e0a141418ae519ea2bb4777811906b2355434c807115d63aac2b78577004a009c4e9800715d1009663f802500a20542038c02718d205ec0a6828319ea04641ac8699033a15cc7778aed06a238b470c815702ea101c1428f1f1d56094a028c06700a2063202fc02700b62ba46c583511c5a3864634817b1ac20d741478175080e0a0c67a8aed1dde04641f385c10d32097418c8d4b1aa9016e2c08aea80a32b8c13a841300530294281402795d6009c572821a804f009c02b8234804f015c014802715d207b454e805112aa2adc257405180ae00a4574802715da2bac20781eb03d2130459d833700e60f7c4e983650c4e0adc25f808100b500a60148ae9004e167402b8b3c805300a459e8056805b163c019402995d6009c0f28ae90b02362c70c8d6118d205ec1ae828f02ea00b463f802901220f9c2e086990b0e014402f8c690122352c6aa405f863238840788ae9005a31fc57680291b1616040288eab0ae63bfc7778f1f04b20d746b0812d1a960722028cc6902f602441f385c10d3234245748e190b063884141831919ea06ec0e24029805a2b8c02b8ae9004e2bb42078a9d057a052c286815f04d6017c19b80970b7215bc2bb805108d2035c18f8029046601c403b8515095e149c4ad89e102f20ae426d402d95d2009c2c08557021e05e40168027021e155c0bc805715d22bb42c08a9d029608842b9857b0bc61cfc1ce816b023e064c23382f0805b15cc2bd873f01d5009e02b823501e602645758057004e2cf42b98ae9005a2bb40f5824f045202e402d409985062b92013c057167a2ba42b980f3005a3bbc57680b91d5639b46c58e1918d205ec013809107ce0c0c0ba85c10d32161c1428c7f00aa0d746b08d091e3e026467a81bb038a0c647108213022239d46a581c8813303cc141402d81e602bc02b802d15d60cdc2078098815f0a0c5724073857a15640f581e9046215bc19b840f0162093c26085a7039a102401983b903fe07e40e182c3092604741bb8362805b009c6848c6901e6015c59e8573005a0dcc3978cf503762ba455a8eef15da2bac2bb856f13a61374755873f1cda362c70c817b01220f9c18181750b821a642c3828506ba35841458e81046208841148f1f04b201cc57689d3057a220412882990a8e029c30888110b52073410483b507760ee4240847309120e7c0ef8023065a17b2039cc7f038a0c647108213016616840398e891cea352c0e4402d9cda362c70c8c6902f6009c04883e7060605d42e086990b0e0a1402b8b3d0ae603cc78f8ae915da3bbc755825304260c646a58d54804f015c59e857301e600b402a802701ee2bb202ac9d3018100b602b802715d60cdc2078098804f03cc08a8057167a15cc0798ae9004e2bac2b7857715da02e405789e113a600b2013c0570ae608c411480f315d2009c385837313a62ad4575878d057a0cec3fe840f0a8e2bb405388110b520e9c286814703ea123402a40279cda03cc5768eef00ae2cf42b98d8b1e3e2ba470c8c6902f63aac013828504a60a0c67a811907ce170434c82130632352c6aa411585062b9205cc557081a02e2013cd6102f60d7414781750b0e1a64141852b19ea04641f34023804e008a088ceff04b214ba07dcc69023218541f540f5814e1692079c58115d502ce740828b087d02661028203084901f60d3825f018a0e2a02bc05715d2212c2708acb007a158c224405780ae2ba203dc4450701019e63480b280af2bac04c807b00ae0d447168aed03c2019c4e982591dfe3bbc5d38eab15d6362c70c8c6902f601f42068c7f0b02086c78f8cf50c360f9c1818175080e03d402b83511c5a362c70c8c6902f601f403381e115d601ec2068ae30436186c1f3830302ea101c67a85811e3e099c63f8aed13a6096477f8eef174e278475581c70262352c1ac8d550d32184c21680f303c21672079ce6d033a14bc73a851f0b9a00bc07980f9058613640d7821c81eb34240dd81c506a61a64309842d0b3a39b40ce852f1cea147c2068ae318fe237c23b8a531b1604040528413042a122c30284bd1266352c0ac409995ca086a03ecaeb00fa33d410d407d80f6078403389d300ae0d447168aed1dde2e9c4f08eab15d6362c70c8c6902f604641f3830302ea101c03e85811e3e02642bb856f082602942ac8131041611ac12386a6813334240dd809915d601ec03e85811e3e104c052826700ae0d447168d8b1c3231a40bd811907ce0c0c0ba840703c2019c4e9855915da1a3477789dd13be2e9c755855705c605e40a0861f0ac205541218d4b0abe0d6407d86990d2a184c168842d01e9))) (q (q (ReplayFast.packedGroup 6 0xaac06d852318f900be2ac8ae302020294209802e81cb2bac2b9858114a60dc44ee88df0cfa187c33686450d3d016652988df05062bb413788fd095a020c0328058810b2bb404684f111020114125863509861fb41f0811f07f618bc19581810582064409b8231010903761ae85730c0a009c6c5409f813e0e02061c5f50a26140402780c3058a13fa06dcd0905560f3c63e8551085503662508af709ee127c10e40d584821824301850b0c0d030e092804f02c903061e3892515c617e420984f8816b2b8c2fa8881101a036406a863308e20f6455880b481033a04736828b1a960f44006831d0bbe0204047ceff04b2023a05dc61309d205a402f40b9814a037205acaa909f502464c5820680bf017c32e8090815f164c1514091831e0242055c0e701ca0e7a04dc0df01ea038204cc88102c5025e740828b0cad001e003858115d501de29e82b080d701dc29e402589d200362aa85b2800f2ba40038aeb09462b8c209800d13a61d0c0128acb05be016201ac35100cd001e00380ab001a274c5758035157a00942c284cd0b9605fc52588df04762604006802511fa127201ac23d000f009457583f11d560d746c5800d18d205ec740828b061a292c04b80ab11be14042c289d3156a08ec31d84cf0c32010451d8aed1dde39b45728cf5068e0a9c3a3811907720ed41f38303000e31fc01a8d610b821a6417e803d07a2352c18e84850c0a177c05985a100e20a0474480730146030c17a80f907a500d6576841304ce17940768101048600d4035811d01b6098a003caeb001a009405589d30b0a0c340034097804a2bac1868ae3001a025c4e98585000d025e575857c81230c742d0808e80e30d0c276825900e1023e316835500e101ce716809a80e301c403985fe810f04e416286ae80bf0a2c02f40818166168203bc2ab0aca16b2039cf170a0d01c678f81a480cf10b420a405f82e2106202ec66b06a5016e217827a80b30614575405783d21a32021c3bb016901062b984dc801b2bac006857c807b066c272403782161392017c6b70765009e42585630079006e68f8d21039e079a006cae915d6160400684490ac600344258026801b15cc0068ae8801f2a74020400d801a1674007400d95d600dc10d8ae514a600bc576801b001e009446f800d0b02015c16e82e107020504021405780361404012404382f20fb447e80ba801b0254006854b02d900de012800f15da2ba401b402f9b1631a40bd802f01220f9c2e0869915d205f4684800f156e0d746b08aed04b23bbc00d8e6d1dfe0094755803713ba277c021851715362a5c02b830d0049015e71684e5050a160478f821919ea06ec6a58d550632177c2978e750ad6028c33180c31a3e348463f87bd110218fc4e3800905c614442194043869a05b402d40378a7e010a017c00f156e2ba41ae8d61004a2bb415382591dde006c1f88e6d1b163bfc634817b0b023c7c755804313c2277c0178581043100be5728cf509e2071c02c81191a960f9c0be85c11aaa1a6418c8401050a015c71685df0a5e39d42b580a30cc6016c223836103ae00dc07c802f017231fa02dca5312c208e416285f30741015e57684f1054e0b6420b86170c020622021ca53156e2a24265895f12c2059419884e3073a047c1a0401b847a003e575800f15ca006c141400f8ae6015c574802515da003c54e862b00b6017408f811b023a0e4c2af84130a021524021822a80bb0cdc012805d15da13c42b3800f15d22a744f0805b00ae18ac2b7857700bd010e2bb856f03ea0dbc0218571069608c40c5405f88262bb4278829d07e2090430482a702c204ec1eb804306da08ac199858f03be0fca02ec01b14a62ba40078a9d1516256c4ac869a80b7006c14140578ae62b8c007810f15d2006c02b855702f1015e529810f153a2a2c4ac869a80a3256c33f403182ee049c09e401b95d61602007c57315d2014400788df07ed003e6c58031001e006c028805705062b9202bc05708262baa02bc02515d6156405283a9057e2bb452988df091624ac0c282e101de050447e83ec80630d740288c6902f6352c0a6852b1ac20a3c34c819b003631a40bd8d4b029a14ac34c8aed04b23bbc78f8eff050633d47558119053600c2028c58115d5006e1868024801f2b8c00784a315d1003e57585811e3e3aac2b9801b15da09645748eef1b1631a40bd800f01220f9c63e8ae30a8206a41a98699060634240898eff00ae352c0f1401b861a0092007c57315d214fc78f8c6902f62b8c2a08c7d001e0f9c6c5802500b62b9467a81c7005e03ec6a5801b06a6042c2e3830d1d56014202dc2190a7d015e0cd803080a33bfc5768eef04b200c46a585b4804f2b2c01e4025804a2ba446f84e107ed009602b8b3d004a2bac01385730b020152013c02700ae0144012857315d22bac46f815d0452016c4db862b153a255404384cb03f612bc5578aa703e60174574815d004e06e417181790baa108c0fe405d94a612f42fc84d880b7009c1a88e2d1b163864634817b00ae01446a5815702ea101c0a681eb03d200942b98ae915d616047778aed1e3e08a4736828500b631fc1418eab15ca33d408c83591aaa1a640ce81111cea147c03381bb0402081468484d904ea06bc02e405b804e2ba4206808e80a300942b98aeb0b02015401383511c5a362c70c8ae906ba) (ReplayFast.packedGroup 6 0x5d420383d1063a023c2d0843f033a1a6401483cf01b603ac69084b7000a15643bd8030805f2b8c63f8357003e13c4031801a805314f42b6401f9c320a2c7368e2d1a120aac035807702ea101c1e8831d011e168421f819d0d32352c1ac401795d616042b9857d0026294c5768001069a0fd426f828b1cda3bbc1418ae511be0d447168d0906e2067c05b89df04823aac00b8e81003e004c440857315d600042c08a5306e229f41f285f513be005c46f826f146a28c453889dd05062b9457680b70496155c07282e302f204cc0a080cf1386129c2ca83e107c6047c33d8323004a0e3a00fcae318fe007c1ab82ab00d614ac03b801b1c32061c20383d1063a023c2d0843f033a1a640138d8a80372b8c0468065003608a41fe401b8a920bdc1e5808a802f260c4c082250471000657585810ae615f4009828315ca34241ae802f00022b8c63f82ab006a011401f803900362a7434884d113ba005a012c41300ae00a200bce1900ee0a0c67a829700d6104c7408a531dde2bb457288df06a238b419b828b0bc200dc00b874302ca01746c581410d3200f403d86131ac2019c20e860509d2170c05981b7011e3aac2d0401b95d615f42c0801305062b9401a80451c3200fc684800118fe0aac03b8cf5052e01ac0178ae308263a042b98a531dde2bb446f83511c5a15dc2b78e6d066e0a2c01b87431b1600940ba83b9076a101c00d83d100ba1a640ce80b3036e023c75585a0806f2bb40cf80b701a900d60178aeb00022b8c209857d0b02004c1418ae5049615cc5298aed11be15dc2b783f5066e00d454e84510d2218ac54784d113c2277455889b702ba00dc3a38a0702ca062c0a0805907d2029c23a821f0cca19c4337806508fa0a4417c886d0d5900de571852313c22b941258aed04de02dc120860303de0344044837d06f60dbc1b085d30576047c2c7804b01fa02fc0d387ed032900d6575858105062b941258aed0aee15bc73680350e8e1d0c0c58d8b004a010c2b880c503b607d201ac02f05162bac19b80131a12000463f82ab00ee15f42c0828319ea0a5c0358ae308263a041ae8ae50ae6294c7778aed11be38b41b8819f016e0354008810100ba3584013841d1b1604d43028d4b007a0d2401a85df0cc602cc05181b700e6017a012ce6d005e0a2c5758337002634242be8581000231fc03582ab15c6104c740835d0ae63bbc57683e9014a352c6b0852b006e121434c83d10c0a177c05981b7011e3aac2d0400195d615f42b98001153a155c25d4001805e2bac19b8a530b0215cc576828315ca237c0128045007201d44f0819f015a112c231874500b6050424786730d3e0afc000407595d61604009828315ca0094022803f0ae6294c576802f066e0fd426f88df00ea016c20980d5147602a41f6407595da0b0c44080b70b3e09041cf82270a9a10bc223811f02de0f1202fc0c7011d016e00987431b16386457585810ae615f4576802f1cda0a2c7408eef06a238b46848c7d055601ac755807702ea101c1e8831d011e168421f819d0d32352c1ac402595d616042b98a5315da0cdc1fa84df05062b9412588df0aee15bc01289e109aa02b42cb818b0a72018c0c1813b08ae15c41c44025805e2bac19b858105062b94125857314a62bb42bb856f004a104c02d87470e8a062c02c80a90d3e05e423184430af200041c1405b94a60dc42ab80a902f1009657585810ae615f40098aed005e39b41458e8106ba0a0c67a81671dde0d447168d0918fa0aac03580251ac214ac02d87431b163aac0be8699080e0f4418e808f0b4210fc03a85de80b7009457585810ae615f40098a5315da0cdc1fa84df0bea0274440828315ca092c46f826f0f3a28c451a805b002622046848c7d00d600942958aeb0afa16041418cf5052e0aac2b98aed005e0cdc1fa84df02ce3bbc57283511c5a08dc6c5817d0d32101c02f8e6d005e3a0414583511c5a00940098c7d05562bac2be8581050633d40b382371b1605f420383d11a1201ac295869915ca15cc5298371052e2bb419b83f509be3bbc5338eab063a023c2d0843f033a0a7404080850c4a06aa02fc47103563aac040405b83161edc0ea8335138602d202ccaed008615c406284eb01a900965758c7d15da0cdc1fa84df004a1d1c3a28059015205e202cc0130bea2204575857d0b0215cc5298aed05062b942cb8a8908861fe41cf80bf0f350096575857d0b02004c141857314a62bb468482ab00ee33d414b806b066e0fd426f8e6d1102096477783511c5a3bfc2cf80590ff2386422385391d56128c2158d8b00ba1a6401e819d0c26352c012805e805f2bac2be858105062b942b98aed11be003c28b8ab7085e2a241fa89e1066e0e142068ae3005e0114023803f007216441cf82c3029e047451d805b08da242404f81cb03e100be57585730afa003c1fa8337070a27744f08ab70b020a0c572824b14a62bb446f80ab0e8e05940c5863d01222b8c13385590a6e00bc05c80e9092a076c1318395041d02460e5859510160b6c19f878b0f120242055c0131a122bac2be85810506186c29e8573001e0fd419b838514a62bb429c842b19ea31fc14b805d15c62784736825915ca092c77783511c5a3bfc05b824101563aac1ab802f01a235840138089083a362c6a5806501ba171c01b8e19017503b6112869e81d7)) (q (ReplayFast.packedGroup 6 0x6e575857d0ae616041fa8001081e0cdc2d18aed000a2a740108ae5057a007c52e801b003e2bac2b983f50002103c19b85a315da00140108ae50052278423c8209005a00bc2904029803e2974575857d0ae616040008aed000a2a740108ae5004a000c00783690b4e178c26889dd12b6155c34f401b95c6146400d8003001e2d0c1b486090052169c1cf84d11476256c1f640258162009200fcaeb0afa15cc000833715da001454e802115ca0af400f8ae30a32003c01889e1089a112a018caeb0afa15cc000840f066e2bb400f8ae3000a003c30482c3012a008457282bd0aee15bc185821d0e1a00cc0fa813b0116087c1c58329060a0a1a00fcaeb0ae60fd4000840f066e168c576800500422b9415e801f13c20824167802f0a29007e575857d0ae6000419b8005153a003c00f84610bc613444ef85570a9d007e57580010afa15cc1fa840f066e168c57682bd000a2a740108ae50586007c24d89df09a2155c2a7402f86da0da41b381f4805b2bac2be859d000900a623c85e6800b2bac000840f000a0c4c10f402795ca00fc1fa824b04120dc43a380230aba0074068811b01120bba00fcaed0412007c12081f50a29007e5768209048211ba002c01f15d615cc2c083f50002103c19b85a315da0084572800513c20b34014800513c200bc57580010ae60fd4576800513c2007c0168aeb0002008400985730b020fd420783370b462bb40028ae513c2082444082cd16be007c26f824b057a047419185fb01121514013839715ca092c249870d009a1d1c261402d8b2207d428d85a680532b8c28c844b045602841fe83b7004e08a43284027823a092c2bb856f03ba08c423381d903b61a9a002c01f15d60cdc1fa8001081e2bb426f809500422b9412582bd0aee15bc01680131a122bac000802115ca15f42b9858107ea103c19b8aed09be00a41ae8d6100160af4185801f1d023bbc1458e6d19ea059c2bb856f110200142ad847103560f3c29e852b006a00fc01780310336087c16c8315060e3aac70c858707a20c7404785a1087e084c0138c7d01ce01e42b8829503bd009e6b08d4b004d00d6575800100422b942b9858107ea103c19b85a315da137c0148881000a156c00f82c3043a1c3404c87fd014e16a40fa82411476294c1f6402d95c6146401a805301ce0384117822d045204dc016826109d61c3403e403595c61464576833707ea137c15e830b012a092c20782c3043a1c34019854d03ea02241c5858f026e069c439803b048500ce3868ae315da0af4120812309d6108403e841e8063059c1e7853d0a561a642518d8a805f2bac19b83f50ae616040008aed09be008457283f5081e0cdc2d18aed041200fc04a824b14a60dc410f874700460344175808900590016575800100422b941fa840f066e2bb426f8029003e092c15e85770ade018424d852108be0a8c24f80ff018a15c4408803f000a0a3200fc01f15d600042078313043d009604a82bd0ab2020c1c084950972163c06980330179007e575857307ea000420783370b462bb40108ae5049615dc2b7801f15c6146401289e10872112c104834f0112123c1fe80a1043e14742a28457045208c406b83050772157403f827701250096575800107ea103c19b8aed003e2adc0108ae515c6146426f809504960af42bb856f061600941cc83a504e202242c78137005a13ac210807f01be08a412f8053022e098c193808a805b2bb45728137023615742fe401f95d615cc1fa8001081e0cdc2d18aed00422b9415e801f13c22d7c21c8209005a2adc10f853109821c3404484930732151200fcaeb066e0fd42be857300022bb426f802115ca00a4164801e805b02541fa8ae504960af42ac808307020c8425c858f064600cc2694029812a156402b8083070202bc260802c804f0aac242835d0c0a009c6c5402595c62bac000840f057a15dc2b780610922126c151870d01fe014c04d402195d61604141401b812a006a00fc557081a01b200dc519013d0016116818a80032bac2c085730026294c14188df15ca0004002801b153a256c4ac83ed0b1a059434f8a3b146228d44f08a7d0be600fc023804515da25a44b2896d04821ac43058939126a24ec0458145019604ac0d381090042056c2948ae3082615a200dc0130ae62bac2c0857d0002006c740828315ca00140228e1900723bbc57683511c5a3424736828b00521d0c6c58eab003e31f40178083004900be6b0835d001605d420383d1063a023c2d0843f033a1a642958d4b02a500a657585810ae6294c576828315ca001401f88df033e02dc12080c909f9006e529898312be25844c080ec800b00045758005153a005e4ad8a530ae616044ac869f0be6237c2c689e107da28ec0b2834d05062b941258aed07ea25a44b6896f0482155c2ea844f15c619c41ab8551003610d4358810c800b2bac2be8001069a1604009828315ca092c2b98eef15da0d441fa84df002e1d1c3a187450e7e362c11c8e811d5600bc0098aeb0afa16041418ae5049633d40b38001069a0fd400b873f0e8a08e473687470ae6294c576818b0e86362c755835d000a342400580771ac2156407540059d020a2c77783511c5a342400280170e7e2bac00087470b022bb41a683f509be0a0c572824b09e2018c44080c300ca0bdc044808b00460342002ce191102) (ReplayFast.packedGroup 5 0x2ba400380131a122bac2b9857d0b0215bc2bb8001149a274c0018d6106ba18ec55a800b0b9601041fa8aed1d56092402a826906e62b9467a8d8b0e8e092c0b3851d070a10ac1e7853d0a56001420782bd098a0f7c11d820905d60b9c013813b023a003c23381d903b6031413883af0112029c024823f0489001634c83f5070a2bb428e828b15ca092c7408eef1cda274c716803d06a206842cb83d1063a001401f818b1a9615c424283470c0a38640ce84e9016619742d0809700e100165728aed0276018c08e803908ce07640ed80c504e202242fd400395d60cdc57585810ae615f400080550006103c576824906e61d1c13489d3149a15bc1fa85a30476103c1fa85a301062b9412583df061e0bac17384c10c4e102425f802702360ee40fa824308ce076c12d400395d615f400089d30b0215cc0018051036200aa001caeb0b02000452689d30ae6165c576824915ca092c1b98747000615dc2b78005007e15740c5845500110016000857315d616042be89d300aa0dcc1248a4d15da000c002806f07b6165c3a3808315ca092c1c084830072018c0e1400988ae15c41c1400595d60fd42b9857d0b0200040d08a3513a6237c22c801306e61cfc3a28a4d043e0d5c17984ad15c6030449a85f5010e001457185f5020e27ac13e879b02420fbc06681a2800b2a245488009009e21c41a2400395d60cdc575857d0002274c52685810ae601540028003081e16041248ae5049615cc1b9874713a629341fa80190b4608ec5768a3b053e137c0078027027500160008aeb0afa16042b983730e8a274c526800500a206c434f400580262bac2be800113a616042b980551d563bbc5768a4d0b2e068446f83511c5a092467a816715ca092c1b9874704d2362c7408d091cda0fd41458083000a386400b8015002200fc00e802301b6352c29e810b06b2101c34c83d1033a0c7405985a100e2025c32e84e9001a0a5c63e8413014a099c071401795d615f42c0800104922b942b983730e8e092c0d08a4d13a6165c00788df00aa2bb41fa84df02760a9400b83db056a070a00bcaed07ea0f7c256893b055e022a007caed023a089c0348466800b23f4032860c800715f42c0857300a21a6c4ac8690800300140108ae504962bac000840f057a15f42bb856f0b0215cc1fa83370b462bb404a801b007e005c52e802713c20094001800f06d20dec2d380d1090e040c08280d8802f008400d800115d615cc2c083f5081e0cdc2d18aed012a005c4f08a53004d005e0108ae5003600fc575857d07ea0004207833715da001454e824b057a15dc2b780170ab6145424d836f01fe034200bc017095d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808100400a00000848000200000000800008000a000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808100400a00000848000200000000800008000a000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808100400a00000848000200000000800008000a000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 87, 103, 123, 157, 175, 178, 183, 205, 207, 218, 228, 235, 243] 0x808100400a00000848000200000000800008000a000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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

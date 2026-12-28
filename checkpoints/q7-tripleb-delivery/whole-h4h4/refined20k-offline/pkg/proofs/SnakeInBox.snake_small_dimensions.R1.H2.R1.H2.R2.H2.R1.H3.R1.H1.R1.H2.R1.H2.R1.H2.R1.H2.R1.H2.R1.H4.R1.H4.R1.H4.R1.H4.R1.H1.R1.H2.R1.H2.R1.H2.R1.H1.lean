import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x172ede2a0)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xc214426849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c434851) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e851) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3a472865)) (.fork (leaf 0x18628c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de37c688cf)) (.fork (leaf 0x102169) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18c7112ae)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d236464889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742d84d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x154878)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xea1742a853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda19431845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778ed)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15a2744688b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x6704e)) (.fork (leaf 0x1422744c821) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xc217c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16625449883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x152874)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d432835) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1aa33462845)) (.fork (leaf 0xd619431843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x105159) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x13623445883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3182b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4e891) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2bf)) (leaf 0x1622bc48831)) (.fork (leaf 0xb215c23817) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f43d875) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1a433827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3384f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x185703604)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1d42c855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434839) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d434865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744680d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629c51883) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d4598a5)) (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846f8dd)) (.fork (leaf 0x20220438861) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3344684d)) (.fork (leaf 0xe21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x18e31461883)) (.fork (leaf 0xbe15c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2744a893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0x10716f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 60 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee62a2)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1a21842884d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21d432855) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc21642a849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15226444809) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b7)) (leaf 0x1622bc54831)) (.fork (leaf 0xbe1642b853) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10317b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x19e3346588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 56 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x15587a)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1aa1742c855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x106a0b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xca18c22825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762744d893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62dc59893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2022043e871) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c32849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be35c63857)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x153876)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xb615429843) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1b61742d84b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19626c45883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7)) (.fork (leaf 0x1822844f899) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10e1f5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a228448889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x188f0a2ac)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d432845) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac2682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d21e434865) (leaf 0x129822))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2781f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c43786d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 61 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x173ee02a0)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1a214426849) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021c428831) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842c851) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b21e42c857) (leaf 0x11a804))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15224444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b3)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 55 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1816fb2a8)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1aa1d42a853) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee19c2b837) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea19431845) (leaf 0x12589a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b617c2d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2344580d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043f841) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 59 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a6ed2a4)) (leaf 0x17e2c4578ab)) (.fork (leaf 0xae15429813) (leaf 0xba15426845))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1942a835) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1151c5)) (.fork (leaf 0xd619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2981b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19623c45883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1c22844f89d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43d85d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c31827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224446889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1568fc)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1d42e855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1d436865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e18d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16a2cc52835)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023846f8a1)) (.fork (leaf 0x20220430841) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a631c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4c859)) (.fork (leaf 0x10a16f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e72a2)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1a21c42884d) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x102131) (leaf 0x1be36c6585b)) (.fork (leaf 0xf21d42a835) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x117197) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b21642a849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da39462865)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61b43584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc70881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x2bb)) (leaf 0x1822c457831)) (.fork (leaf 0xbe1642b847) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10817b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1a433827) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14224447889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235469855)) (.fork (leaf 0xe21bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x184f022aa)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1aa1642a845) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a859) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1101c7)) (.fork (leaf 0xda1a432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762744d88b) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x640a813024043084)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x116a2b)) (.fork (leaf 0x2022043c861) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2844f897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023045e8b1)) (.fork (leaf 0xbe16c2781f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10416f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17def42a6)) (leaf 0x1de2fc588af)) (.fork (leaf 0xb615c29843) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219431825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de39c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b61742d81b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec35863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1822844e899) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1762d459893)) (.fork (leaf 0xae14c23817) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce19c31827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc217c2d857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1578fe)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b21842c857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14624c41803) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4781f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10f1ed)) (.fork (leaf 0x13e2644b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c437851) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1736df2a0)) (leaf 0x17a2b45582d)) (.fork (leaf 0xe214426849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c434831) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842e821) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1722dc59837)) (.fork (leaf 0xf21642b819) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13224444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e32c6384f)) (.fork (leaf 0xf61bc3686b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18ff1862e)) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x19e334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2d45689d)) (.fork (leaf 0xba16c2681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23a473869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1548f8)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xba15429815) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda19431825) (leaf 0x12581a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x6a054)) (.fork (leaf 0x1822844e891) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f879) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1528f4)) (leaf 0x1622bc558a7)) (.fork (leaf 0xae15429843) (leaf 0x20230440841))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xd619431823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc5a899)) (.fork (leaf 0xf61742d853) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623445883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc35863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20238460881)) (.fork (leaf 0x1822844f89d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x63e)) (leaf 0x1e22c457831)) (.fork (leaf 0x1ae1642b847) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c31847) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(finish h)⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15687c)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba15422815) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b232463889)) (.fork (leaf 0xd219422825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1662ac51883) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d459835)) (.fork (leaf 0xf21642b855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023846f8d9)) (.fork (leaf 0x20220438841) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19631461883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x108a0f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda19416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x176ee65ca)) (leaf 0x1da2b45282d)) (.fork (leaf 0xe214426811) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21d432835) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619c32863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738af)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x16e29c4b837)) (.fork (leaf 0xf21642a849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3b472865)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2b9)) (leaf 0x1822c457891)) (.fork (leaf 0xb215c29847) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e3346584b)) (.fork (leaf 0xde1a433863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac5586b)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 56 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1558fa)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb215422815) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43a869) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10d1c7)) (.fork (leaf 0xea1b434865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d893) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b616c2981b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2744888d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x10d1df)) (.fork (leaf 0x2022043c871) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3446688d)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f897) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be35c4b857)) (.fork (leaf 0x10116f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1538f6)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xb615429813) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc33857) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x105163) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1962ac45883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac3184b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x87)) (.fork (leaf 0x1c22844f899) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762d4598a3)) (.fork (leaf 0xee15c29847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d636c678cb)) (.fork (leaf 0xce18c23827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10915d) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15787e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa15422815) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d232462889)) (.fork (leaf 0x1ca19422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1722d452895)) (.fork (leaf 0xc21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18622c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19a324628c3)) (.fork (leaf 0x10aa13) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1aa2744a815) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235464859)) (.fork (leaf 0x1021c437869) (leaf 0x131832))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x151872)) (leaf 0x1da2c45682d)) (.fork (leaf 0xc214426811) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842c821) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b21642b819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3a472865)) (.fork (leaf 0x19224444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61b435863) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2b5)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746689d)) (.fork (leaf 0x102a03) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc21742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4780f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b43284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x181efc2a8)) (leaf 0x15e29c4782f)) (.fork (leaf 0xba1642a815) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce33c63847)) (.fork (leaf 0xea19431825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b616c2984b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043e879) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da344668c5)) (.fork (leaf 0xf21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfe17c2d857) (leaf 0x121812))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1a626c49883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ae34c63857)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 59 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17aeee2a4)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1a615c2a853) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b61742d853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15626c45883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x14227c4e821) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe15c29817) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1742681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xea1541a815)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1887092ac)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa1742a815) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1b432825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742d84d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2444788b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14620c11803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1b21642b855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1be27c4d897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x10c16f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc214427811) (leaf 0xea1941a825)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 61 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1776e75cc)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1a214426811) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x10a131) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d432855) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xce19431823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61bc35863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f470881)) (.fork (leaf 0x14227c4e899) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2bd)) (leaf 0x1e22c457891)) (.fork (leaf 0xee1642b847) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10a17b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d632c5586b)) (.fork (leaf 0x16224447889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3582f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1857032aa)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xea1642a815) (leaf 0x20238440861))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19231c62889)) (.fork (leaf 0xea1a432825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744680d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a1) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xc21642b855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1181df)) (.fork (leaf 0x2022043c841) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a432849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0x10616f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 60 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e6f52a6)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xb615c29813) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2981b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13a2444688b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x6604c)) (.fork (leaf 0x1c22844e899) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae15c29847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021fc3783f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2d84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12e25449883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18bf102ae)) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea2d452835)) (.fork (leaf 0xf21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18624c41803) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be344678c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842e859) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1161ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c437831) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x337a25dc47719b9115666784bb08aa3302283c4bb197914165cd892882f72e640bd409b972a026a032cb9900c9140e50b8c6f143514065b384ff924a2a8a27ecb9d016213c408e44f5906e310c41a44d58e7a22b2269c41f085513463e48834899f2e842ea84cd86c60f62264c1211739131e7588eb306cb249c1b28ba0897f3a440008e92896b2e7408e802f024512265cf83bb00aa0f0a239ccf519ee11c637d8ba288af35e421b8d7a88a7365c3ea8d98889b361c5fa8d88888f36cc0d38db4888b369421d8da6823335946b18bed1a7104566a681151a9d002e0058d5f1a9a353c18c800b091612346af81191a1e347c698800b091a11bc6af81191ac235146a38d391a5a347425f8d0c8633348c5f48d248233353c6a68d0517ba341a005c4c702321234690848b1a261224681847519e60c64223844d08a6115c222800b20a2413c641400b80163242222c445193d115e2388ca888a7115c65b444d88a6331a223c44719ad0c662398ce482331234245846f08ea11dc69a8d371a46349468f8d0f1a2234146838cff19da337c08c8455089a32fc6608cbb195e0c646564119999e332466581190969131e246848b08de35246a58d39097a34c468f8d11097f33f467a8bd519ed12f669c8d2317ca349225dc4bb195610cc65644bb889a32ba25ac7751739123668a84391a2d122e23784891a0111be245848d08de11542268cd119a6332c65f8cc1197632bc18b8cac891b11dc670448b88ea33ba244c48908ee11cc671448988ea33c223bccd90006336a23acce7086a33a2239c44708de3352223c453088e3312229c45708a632d222bc47108ae329a238c47108e6413c8268c8088e7002c6474471888a3272237c44708aa330a223c453088e32ca229c45708a6329222bc45708de41348258c7e88df002c6464457888a326a22ac447089a32c2223c453088e328a229c45308aa412c8248c7c88ab002c6454453888a3262226c447194211342299047208a31e2229c00b190d11362228c94888f111c2269049208e31ea226c00b1911111e64b84459732324a005cb95190900260048c3b0015110e0048c39001511060048c37001510fe0048c35001510f60048c2f0015001e0048c13001500160028bc1000d10ee0028bbf000d10e60028bbd000d000e0028bbb000d00060008bb9000510de0008bb7000510d60008bb5000510ce0008bb3000510c65cd8b97175910be5cc8b95175510b65cb8b9b175110ae5ca8b99174d10a60058b930011109e0058b91001110960058b8d0011108e5c4800a88432e1c005441b9706002a20ccb810015105e5bd800a882b2de4005441396ee002a208cb2900150fee591800a87ef2c8400543d194f2002a1e6ca7500150f2e539800a876f250400343ab927e001a1d2c93d000d0e8e49d8006872324e40034379926e001a1bbc935000d0dd6499800686e724c40034371925e001a1b7c8f300050db6478800286d723b400543698fba001a1b3c7d7000d0d863d9800286b31ec4001434f8e36001a1a5c719000d0d263888006868f1b9400143438dc6000a1a0c6e100050cf636f800286731b6c00343338db2001a198c6d7000d0cbe36a8006865b1b4c003432b8da2001a194c6cf000d0c9e3668006864b1b2c00343238d36000a190c69700050c7634a800286371a4c00143198d22000a18bc68f00050c56003868d00090c46003868b00090c3e003868900090c36003868700090c26003868500090c1e003868300090bee001868100010be6001867f00010bde001867d00010bd6001867b00010bc6001867900010ae6001867700010aae004867500150a96004867300150a86004867100150a36004866f00150a26004866d001509be004866b001509b60048669001509ae00486670015099e00486650015098e00486630015098632f8008848b197400442438cb6002211ec659001108de32a8008846b194c00442338ca20022118c631001108ae3178008844f18b4004421f8c5600220f6c6050011071e2ff8008838b17f400441c38bf600220ddc5f9001106d628380088367141400441918a0600220c7c5010011063627f8008831713f4004418986f200120c3c377000906161ba800483070dcc002418186e200120bfc36f0009054e1b6800482a30dac002414f86d200120a6c3670009052e1998000826b0cc40004117865a0002084c32b00010416193800081f30c9400040cd86420002063c3170011031618a80088187064400240c1831e001205fc18d000902f60c480048177061c00240b9830a001205bc183000902d60c08004813305fc002409782a6000204ac14f0001024e0a68000811f031c002408d818a0012044c0c30009020e0608004810302fc002407f817a001203dc0bb000901e605c800480ef02dc0024075816a0012039c083000101c6040800080df01fc000406d80f60012035c079000901a603b800480ab01d4002405180e60012027c071000900ce0378004806301b4002402f80d60012016c069000900ae0178000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f6c09341159e0e0ffc7844113943231cc50a400b889a2464222845308ea365422b85270a2e002c237848b091a35d46b18d771a4612f40898d251aca1d1c67b411399fa344408a8d251a4635946b18d051a0e044c3b38b9c822b347c6868d1d1a66351408a8d5a8a2f145c696857902323502293c5790232149c6a28d5d001635da48cc4471b7d11366e88dcf123211346e0491988ea36442db85f90b1b111c6de44758b1a24642908d5d08ea149c6a349199ae614846ab8d4d1a9e35c46b28bef1ac5148623a8d431a8212f423bc4551a5111d622a85171a5d11562908919123e11d423b891508a9247e2398cfa923323c46854915922a2e7466586c71991245666480631995244e74180071d09242e75f80051d81241e76689651d9d240e4818b9d1f1e13dc7c649039f1a13cc7c748ff9fd2171c7f5474b8e962e9247bd033088640d2297d03b001240f2293c5171a6614bc478848b1a1d145e29388f708e6145a47bc8f11a1923d65d2868111e719ac59848f19a0a02cc68348ed9ac635943d387a1086123ae7808f151e2e3c1c7848efb18523bc2025c6b1172a012a359c9e90d6523465d28b391676272434048cb887210ba462c35b072a0cd2457cba5136a1faa452c7c91065224600083851121224e5768ad291230cfc19a488f95b231c4569488b95d22b5a440c7210d421a7243fc9bd0de61baa43ec71f0e4210b2206c40d133e2e7a43dc655085921e61ba837110e90ce64188367067210c243acba310ea31d44f0487593b22e8a207c209175d0d9e4168367106110162078405085d21c65cf85cb091120de312883710df1e9441cc0a9085d20de0b887aa90573d647ad89ff1745106e463841b0ce920a610381c8828b2e743cb8144904f2e945988c751671134e20e84d2904701d403c824a90432b4c62c8ada903f2e7439e88db0f0120665d08605085e015c3334817974a2d9c598415188c205442334815973a1e143d888038f2210c23ebcb9f04fe0a04142842f08021f5c5d747f18426085421547eb96962cea3efc4c3145e1d823eec19b02c207c40e847db8502058412847d982ee09c23ebcb9f0b56100c1e147cb842a02123e3c95912be10b23e2c5b30a2214fa3e0c5690ad610ba3dec0d501b210aa3ddcba107be0f8c5e684f317391ee64d489ab08611ece5d189df18c227823d8cb9d0f0a0d243c047af8c0a0ef23d6c9db17451eae14082788f4b09c413b80b70f470a0c217479f9f9a2adc7e7479d93f62804218479b8c0a0f823ccc24b17a2093a2e3c5c715e22e7a3c6c56b02c6150a364ca4d14b22ec2031c0630d922e823c5c7a90f562ec23c4c6f30eb51e1e05a842e8cd7272c3354783929a10b23bac9c90ee91dde80c862720351dd64a68a168ecb1c94510474d8e56272c50b474ba022404c5a88ba28df7175437d471b906a310441946cd91b61b3238ccab9157e2ec238bc3dd17411b8e52e86e28e2b37ac70047139c6e0a1c71c47118fc21952387c7930f2a1a7a384ca5b14411bee1b183e48ddb24044f04125824a2e72374c9e3174519c64928b190ce11aee51986ba8dcf182c12746e5954e319455546e391ce2e2a370cffd087e3ffa36fc8b911961b6c33946cb94661b2a36dcc0b05911b665ce82ff024d1b5e7e68fcf158a2b1c21846d5824e2e72090cb9d17b20482369cf2b1e811b467cc843d1f351ad680e86b48d9f2e7418281208d9b22e439187ef0d0622b2365c9450cf11aee398894514311ade5d085dd07b91a1634f86848883110481346b588824092359c9c114351a965588aaf176113ce53384f3174119763f087cf0cb91a7e5b08b5b17611a6634c87868d370b2c60482c68d3331043c4469796c2237c5c546958e3e1baa349c73114351a463f188cf0d1f20f441a468d907a21045d8456d9f9a15b47e7468b9326310c4c84689973e25d463489728883408422090228d0f1f4c551468595460ddc555468390da21ac216467b938e19ea340c86910ce10b233fc7ef15b119f63f38adc8cf7271421646798e4a296c50c4677905a314c41746758eb6312c3ac467391961942338cba1131631a44c446639172198a337c9cb10d21cac375466d9382294c50f466b939210b2334c64315de1f9c589894715a9199e5d083e1183a0f721f0c3e1174118d622086348ccb0c14168466394661cc43ad465f87060df42154387871e0e1a32ec43710c21ee43da465b974a218432ccb4f166519563e7882c8ca710dc3dc87eb0f69194610882d08c7b002458a8b61171518ce4c68c65132118c659c8ba48c5f2e9462d8b3a8c5b26744cb84308c572d9c5d24621949629545d8461f9456288c5d84387870e10aa30dc7cf0f69185e41b8c5110611856095812d085d184e60688808c1f09ec5fd82768c1b263c5d043919746276c1c889de8c132b2441a44f989da13e44d68a1a8c0b0f9c1f6842e8c07410c82944bf897e3a72300c4bf1d3517fe25f8e988bfb12fc74b45fb897e3a52222c4451b6117e62228dae8baf11146d645c3888a36aa2dec4451b51114e2298da28b6f114c6d045a588a6367a2d1c4531b39167e2298d9a88af115c6c2458d88ae360a2c4c4571b01161e22b8d7e8b07115c6be4579801635d2297c48d1a3d149e2468d1c8a43123468d451f891a346228bc46f19f911d623a8cec8a2b11d4675447788ee) (ReplayFast.packedGroup 6 0x2ade7198e48956338d47254aaf9c16387a54dce0d1c41002e0058df89523002c6fb4a899aa6160a22aca8908aa34aa544cd271a7d14be815852e8bf340a429745b7a05640ba2c6d029205d034e0698de089ef034c6ef400b81a6002c6f1447589ee3722069ca890b1a17e42db80d308ea364a544c4f71b992a1e27b8dca8a5f40b42974441a03e11023a5d00d0e95264680489908dc33f9c3704a859fca1b82300cfe30c01240e7f086008bff3e2c2ff45fd9f1217f2368cf870da2240c7c946d18da23e7a541cf5d15033d1c53fcf3314fb3c8453dcf0b14f33bd453bc4c71dbd170e75685c292173abc2e145a59d5616922d1cea90b45241e7528586898f17ec483890b1d46131c75a490b92163b0a483c9071da112fe73884be94eb39cc25f451f9cde147a499ce6d0a3d145673585149227399c28345fb94e617ec4898e65126639e2489c9131d0d29ce7278a719c7629b671289159c2223fe6ff88f79bd216f66ea859f888e370a2c1cd690975111e47884470b7a167c6c58d670b05111e2238db691e335443ebcd271a7511ce65d84728c0732e4239452f8c0614bc47b90388a5f14bc82046038c061f5c47b90368faf14bc81f46e18dc23fec47f8ff08dc31b8480246018c023fe447f8fee8c031b8480145ff8bfe240c7cb45ff8da23e8a2fec5fd12063e522fec6d11f41175e2eb89031f21175e3688f9c8b87170c2eb84c71d79175e4858eca8b87241c76c45a58b4a170c2638eba8b87242c76445a5920e3b5a2d1c5a30b4a131c75c45a592163b1a2d1c9071da9161e2c385a3098e3ada2d1c90b1d89161e4838ed2897f12fc2c389331d01161e4898e8e8a3f180428f89331cfd147e4898e8c8a2b17fc28a89331cf914564898e8a8a0f17f428389331cf5141e4898e8889ef13dc2eb80d31b1e169227bc4471b7512ee25d85c30b46161c6c644bb888e36e2239c51f11e211cc28a84bb0a0e2452279c4f309ee2e720d6c2830fad055621b81ad02e60552496c2d902ce093a47ccf591eb620ac49646ef8002255c49088f88dd710d437786ea914b20ec45248c580022312065c4370a1e05740aa4085886a032c055808490ff10d443f488188662202414c043105129ae21a80af01091f2e21a87ca8fd71fac5d247ab82da1eaa19ac001067e143419a4175886e06ac0ba815494cf00245c547898e521e22371c0090dc519c63388ba08d2b10d434a4673917219ca337c4350cdd1a5e004869694cb2b8c5808ad694bf157c2b0827094a30b6c328461b886e186a524cd650f2e358a520c467183e11a2025c04b173d28ee3ae8c470ec5195e50b8c4f143d16d626084430b6a18dc32b4a3582fe061c2a14193887615ac0b781f102c6064a518c1cd17e2073a090c12102491a2e3458ba0819310e406448ef800e23ba513c00111f1282e21f8b2a931326245d04a078886195a38ec4390e3927864f08ba293bb27745d1463d94b218f20bdc7d502f5281600083348e1702cc5cd870a93bf277c5d146dd80061b72501c43d14f525ee4bd8b9e8c6718cc5d0499393262e824c5c98b174126364c68ba093ff10dc0aa4509887a14224fac43501090eee1dd8b9e93e710cc01a43b987722e7a1bdc00506f527c621d81928c0f10fc303407d800601f23dac4370f690c7e003831e87b70f6c5d043c387862e7a1e0c3c1173d0ef61de8b9e92e725cc5cf497592ea2e7a4f6c443170925e64bc8b9e87c70f8c5d049e987b22e824f3cb35174927960048b8a93c72cc45d2498f96762e923c2cb3717491e065998ba4823f047c5ce411d823a2e72330c4350dd516263c08b9c8a431e145ce447780121982069c58901a635b408c8d631aca35bc3cb8b9d1a9e354c69e84771a4603a469243199a461d0469240d3931e14846a78d4d063214846a6898f01a611dc69f8d270a3e23c42398515097624542838cb9178e32ea18ccd391a7a0c6423b40d39a46034c69249db8422276617f82d293af28b4398850293a30e541ce842a939f2e945b48865104d273607280e10855271650a8c6b1435026e238809a93572e74185805b023926a66f288431bcd2696289842a8247048c5ce469d88662524361869c934720ec268499f8c2e0d9c41f8430933b27dc4fe8bb087bb2e841ec83dd06aa01ac217499b9616266656c8c6d15a1245648a8ccc8a4314846ab474b8e96405a4c8c74b2029263e2908d5888e711cc67c48f191e234224c3cb0115b1260e1418281173e10bc1a287d707852606058830b04e125de4bb8b9e92ff09345fb825092db17842e88bae92d73fcc5868ff492d305944b443a7875a18141d381650a7a25a6061824e92833c1c1f78f08912b38dc44a8e38927f3d644f88f5a927b285c1b787ac927712d42174939973e0eec0bf83bc926f25941cb8a16926b21441038431000a10ba499ce77060639d2498ce451c8e38dc71c8e2b181e388a497cf07133e3c22496c9f917610efe1df8b9e8bbf177c58d8ba092532e7c1e18bc5077d249e5a48b431761247e5d0837f09da206248cc61f14351d9e58987c715a115a61a285690a851d1e058862504e115e613f82788a4f069416c82ce8a2f17740cd85a6897b0b7c164448d8fa620b2245c1a5059111be36286c707bf0f7c5d044578ffe2004216445388661a72226c7fb0fea10b2222c9b7136610b2093cb9d0992))) (q (q (ReplayFast.packedGroup 6 0x32fe5858ad8997b067c25e4cbb9aca1e5c6b141798c4a05e4139470381661c0c313827699730bf41674cb785fe033c1664cb5945a1cbc50b4cb385be06941684cb187d20fac5d74caf94a62882656c60506ae0f8a655c34d08e21eb2654c953194f28a450b4ca581220a0c1284ca382ce01142e281d49943217c1128c9f85fa0b4264ecef317423c5478b8c9b92823bec64ccedb1dc9325e7888f1312823b6c5364c9592d63f1c6168b230dc2240c649c44113221ad46454c9188ae2b42647c943129210b2548cae715b5002e3018a91001607e46e9400b89ee002a301cd8702d23622239cc8f08e61ac43014c8f973e180c0248472978f2f1c5d14c8d9f0629147c04c8ba06214ba5f7c0cf060a2fba639c0cf034631ca644c1a5190f17542d34c8593523702641c039190316cc63fc167039500de029803713e5062e0c6818b08cd31f65b48b3c98f710b42268c7698f313cc52b846a98ef1cec35f845291f723ec48b8a2686ef0ddc55540dd81ba036c50b4c7586c6139423547d18e6e1cec2164653885a1f443294c7380ba00e44f94c718f221aac5db8c45988a1d72635c7930f2a2ec2634cba3069a319637c87ac988f311c3744c63874a0de44ee4c618e061a525f2c4e517422c4c5f24c5995de19f262bc1b1060a1a6a629c793117e1d8a627cba116261b144c44c4986ba2812522ca451745310e01e89f2865f0ccc1978758907720ec3e4882e86ef0ddc5514c3b818210ba61cc3f5085d30de2d48bae97b70bf45ed4c35907610c2619c83d106130be7e38b2317a230b67ea8fd70ada3efc7e144bb91fa289a22ac611140d046622a8119097530ae1c5838517e1308e7888c1f9dca3bea0fccde503f2379a60ecf59090e3d6a60cc7c915560da441a4c159f663f0a609cb9d01620472608cde510a2379a606ce0f1c2d292623a8ddb1bde37c46f288e9037a292430184548bef17dc4164a6f86ca11aa27dc4fb14dd1e767ac879d1eb530260b3854497ff2bbc5694bfd9202289a5fac399072610aa5f9c221044610aa5f8c219043610aa5f7c2df032e0b2a5f6cde51092379a5e3ce9f069a3a822b3c567178d2fa63e98b0b091a0ca441a4be5974213cc274898d0bef1b145ce409f813e17da5eec7b508590ce65ce830502390cae7a88f66860f0c34183832b06712f6e0d882c697af070c5d74bd595c62bb45d84bd39f8a3f525e8ca85120611044c8858d0d6a17e25e3c565175d2f0e17f8b9c8fc31f843f2842c9783385c715497997421af4589860c92ef2bbc4bb8c5f12f12efe3628670977b1a9c2164bbb8de219825dcc2c717fe0b325dbc6ab0f221d825dac7050cc12ece2e685a6975b28fc3568bab8df2230c3ad4ba98ffa12f25c5c8b917152e9e312817913012e6e5ce80e717330bfc08e4b97869a2e8a5cacb9f0b7201141dd4b9384ea2fe413b4b91885a2e0c2294b8f95c22b6a5c6c8b517171f8c4564b89836e06e42694b878d46114a5c2c28102da2d0a5c1c7f70fe610b20d0c1a108552e0605980b10b112dfe17e82d296fb26244c6837306712dee30b8841107a1a7a1a7c34b069e23ba5bcc6a708a51f2e287850d0855035e20f80d70f9506560ad819513fd2dde3fc8b1315a12dd61de8c1707812d8e14180a904e92ca64e68b2896bb1bdc3c7875e96b31cf451686f70f1e22e43af4993886218b448d899296a722d43f788ac96a30bbc5d74b4d8c4e278a559c2db01b6084416946fd95662ad421846eb8dfa1baa5a2c1f5008628c25a1c27917be09ea59fc7ef15d22b72377c9050ddd269628889a496730d7c5024b3782e627fa59ac5c502ce07245fe81ca965f07c40fa842e9657039c594c4e909651f2e057808b0f952c9e02181f5039d2c96174815b03952a265d28b4b0f012a0e1cf83a108552a064b18a14922328bc5d1434d869a24445cf4a7f9ed23d3453ecf2f1e7129ee7d88fc08baf3e9c7c285d694f33d7c7b845fb8bf63d3a53bcf351e9d29ce79a8f4894e33c3479144c7898e3bda536cee11ded244e7708efc920f244c4834a699c7a394249ace3d1cad191e3238e26922b384c71348ff9c2638b22dec5bd1c01111e2238ddc91ef37146ee48f1888e375a474cdc51bad1f5e3a58a831ee51d2e3868a811ec11c362fd8a7f1e9517ee2fd8a7d1e6d17ee2c38a7b1e49161e2838a791e1d141e2638a771df1131e26385070b0e17ec75344c7898e3b8a283c70d0a0e29cc734470d8e1a29c4729470d8c9629b471f464b8c8e245471446478c8e23fc70a46478b7a23dc70145bd8b3e16f46f6459f888e167c6ec44478b06111c6e34035801e0034219805d0cbe00d2314c4f314d117ce42481ff126913ee474870c86272df45ac409f8626027a26dc4fb09b5052627d8148813b13ec04e406789f6019a026c4fb009917c62f985f08a3718a428d44918c5212420bec62902f917b632585ec8b03191c2c0420d8c8e083222ac455151112ee22a8d53097623c46b5458388aa160c3eb8d548dc31b843a54a85950a1d2a591cfcb1fb52c867e48fda963f3f2c7ec4b1b9f923f6258acfad1f792c3e7d68fba961b3df42ff4b059eae3db257fcf551ed92bf67ab8f6a95f73d547b54af79e563d0a57acf031e312bc67828f1895af3c1478d4ac98b863bb2485c90b1dd912fe72e84be957f397c25f4a759cbe29d255cce351c91) (ReplayFast.packedGroup 6 0x28b43928a1a8b8325445cf85c11b21376621b842a9baf1f543e982ff04f537564b18961085937465b3898e824b2e740928be7023d17062e085bb175d373e5a787849b9b07145d74dcb90be1e026e4c5cd0bb236d26e3cb4b174937163988dc391ae21945c54dbf9ef217f26dec7c7174136ee58583669b73017c4f94db792a22e7c5d785bf1b2136d616e82d5175d36ce5a5898e9b6303b421546af8d5a1abc1dd4daf93622e92390c6bf0e4136b61bb84309b5732c41e14da98de61a526d3c2ff0c1d2fa648e8be90861369627684b290af03ac4fa465385ee0bc442b86529b47037c071842a97972e740918bcb024936865868b0e9b3f25445cf4d9d87f20ff45d745bd8b3e16f438a81f91ba51b565168a1a849b2e740918bcd0da901d603a80790499366e7b18d6d99ce3dd43684937804200643d180a517251e5e1c08d6d126d04e609c879717391b3e5ce80610d9d3666041808f04990426084842a9b2f01fc044824c9b2b008400c82ff0f49364e3af8c3d0ec130d641f8c349b232e7c4b2895b078632c45d04d8f9aca358c09c8cbb173928564ad8a5b142936364ad8c4c87fb3c1c1fe8f088813241451343f99e123c1c1fc840918532e844978b9e881b3c1c6148f0887fb10341fe8ba094f329e42eb4d8b9f6a32526c4c96108ad1e0e4a987829b0f1e7c7e18d859f5e3eca4c6cba114b61b144c64d83973a296c2c44d818ffe2b426bfca5b145a28826bec1d3179207426bdc7f516162b626bcc9bf085a258450a4d77973a0bfc09144ff961213fa6bac19f034610aa4a5cb0b07371134568438d87360e345d0894b173d35ce3e08081849202041274d719c563902475c8eb193935be0468a409a27296c5ce47338e66344a6b6ca29173d35ae01f8d6983ea0752626ca1f189a2852632cb4f18c9359e6328ba29aaf25845134a6791ce299a3d1c2810f4526fe4df89c308590e3e0dc800d071e00ec6ab4d61973e16c41a2838f00760eea61bc5af186d357e5d08381099d357651489b519521dd42164be3859e2f8c1634225844a278a60dcba107be306c38b46998d322e726adcb670fd5356617f82850c3a02c413b4ca7936a329a6abc42b0f7a27ca3f2c7e50d39355651986ad0eb9354e4da8d51945a285a695c7e511011f6631287d8839b0b7c0e647af973e16c43d742059a5616c45cf4201840208145d74d1d8af610bc5628d1c9a97132c5d74d4999ca3eda6a3c35508d535163ba8a1712a61a0a6a1c57b085d35063a2874308592f8608e8be1023d34fe3798905085911962338c1b08c934f60e88cdd0f0d34ee3028ba09a6f05cc1384a6f924629ba69ac43d176134ae6958b9e9a670d941b18c51955a31445534d3180ae0482697c0b1173934b645b86f90eb534ae5ba80411305177e38b83e10bbe0d945514d299436140c3dd4d27800612042174d218c0a0f0a3d7cb9f07021eba376cba314521bb268fc15f0491347600184309a372e8c4828b4b0dd134664918a2697b309e45ec82749a2f0ba41244d158e62344e5198a16950328545408d0e9a23258c687c9610d0534364a88c589a172bbc56e4d098606235c684450196321402684c0b104e1341e5d083df07c61eec5e689c50e7a2e72331c6ad0cc53416034804f039d340e058811e8993132403b811c9a033bc45d08f111e2624bc76e8a6c99ff1cdc5da4cfd96d2278a619c8d5186516a62d48bb299f737946f381ff040e10ba67cc4f119ef02c423048038f1e200a05dc1cb01760732468cba516d2234267aca33143133ce362852099e304bc0988bae971b236c5c64c8d92b63232677c3450a7933b60b38ceb807a33a60d181ca96f32e945b48b308fdb1ce43f686c116f1323652d873d142931a621d8430985f2e8c5a78c6893bb2e8c62389dc92d725ac6174bd192d62f42586cc8d1619175e7d28c8d0bad1b4664686d0950f180c5434907978e241a2d1cbc70b4516965e385a495932f1c56444f78c0613da23ac60308e9111e2398603088d034e30180d28a0f180c5e384730a0d131e2398603178e131a323c60308e6191a325c60308e6192a386c473178e180c386458788e6180c5e385871e4523c6239860311e116f630184730b79167e30184730b3d160e30184730b050466301847302312abe0058aae9537002c54d45fb8c062f1c23985fa950b25ac54246e192d61b82300c96b0c01240e4b58902962b3e9458a4b0f9f4a2c3a2fecc8d0bf917fe6468f7f0bfd339e7d28fa899cb3e947d547298e521cb42164a47948e27b21a6c34d1745338e0bb89fe94a30bfc5284ce18856134c1af846099bf22dc6644cdd839601440e84cdb835606bc2154cd9859e2fac1684cd7974610b466289010f591c8639087fb170d33560db81b90855334e3fe876699a317140e58045009219d2667c7131c89205656f8ae517610c365ce830d0d722052666c4310dfa246c5544ccb85be06940e54cc991b61fe44564cc792422ff262fc9dd18be277a662c9bb137a10b2661cb4b13cd33064858181085d2cd602282e9166931965168c6499172e7c01d8b7494eb2e843628b191311242e23d8483175d147e5e38c8d1f4a25ac7118713122a390449a8e5b0a3e29d42d2890b1dd22bd477f86d31e2a2bec7948b0d1e7a2c3c7a88b1b1ece2a147bc84410bfa322c7d586b51f6e26447e28fd51205)) (q (ReplayFast.packedGroup 6 0x1d843af8d9300920bb40e54ce9896e3822634c03919d127ee24089fb18d13b1e3618ec699ef189467b4ec78e5e2e1a762c3630c4a33e2202cf07080a3c225bbc74114661ccc51080e71a25265628a8e411ca901a60348031023d0e6e4ca839b13962ddc5ce8d7f17452dde4ca839b13962ddc3a080e70a0628b45d14b7796ee0bfc5898ad10ffa1942761c09504e13afe6b68fb299a71f4450a465185b219424cacb7705f20bec6698995173a3afc7614eab9d56278a761c2ff13920b6410882d10e82140c5168ba29d83248475a4ebf932a2e745bb82f905f6334c16c8ebd85fe3aee1088cd89d7301ac0924eb785b2059c4968cdd03a2020405f87c119de10ba632cc6517453ac65d186f91d6105de0bb80ca8da333943688603178e11cc3a58f768a2b339428a45c399ca170a483cce5120d24ce6728932957f339455f44bf99ca12fa283cce50a0d131e67284c68b0f33942c34eb596d237aa758ceb117453ace5d184711d632d3c3d64eaf894612a42304eab98b6263a4caca5b139226544888eaa932b296c41089c91d5e24844ca4eaf94b627246264d7f8e4a35fa755c7251441265636285c705f22c4c4ca8b97144e259c7554ead8e4a28cc5104eab973e1b145898c4f132a0dfc1f783c2844308843ec4ea98c32263a634cc69085d0d4e1a98a049d4f2c2456d4b23934a16c42d34099816a02640e8496b9f7e339c7e2896b16463ecc5e88faf0f3e3f52072c2fd058d016e072805b13e53a965d08a5b16f93a8e5ce8d77816235da1cdcb13073526e64dc8ba284cb099412e897e80e301c4039846080f711ac03d84609d43134c2158a831671264e16c8b7e8d7b2e8431986bd13253a7e51f86ad0eb523ae78088ea8cb32e944da865886732e7403083389d3b2e944e089e29d371c8c45b88ac9c4f0bec17b86c51c4d15ae0b2856b0a893a6649f8f44981b391449888951819049e5ce8061024d3a5e48884c3142e3a564da8ba29d271afc3964e918f92211441a43678d8a236c1b34e8f9e0e269c7844e8d8e263902745ca29128a287a744cfcd1f9e2b1c72e4c399e0e3c2408a8c389a8335144358d409d0f22c445d8bb09d0b20f44208620971b217c5c6411181220442741c2ff04ee02dc1384e818502093a73fc24f04960bb4238875a9cfb0bfc1384089811209da73dc0a51b2939e6142827f175d39de052824c9ceb254451486569ce70b646074bd9850205c45ec4bcd97420f8c5e683de9ce32b845818adc9cdf2184431842c9cdb3c1c3dc8f089cd72e842f1806113d139a60408969085d399e4a88ca697872f0c5dc4c7d90b231f2336c95b0cd92f16585858515b10e9e5e283a7077d39965d28e0d13c5398e5a1828110dd30f66fc8c3d16b9398605884e908c137ce6fb8ba499cb398c1768e6081a733940698c051bb5034e0698df2980b37946f38c051ba5397e78f8f1d13722e8a72ecfcd18be3f3a396c72d170d395e16c80e7034a276a729cba106aa11ac0c283e0818f0924063824a868f0d1c1b0842c9ca300c401681d29c9f0c0c10882d29c972e7c2d8833f077539264a88b0b15ce2b7239cc7350e7210b2723cba100c213b44f44d9983ee07cc5d74d978de6198203acd971b3201d40644c5595b631545684e3f8c8606c41694e3d973a13a425a4e3b9b821c1c6f78df103f2374c4744e3595423efa719c0db05be1b6e36d82ca9c5b2e8c51789de9aa311146a84b6f96de27925d9c2d917e20b222d6c5ad176538a60b081ff03a1389e226882c96ff08445bf4e258e4622b270fcf631eca24fc7a28a729c2b2c4c33e4e1385b61ef41644e11961619da363c24f010202fc30240638d8e018c5ce4deb8fa62c2c551445388a62e1c6f54e0d936a2e8a704c4c1175d380e16d80db0591380666284089bff23842464df98dee1e3c3b04df7936a2ae26fac0e718ad1f7616c87dc9bdb38dc14a8e389bd701245cf4de992c2258c3404de3961619f2607c2c917ce0b3a55ccb4b18b92ac655c8ab11c6e38e47178c0f1c45378651489b51441377e4b18ad29b632c643884d918022005c269835b09ca118262ecba50f0231744c74c9f8362327a0bac15f02e934ae5ce8d4d0632046268ecb9d09a613a40a8893a962b25446c84b0f8a8607440e580510f812c365868b148bff17fc58a45a38bfe2c3a28ac5150b4513de27b8df299cb034c6fa4b1599ca2c52673cce51f711f5e3688f5f1eed170e2eb8bc708e6180c3eb45a58b4a2f1c2e18eee963b16947754aa78b4a3ba2368c6d119cd17f67bd85fc909f03ac6d8484b97461e74427884b11f11c9e074872717391d06074874117391cfe074873f1739177e33385de9327264c5d043d98dca2e845558aa7163a0d941ec4cff85ea0ae44b1894a972f0bec3e38b97144d337e5858c58843b2e9410e8cfc998f1c8c66f4a498632180c5244cc38c860b6c06d81b116fd2c4627284f309e237745ce4a6781da1cca186cb1114cd0c26184830c99470ba465149439286331a631ccc317492ff64a78bfc97531fe45d44b33974a2d2c5994b578c322d5a390c9550e41194e17d865293871afc69547e5938633fa353c6a70fc9317e2be8d1c988f317c5d14223844603ac20f8a6a96eb0de45d183a5188e318a1afc50d083a0d7c44848f796ea2e7a377c9b30ddd1c1e54388f68cdf1bcc383866e9bbb) (ReplayFast.packedGroup 6 0x6b665883e7018a07ec43740fb8bb6076c0ec898f05d6189c13c40c7973e164c2c28597161614fc2a4824f049216d418d823105d611c452285d91b7a3d3a003cba502ce16142cb85990b2a1b047ae8ba502ce164c2c285970b322c2c210821710d621b40038ed10aee150c29f822f0ff218647688a3f02ce263c62c8add0c4e0b640e581d119ba030406384710dee0944141827f0f463c6c2f9820b030e054c107806701f6250c18b40fb97422c4423183e10162018c0128064818f1ac4768875b0f5a335c07d810712ce2e1c3908be50d49001e7ae81670b2616142cb8599042e001c23882e50c321d8c172860b0c2218643fc800708e2085c5d280c710da21ac3e385970b0e2e7c0b385850b322c2c56e898f151a277420982d904a23dac13f8a3b035a00247ab41ad842e165c5cf858519d20f0c24481ad05b225fa3b1c5430ec6189c4c747638c1618445cf82d904a20bac273825d00860efc03681d48d83354c4eb8e6712c2258c5678ba1173e1a0c45682d91992235c5ce80b113b608445a680cf1b2a3a0c30283bf1e8211c412486190f011a960318120845f1864436886b1da2219410b85850b322c2c2ee898f1742189c4a184570d063d245c38aef0d822e744c080b103b22e4c11781d08aef2c2c57387f915b910862ca8f5487ab18643c0434b966614fa12ec283173e1e8c78d818702a60efc231846b007a09744ff84d286370f0c24481870f450bae13f8b9f19d212244c142e5800e11c410b816705b20922003c217174a2194063886d10d61f1c2cb858702ce164c2c285991dde001c2cb8585042e2e9443280c710da21ac3e381670b2616645858b4b167e263c31382e51dde161c5cf85db164e1a945058549030e1e8c5c98823085e15dc17542e5974a2c2c436886b0f8e1fe456e8a8d1696165c2c28eef07aa161c5cf831b13ba291420983bb00921d8c1a58f57084223745be86c51db22e72003c5430a7e28d430c87f91ec23dcc1728007173e2c2c4c78add0c4e3dac3ad8a451472290c2448f5f03a22b8c34f4f738b2e161c2c28a0a9edb15345b14f6b8092203c0e54f61973e16142cb8599161609841218eeb10de1224021806d15ba2914518880f0eb53d5e56f8ae518d63d5a505c60b05d51a9617281f303a10bae5cf8ce907760124516875a818f2e7c0b385930b0a165c2ca8ba10bb23d5410b86a508e23dac2a4824b0492031c11882eb1b551a962ca8ba50b2e164c2c28ba11eaa085c43285990bb2161c5cf816716163bbc1f683ef07ce3d845d28ba107ce0fb43d183ef07d20f2410b8b110fd62d845ad892d0b0a2e843fc85990bb2059c58586110c163bb400382e5063628e452188150d4a2ec45058203108207427b0c5430a7e087c30c86111962263c00382e516c22d6c3138f5f03aa0744024875b1472290c5ea8bb1157a3d827b5cb9f0c22182c7b6860b0c220fa47b58cb09edb0f0c25b8ce91ed739e4172897e9ec321045054f5f818a0304437431b96961d6c7a787ad06de0c6c3414f5d974a059c2c985851e953d5e76c8b9c9eab332472b8b9c9e9f2d2c56e8a8d0f593d2e5b3898f0fd6186429f4f4990d621b43e3845715b93d067a38b9f1e820f0a7a3ca3f0d621d6a7a1c1c30b2616140b385429ddf0f0c5228b9f0b0e3bbc1df4caf92b632ba7a0ca451ddd36ae6748daa9e6f28b43988a16806b00f401a4f3582ba27fa799c03d00b5313e5308c4e934f05ac4ff497987aa269c4bc4caf945a1cc46574bf78e6222b218bc42d0e521b0c18b8b9097af150c5eb821f8a7e087c2a14587973e130c5ca45478f922aa4563854717ee150a283cdfb1cbe03a42838a711bfa161a649c7770dc2324a798c1611afa02fc1274f2d869a24a2795cd5317453c965d289b515113c860478f209d0f293c7434935926a1452791c7d510593c7e0228f1e9e4313cc52b8462866f2e7c2178605066e0f0278fc15d1e3b17140e54cf3973a296c6794f1b8312030c2174b5391b221545a94f1989de11da787cb9f12a22082786c7b11d493c2e5cf85c50771373e5d289b51b9d1e6e56c8ad118da256c3cd8b9e9bfb3bc42068ef2953737ec7038a9a926338c44984c3f9706236c45644538ebe30fc3b1429985320a5421743178d460c6c18b8b9f08a617141df4dfb9bf6085c6fe4ccf9c4638bc6674f058a8e2fdc2a14f038faa2d0a75fc7a312fd20767e18f631d7d206e40d881d06ed1a9e353868292bb35247e2495792ae25742164efd80920eea77cc7f9133506a617f8da3059906860d481a09def29a44834ef5973e10bc02087ae9ddf01243ad4eed870232c45d785cd07c53bae05c80c316853ba648d860c9dc711a45ef846a87570dcc1d58c509dc3383c3898e171ae13b7e17f80e717713a360b38e8c876f0dd41db8c509db3190c72b4ed785fe033c6594e8d85d23292692c42d137e289a0aac15f02a9348e3a6894a8b3f33145d1458381d22e746a68cbb0b3d09ee3d1827a8633160c074cd231a4a0c640748b9c874738647158e8c86e30dc41d18c509dab111432b4e7d816239f2769caa71dfd30262d98c089da3253c4aa842c9d9f11c41244d3f885602bc23042918c0a0a4465845838b06046465d8d4e8f672e8c4ee8d3f0f65073e0218031039d3b363ff87b498cf2aa46338aaa9d970d346324ec9868a15a45fb85469c13)))) (q (q (q (ReplayFast.packedGroup 6 0x38e20c6cdd50317295c510410982b627fa07fc8030ebd032e0398761064a0cb44184073864e0cc441840078b2616142cc8595000e2e940f489b505c22e9406589b5145a16142c981e9000e165c2cc85950e4e354c2818e6714362b3c3c0896112c62e8407f84f3131e085c73785ad0bb20b5c313816705b2149c5b3844308e20d0412482511baa182c30882571cf210dc58a818f031a062c013846300e60422221c5950b26165c2c28517173e0e4439385850b3216540b385271c122f9c3a542e18f02085c16c82c881970844065417182e227c20f4c1670b85061e4ad8d7e8197032c00385990b2a0b6416440cb974a26d40658ba5169e061c10b8780830f061c5d08ba501962d3c0738b9d0f02196c43187c71afd061e0f4815d030d07a60768593109e134c4624187800e2e9406585930b3216542cb858505ae061c37c8b4f01ce2e7407687270f02196c4c788630c4e07a416782ed05c2110c26989ff02d611ec51f84828887001c2cc859503d20b3c1768ba501962d3c4c786270f02164c2cb8585030e1be40738b9d0e4e231442789ff02d6110c51f87210e19120e3908cd688f713945cf8eef0bf618141e484830152118a221c4e5173e3bbc30283c900f507a65d280cb169e263c5b08b5b0c4e1e04431865b000e164c2cc85950b2e16b42c28c870bb2145c16b818709ca1be40738b9d01da036c3938b0b06060a740f484d3092a27fc3ea826902d611ec37c8b4f16161fec3f3844d0396127c221447b905a1afc216849f0a1107a6003829d06062e9431384e50b2a166416b85970b26161428b85d90b5a032c37c8b4f01ce2e740768b0b118a07a4427836507920d544ff87d504d205ac232847b0b0a165c2cc87e7089a33745fe842f0786121c716447b905a1afc2168bfd173e0f0c522847a8a13110c1dd449f947e335a221c6f9169e2e7c1e1860500920f246298463090e242c4ef89dd088628e41b6890517621824554447b99d212144ef41e98b7a118413489fe830f164c2c28f4a819708445d28e0d174a001c2ca852704c20c0c2c2859302ce170c16c80e7173a03b407580db0b322c2c06586bd09a6127c24a89ff0faa07a40c385930b3216542cb85ad000e149c0b380ed0d7a134c4ff8495093e03ac0658ba504c216142e182d901ce2e7406d87271616263c7a5862705ae09541348777125a25fc51f860b0c2211c45d7876307221eb44ef8803121e11f43ef8546830f2e84362882d1c2220bc5678cdd03a238a44c781c7018a212442885e704aa17d42f5892d12fe02742c0860b0c22026c5d7843908f601fc6668509030e150a3efc36508c51af635e8ba10fbe039c6bf8b9c8d7b001c5d285950a4e16142c981670b86165c2cc898f1e96189c16b86bc8fbf2e9400385950a4e16142c981670b86165c2cc898f1e96189c16b86bd12b62e8235ec26105b2059c2d688c5109e27fc12a8269125a25fc232860b0c2211c45d786bd0bf5032e2b080cb1d411dde5cf83c309120f9c3d1892d0c1618442fd47639b261d8435881ca8e971b445ce471580921f7a386c86110c6335a2fdcb9f0b5a17642fb85fa85af0b5c17982ce8da70f4422346d18ede200c3b88dba8d8325443fd8ec68d7b11f462346b59eb211f47ad46a5957a2b0c5d8469d8c5a1af2345c9051acd192e4d084308c8f2e7c01e89f307a60efa304cabd0a8503fe07f8b948c0726440ec45fb99d20f0a0c7c3bb077e063c6e645f78bb232c22ebc9ad14ae3772003c731000d170e30c8b4b0a7d001e0038ba510be1962003cba5136a001a2deca0500e210aa2dac77712d503a66fd80e90b79161e3bb8d8a8aff397c6fd80e90da115de72f80e91bf6170a239ce5f01d237ec67285d7178e11cc301874b1ee1147e72f87770a3d15263bb8c94898f1ddc5e844479cbe29c2220ce5f15ed108672f86d2882703a422343d181d237ec26343cb81d237ec323434b81d237ec32543179cbe37ec0748ce50e190bae07488f0823303a408c42e59bf61c5212ecdfb155d002e6fd800b1c163882122ce5f1bf603a467285fa845f1ddc22041d98eee1ad20d6ce5f1e4d03ee6fd8e06818f37ec70240099cbe3ca2003cba50b26165c2cc8595000e07142d68f4317421fe4544886b10da1f1c1a58316800f2e940b385930b0a10840038009018e0bb445c88b3117a226444e8ba502ce164c2c2886d10d63b442bb853f0c22186410f8865042e16640e586b103a22c2c56e898f15c2189c117869f087a07642ec8ba10d3a250c34140c782ce16142c982e48013152400385990b2e16145d282ed02ce22e40e8821710ca21ac436889d018e1864308860b01f6226466e88b3117a164c585898f0c4e00245d281670b0a164c7a54009835a2e843e38add048a2e940b385850b2e2b7c54689dd082600245858471145a3d3a004c25105060bac0048815133a0f441e585f30d162a7c30442458a86083c2bf824504c2097413c82770faa02c42fb457f81822e845cf85850b2e2c2c17585e70bd616040c383c319d2031410182790faa18222a4c1670b0a164c17244219aa625844b1868307aa1a0c544853e8697248420441d99cf207645d740a38146021c42b42e587aa0d2a0c3c187085e15fc21c8a97158e2b144bc8430841f150c7b68b0e835b2e7c2ec82eb035a0f0c67481d9818a080c13c87d51069) (ReplayFast.packedGroup 6 0x30c04f821d04da08cc11b85e91e620f0c24481410bde0f9c0ad817d0f4605ec5a1421d847a28b458586450c9a193c2f884db0bd209bc15082a51b6e13620c7cb510a79052632285e90be219320a0cb9f174a33fc516809f01023cc4302807b12ca348a04fcba5013b39bc32c404d82822eba025c04d009501ee5f08b9e809b2e941c6809b1741012e025823d09622c2c16c8211009a25445688adb0ffa171c5708aeb02ce0b440e881cb19ba071c0ed80c50d6217a42f5820d12a2084416c8a2d1d7a2e743928ead1bf229740a2876308e21bcc37c894b0fb623ec54b404d8096084416c84b1173e01340cb8c6705a101365cf804b174a084416c823d093612b42588b0b00f6012c5d28cff173e084431d82d9047a12a424d84a3095a2c2c3fe81a3033e0abc5688ad912b625845098a0d0b8e2e841e183bb018607141e483e9038217a473c85f50bde2d0c04e817d0a3605ec00f8eeb009a1fac1ac8adf15ca33e462c407b85a2026c5d0809f179216fc1e085e907da17d404e807a813f012c5d2809b17422e7c11e849b095a2c2c1e18489038a01ec04f85e8828b32545d2409b92b60e6a03dc1c50096084431d82d9047a12a425183c907d20f9c73c82f319621874235807b08c2089c21780af02c2026c129404d974a3c1429e851907aa0054737809b04a1012e5c3838d174a2e1c2728a2d16160b64108814512a22b4456d87fd0b8e2b845758167181e33641648cdd03a2072c5ce82610e4e12bc0768b77038e076c75685e914ba17d4033804d009625bc1d8806507c20d94513894b0de63254704414584220b645cf8145032e319c66c4145973e17145d28b8709ca2e7c1bf821119fe0b645168c6116162e1c1088edf173a1c945d287fd0346067c5688ad9141a05140d1819f09a61ff45068a13173e0dfc2728b0b00c60f4c1eb83c3093a2ee418182ff1702162432a846108aa37520a2c1450fd60d6456f8ae518b105167d78b87173e0dfc58584e501861ff456c818f033e084416c8b0b054a099c15582f304fe17a45dc8b430bea17bc24e80e7029205f443883bb02f606f400f8145063d063e0d1819f09a6370423a80d3153603ec69c83191c76031c70e8ab11c9a12fc76e8ac91282333c72c8933154e2bc44ad8ef31dfe3c540048441141a284c1088e231ba6401c5168fbf1e8a3f740c7826104862ee424e80e7109e21c41dd8b9d1a9a2f4c1ad8c23037a012465d8df901d21e4403d843b1bca397470c879d079638ac57d8b94831f059c0d1819f09a60b6410e81670346067c2698a0d1426256c1088b9f06fe0b642728a2d04da09bc15081c50386063c2e086bd07c214f4021849d06b618645dc8d750352263c18180af04462e74313830908ca11c40438df913f6277a10ec1cf043e139458585e90bde146c28c835b0439318666c82c905ae098424e84ab078607141e48c611e4a0d6423581cf1092121468d8e6e992f07d402a8a30871b2e9451a8b0b0ff23be467f8ad115b20e344b085c70d061e045998b4d05b218640b3853d0422059c5cf84e5049e02044b4831b0c0a125c1df80431e36351c3d14c958e1e31ac649cb41131d0196031806498fb2e943138259131e18645a7892c98cf076c0b38d7c98c313940b3821c98b3134c5cf837f173a1c3c5e948498422182c142892c88ab0d0c5a6421d839e1874305846b045614f20e7cb9f17d233a422a40c3974a33fc16c8df318ba08745b48b270fa63ad430c8827125a2aac1b281670b8a14f46f48849018615ec0408ad10c0a10bc3fe81cf07c1314e1ad8a04984721bc2fd8e530162061c5ce4be9973e0dfc6d54be7893a0eea5f2c5e703592f861e18bc907812f4e272869901663644230842b0792088c238859697a330646d64bc781661a62070c0e1015a04725cacf451c86395428a85e7035a3cfc5ca8f511ece168c2fe8b1b1a922f4c2634b959e8a3d8c7a68f391e5d2e1e5d0895b07362e925bec1170fe10cb65d2832d1e492d462bd857d085d0b9e1738b50967f3cec7a68e1f1e5d1f363f787cc964f2d3c63e4b0f81622f8257bc0cf05b6276a561ca2912a228821e8c3d10a0e111c557c9411db52a7e2628a06952f0c9c1054a9394da111a538c9011a31285606d80cf0e8228545ce4a6396e62fa46f54a43973e130c1dd4a39921a2a4a51acba5169e372a505c95115b926864ad8d3a933f0c0c416498381ea03cc1dd497992b62b724b5c473062e3d1449f8a7892cf2e144374917814a10ba482cb5b131d23c63628db0918b057c4ff489d9baa354a44cc2ff01ce0b1a42bc6a11989206e40d8c3490a32d043c248499d821a02411c68319912056354879114751f7e7688cde8977245c25d47cd928e342a3dac8670f9a1ed23bbc9a308621ae44cf474b8f922b1c633471591ae22b235ecb9f0092063a2a1cdd30a85182652d8a1c8bf705443d245e79de62e845cf8edd1282308a2deca2d0eb50ebe1d78a308a870bac2a145ad8c02324a2cbc3c3077e1c545cf458582c227c22c0cc1d085e151e7ac84811eb5150e1728c8501d1145e7798ba11dce3bec64b450994c6279224ac9ad195d120e7ac8f5b183a349c3ce447b8de63182221c9ff04aa093a1acc6270fd50cc673c8b42865b21ac43687c70d062484700432790922144218432586b2389a170c2ed11723cc214cce370532)) (q (ReplayFast.packedGroup 6 0x2d8c3898e59173a3534499865719761c9455389610a863bfc04f83a31e2a383c72a8009122a14542208a690bce241c0d68a6d1e7e111c7a88b3f160a29fc6b685fd19ce17fc2c381670b8a072c6be80491e5e37e40ed8472841b082c076864684170d8c2698c491a7d076e2f98de683b33c440d641c7974a2d3c43187808097012c04d8ba480cb01140e6404b80ca3be40254141861613f2025c0651742012c5858b9f008a2e9451a82e90b8a05043fe8ad112ca25844b183bf03be1a0c1f38f250f021e8c30c81670a7a091c0e480c1038b0244302414185d2059c0e5406580962c2c03281c5173e01945d0804b0422050427280db06fe130c7018cbd0966068c2694141973e012c59a8f6f0422012c5cf804500ca2e841748dc11616374c4b487fd15a22b644b285c7077e32dc1e78b9d1a9a34ac52488e9018e05020e2cba5133208443fe8e03097a05263a08e6680cf2e945b48681104d01960258149038a036c5d2821105d22c2c4cc87fd05a218ec5d084e5047a393477990071f7e3d146e0847501a603ec54d8fdd12a212b42548a9115b63ebc2e38aeb15c2059c6348cdd03a2072c0e381db018a01146e985e91db633fc2fa85eb00ce083413383091c461c4c3268c7d156e34ac0328e53097e38ec47487a31592031c70e8ccf1cb224cc5538eff15ae21dc30c860b131e2ebc6ce8f2f16c22d6c21e8f1508422ec4004884d1e7a082c7a88227160a395428a8ee51df63c440d68f3914fe3d342d18b1b150a08bc2db852f03b226444818fd51f8a35242fe86b51ec521de5148ba5125a19645a788770e190c265d2821116d21f4c1848aaa838b2e945858e751cce25445ce874115a21ff452841499742012c5cf804502920dfc2e28a428293012c0a4819712d105260258b9f008a08f458589690ffa2b4456c89650b8e0efc1dd81c509ae05221e3c3c7077125a65cf804505d2059c78e4401880239e2475c079011e119243dca290cad191e5cf83830c8d21c60b081d28c9f2e7c658864e8d7b1cac6a8464f9a9601ea326c0cf14a119267ac8f5b0b02121423e820086f70f9c1bd4273980e09ca322c21302e626022f8cb511f9d17be1728e188bdb2a3454587ac8b93084449645c185ca245205cc0b904e916fe7ac8f5b183a146a2dacee71df5162663587608a3f18645a7824f0a7a070c73c451b940227ea28cc44d10f5099e7e68fcf01822b142bd820b04ce10ba28bcf2304e9136e48a8ef689b33bec7a684559e220fd60d68f3887af095c12c8460837706ec0e381d08783364442743b19e0e0fd4784438d8a2e06b2184cba516d20b644c78adb164e1fac30c85c702ce24b40e8853d0102337405f8d42855f336410b882685570b640cb8d7c82772d1413f8285027617245d742a597420d541f383e084db37946f38cfb04cf10e4193425185b233b2121c03d039508de235846706aa20e211ace550a2908ce217860506f5089e00f80231bda33ec72082e51c3238aa10ec08713e907fe0578a6b02a2021c21741df973e010c1f683be818702c4741404b809628b45858ba50186077c4a88f3715a21ff416c82110381077e0618b9f032e0b640ef81671af907066a986570e4e19945ce417b974a2da46f4882681872e940258b0b013602740618e751df2266c5ce87fd05b2084460740c3974a026c5d08b111a720c646e08dd311d233fc7b78a2d08ea034c54d80fb1c76031c70e8ab1173e030c39886931e6e28d44e787f90b8a25944b08e0f1c46333c3418e171c561e045998b4d05b218647d781670a7a05ec5d282d9139e026c7798ba1200e3efc7ee82bb038105ee0e88cdd018208440408249049e10bc2388f1b000a0d5470486d11a5e118a061cba501362e845888f6f1a720c6471d80c705b208440618c0f0281030e5d2809b17422e7c4a08ef31dba370423a80d3153603ec69c83191c76031c70e8ab11c9a12fc5648af5162233fc8038f6f145a3d147ee8b9d1a9a32ec32b80e912ca258470c80c3013e24c47118e0f1cb21c4c7708915126639545348aa70a2a241c77f85e714da3c540bd41c182ce383c5cf89411dba3d1404089690c0a0efc02181bd1e5e10bc6f285470af60b947e7851e82fb171c56c417b835a111c0048f3f167e11047a88d6d160a29fc6df85ff0b6905065d2809b17422e7c4a08ef31dba370423a80d3153603ec70e8ab11c9a12fc5648af519fe401c7a28fdd0ffa2b444b289610186027c7118ccf1c1e1c4c7708e591caa24cc28a8aa71dca179c47581ad00123cfc2208f51160a29fc6df85ff0b6a35b459f844714da241c534891505ca37946f38bed03fe120c7b18f4d14f902765d08ba519fe2c2c11e809d1e6e1fe477c896115b21a0c2e3878116660b6430c81670a7a070c2f485ed0c92191416182bf046e050204ec2d9042202744a88e7513361ccc5ce87fd05fe0b4204ec23d16162e7c04e82350b7e052204ecb9f04220b6411e8ba1162233fc5168b0b02f62e7c5d2821105b233fc58587fd15a22b644b2896102fa08cc11b807b077621c41f381c10f460274127417d96161ff4568823d145a1914326864f0be2136c2f4826f05420a946db84d882f705ec5cf821105b208f45d0817d05b22c2c2f885e9038e059c6be417d8c9a1914119823702ce28b40a089610cae0bfc5ce417b85a21c9c50b896512c2) (ReplayFast.packedGroup 6 0x14564a285148e1b316c3864993928a2dda4c8c4330cd6299a4b9cdd518f5073e0e78ba482b7084c0ad40e181c22e724b7c9b5030d1f3658487cc8b97172c7b5496d8fee3a4a4b4c6431cad24d639e8b8c92130be45cb49078422330a465c5c717891fb64a487ec8a0b26ec5fe434786ca1412190cb3f1745068e1908346806b068c01a418d831a241a463cd6d14ee3d8a41cc7b10c591fae5ce812d1a611e6e0458248810b022c04243ab96e60eaa352c6a51f9d08761a88a0483330e2c0cc40a1814208723b2c197132506660cc8f328be317c47e643af8f4609e203cc27100f209e21d6c3ad075d027604e802916161fe45d28b67104e3444568470b9e820efa380ce411269100620087a28cdb1f3c6ea454f81ce276a0e0ca57143502760e0809d032e0bf45d2851f0a9d165e4bd8c6d12e507060e0809d032e0bf428fc2d91d7513e62578be68383027417e8b9f032e00a42eb8a2d173a2e945b3866d044a22bc4c78ba10c322d3c5e785c5125a2d1414082830f460b6432881670c0a07043a0853d12ca13e40a983e089ff2e84302842f06a20f821e5ca531b190eae60c8a6286131c0438e42e584223b7a150c8e70a1109864f789e0847b0b9447f418d87961c4c534409d813a00a4585818d047a28fc0e18b9c847b039c17f899b0ffa19420e7cb47131d070e4a88a570ec906364a8851b15a21cac538844c813b02745d2802916ce2c2c18482d90422063476f8ebd047a1ff45d0895b15a106365858029174a02741848b67173a063411e8b9f06fe084416c87eb131e18642e28167109224b40ef8081049214f4140827f0f4611c40e1874b0c0a00140e788030b2e09843938bb8847b084416c8b9f047a263c31d87eb0c3224b42e28167109209fc5f482a10a3d0c260148ba516ce2d3c4c7418d973a2d9c5d0879b124a1b1453084ff13161f243e783ab100620e209aca2d0e4a063204ecba500522d9c5cf8b0b104e263c10b8619169e171449681e905020a0c16c816719da092404e870b0376022c09a409d80522e945b3898f0c322e7c3f585c5169e059c29e82d9104e085c496828305022c2c2eb8a2d06122e745d0809d05fe303c5dc819f0e4e037c32f86b303be350c556413588561ff409a8ad1134224a243bcb73124637aa41cc9590f8e21f4382c7050d311e6e5d08925189d1e3671d80c6835b3c4c0d647159aea2762385c2df033e3c7a35ec7f90e29179e57588c7148d0fd62f383f48d6b34ac18c8bef1a7104f66b2813d1ac5192e4a88a908c8f0bdc35e403581c600d2314ca23149a287a100c201085d17d60fa807c8bd724244cb897a809b04fc02645e98f022d3c5d2414182822e722a5c54b120d17867e68fcf0dae15f42bd88ca8ba32c3c5ce45879aea0b222c2c0431e1515a624389de884734e46e08b9d1a9a32ec074411d861604721a4c3490e150f361e684230ee218a22a9cce71f89152e2e08a6889bb3b745cf8ba11de6250454944bd9e0e3c24747864a881b248453a4227957631aa107cac718bd06ee16f8446836706b42068d00818b036c25e4029961603144cc87f90051012e77d81d880532c2c0628999018a089c3fe821105b2012c2b481670c4a2c2c10787fd05b203145d2854f1d7a2e74108804b19b2098417985690b0a0b2431d8167037605dc31285530a9614342c388210b8e14f40e5860b175e13741238029004a12a40c38ba109ba31d40d9818707c1083e10785c712a22b6a2c3c95101891616108817701d603b442787cb09a612bc59c4569818a2c2c4a88a908a9f39d40a48b9d0a9b0bfc328451b9452254450b451594b61f446f044739eb23d6c23e8485175d111e0228f1c887b0e646394295852a27c21e3c44d1331089e0b38ba5009603141138951078e2c2c2e38ada878f170c62e43a38b8a33aa113c951161637cc56d81670b8e089a105ce591265031658580c504161fe4568420b8416031402583a3174a0314544886d10d637521d1cba5074621b44358dd48747059c5d2878107aa07a42a5853c84fb121c28d421f973e0114521420b8b8a2e7a062cb0b018a256c10587fd15a1082e10f8b9f0416011416c81670395087e2e28b9e818b08440258ba10bc22e7c1058045074617141e384cb09ae174416c8e790c4a068c062804b17422e7c105804516160e8c3fe85c5078e132c26b820d15a225944b089631252077c04f83e7106e0bcc424896c818b059c0e480c50c4a1554113843d0f9503163c68f05043e15a45eb854d0402031441c827c887b02bc13a43cf9bde031a1d1cb9f0416011416c83a302ce072a1e3c3c707750e8e2e28b9e8417082c04d8ba48613256c5168187142e2e743a082ff0ca21ff45684267833e05da123c4d31a7d089e2a58c5d0c3214f2106cab91749056e0ad8ce28417012c5d085e316220d8c5cf8b0b0aae153c2b0855f174a084410687fd0346067c5688ad912ca171c78281df0fd62b9456f8b6915422d845ad8e7d16c6082c5ce8ddd149e2ec446a882d106a018c42682a50f361e8c2c2420d8422012c2af85610a9e155c5cf8ba11622178c084822706fe08342e28b9e844f08448038dd3173e2e844a08edd1c9a370423a80d3153603ec69c83191c76031c70e8ab1097e2b247798af505b23d147ee8f6f145a33fc1138ba518ba37dc30c81670a81089e7118ccf1cfa))) (q (q (ReplayFast.packedGroup 6 0x348e5d289b50f01217642e86609a372e7427680e70671207e05980b1103d3466635875c8d4b1a947e6411d973a02ac08e4d17811632ba63ac9a518e9344e37b82e6984f2e841ed8c2707c134465d2866b0f01342e0b6898099fb2e944328cfc9a030bb40b381ca99f3189c058815099db2e944e08816838728cc4e081c299cb2e945b38e9c99070ba464140e5909e2fcc0724ccd8b8a33345cf4cdf8c7619045d74ccd928e171c2d98ea6996f0b6c1088cb69997383c711871309b5247e2d98c8891b3006400d801d123d1d6666a8af68c6f06842dc85a6819b03341c08b9f072e25943988ca7174903365d280cd136a32f2173ca3f0d5a1d62066c0cd173a018417385110a26368c0a042e7974a03345ce80610c6e26d42ee8155145a275c63089e902820d6c6d140cd8fde18dc39e8ba5136a177406688d91aa628b44eb8b1105fa0b9c5cf821112c22f4c4b187718d062d32173c69311721cf46aa8d450ee231b2066c0cd19962e7c2d884071252273c1f683e907ce084417e82e6999718dc39e8ba5136a146a526c60b0c6918de31b85130a22190c5264cc38faa2aa25e9cb85030e2f4a660c7831d5918de0668a3d02aa190c52645af972a01d2297c8db17150bbe2d7863705de14ba657c1671a2d31ee63d8ba498ff057c3cc452d89ba29ca0c5c9ad031508c629682310f3131f638b814f13d107165cf892905221e644bf816503892d4e39e8b5291b323644328c6c9847200c6c94af38d061e0251ec41d1665061e1f3818691771bcc6c945ab87ce1e8a203c5ab07630fac494429187ce0fb414841ef83362cbc0f74297917628f2148c2970521061e1aa83e2822b076420383b1022a0a6477b40cd974a03344b2839707022e7c4da8d14819b03340828187173a01842898da30281215e5d2885f0cb1209642b8baa830f273c0668ba5030e26d451a8af30a4a14a41a289d705fa08445c285dd178a2094437842f07d60fa4311861d1b6a0202579cba5030e26d473a8b9e830f273c0668105174a0d342ee85130a4a14a448389b5197a2bcc1a281b105fa190c108884f05a62e1416a82dd030e20945e2886f0c4618746584af38e4622e45cf8d5512a22e7c3568a2d174a26d4756897514ba2be45798144904b17745e28c1b0f4610bc02f824b010e26921d4c7a3049505fe3118f18819b2e942ee8c7d136a033463e873d174a26d42ee8c7f117237744eb817f178a1e8c1d4805f02aa0cfc3f7842b0fe210d4057882510d62272412c8ad11b22d345c943a98bba31fc5d28c7d136a275c5e28ddd02fe1cf46a98b11183627a46af83a906ca0bf4412886b10da2272412c5dd0fde22e439e8c23115a0afc46c8caf104903365ce806109e205044eb89e9019a05546d14cbd974a217c65ccb4f0f0132be5c28c958c4e21ba173c7a3170a10bc43780910c461874173897e80eb1e8c03a842e98ff2e9463e89b51cea2e7a63ec5dd0b66319a63dcb67104d0556109815498eb10ac3f8815498db22e47124c6992ae35fa633c1b10c86169a62cc0590e2d28f651e8c5898c313cc276869298bf2e944d88d5a98b32d1c4f64c4f9b662e92624cae315b9308e0d885a698331be43314825959a20945514297852e0a4c2174bd7973a01841858bd682df05bc0f7445f9baa288203ac09100e9116622f845913d12ff60318c1a8897112422589e897df0594217417f829a05fc3dd4be79c2e35c411a4be18e0e26a41e74bdd973a04ac73b4b9585022e525ebcb9d09e2174211bccc1046d2f4e5e2886e9793293c48c4bc580b22efe1f68c1a972f2e7c3568aef1da225d25cac1650f312e1e27284b29707060c3d149339c8224ca5bbc081085d2dce5638ac511d92dc678a8008925f24bc76e4b3f8b662c9616c8b24868f0ddc1a34b39936a2e92599c39318a52c960b381d0961f16cc0b38cca95cb01140cf8b2480972e8477989410095279646b87f915c9238e52a8b7111c62792050c0a108552bee1748c7e943b033c50e44d99dca136254fca3f1d6114be3088a9e845f08bc2974ad592a22b52572c8b717ed1826516860890732e7446d8ba1128a2e7439e8a5b131a1b1441c4a61974229845df4adf8d8a1ec2361c6c30e59080624082008e131cf43844ac99ec617f255fc2fd0a3d2aee19085fc9573009c5184aa191661d7a54dcba1173a236c52d8f0c952f06947194a8d963a3bfa53ecf650bf929a62658e788d3b1a745d04a6797062f72130c6f704c1101e7798ba11dce101c77d8edb1282076250ec74114391826392860894c71d046d18a1d9a262872528cb4b174917e63e98376888311042fc4a4d909e1d92423c6f30f5901ce0398430908b21144238bb0949304644744a479e2a13da4fac0ab13e915e60cb8cb888fb0bcc2bc4201890e11f410040b9944e1e8c05c842e944f06241aa846293f73d4c7b349ab939a26aa101cde50406379a203c91303b206b44978ef314d90d2e707834b0e263bda200ce79080e1002148c291051e32c24f8c021014a1e920edc1db1bc9056e0cf815a864f37941938de68c8f0ae432341758a1e08640ba438f8022003c1c745a5957e169225fc4bf0b4916de55f8ac88b1b12fc564422f845e16da220c22f0b19002600484409343002479f44f780123cf207dc4f701f5034e06980fa9267396c49940c79be2031a4cbceed1741) (ReplayFast.packedGroup 6 0x7600e801919f5131e011801f19f512c63f8827a83cb1f540f28832888b1f9c44544099002115c3ff84450811129e52e8b070d2d12963c98aa089432c045c744878ebe0bb43b143a18cd61dc21b4c6230c3a366200ac965002a0e5c1c48ba1173e2e941b483a114b61cf46f08ba2841b25b410643a1895e2e74256801507420e7c5f9848705b22762243c1a500290da65d2801507122e7c1cb8ba107420e7c25084ad094e12bc4b2848709621b1452d8a7506ca24842528303098e2fcc5ed8ba116321b1452d8a751242129418182ff0ad2189c31283691422068c59843698f621a743e4882f06d21b922b4cba114b63a9432a87d10f61131e1238461086e1f445c044b1802a12b41d0839f17e63b7c5ce44a597e62ee2243cba114a629843388b9d00c602c45cc44678c3232aa0b5c5451876074200acba5002a05ac5cf444f900a20ca0b5c37f1742026a00ac4ad095e00540b58ba501362e841c983991aea2eca211c89711dd0d0e7378bbb0de208d63b68452841b19ac756416b8ff2266a00ac0150ff2266a00ac4ad095e0054006899b0ffa2eca019c3e3006627a20adcb9d016238f20abc16705b208447344109974a2da447a40c1923a3142015cba3174a12ac5048a0f093a25944a8895b12c625845d0802b151208346278b4b042e1a0c0758ba50c4e2e7c5d18467089e1eb44278d75069a04245b3851f00f609a40ab402b92b62e844a88b9f12c2258c5d1816b174a12ac5048a0f096225940b3846702b63f7422780c1086a00ac31b82170d06001c293834d109e1eb430c844282b725445cf895b174212ac2438faf1e5e08946e0847501a6002c69c83190f1a3874558816b1c1e30344a88edd0b6e256c7798b9f1742250457a842112c2258c5d19007174a283425584b112ca1d0401586831bd20d0c7268e2301ce082c7708b9d08462a9c11a8ccb1dfe32741c684dd0d3213dc79c8a771c3e1e443c78f531ed217f436b8b050b46352458f84c71faa3f147df833502b6213a243c44f0181119e379842d086e113c42740c192c625842168437109d00ae4a8895b1742059c5cf85c517462e942558a09141e1d046cb8d3701661e0430c81e90a8a0d341a289e1102e2e942558a0f094a00ac24384670c4e2cc2015c965093a08944a8895b174211945cf85c5141e12940bd89e30c4e02e421787f1018200ac55c4465973e010c6f6416b974a28245078ba31d622d3c1b789631cde1e020abc46502ae05ac2b4860482af27fc13a815711d61812244cba50d022de204bc0971d8508965d28a0f044a263c2558951173e256c5d08df1089e0894504848901ce2e74585874101b603b46c987950f26213c5f98b6116b62f544f68769034e1a523b4c8c50faa05cc3f3868d0e351a560db8ad8889f0cfc5994443853a0ab42214225941e28242448df101ce2e744ad8ba112a22e7c25584a50e8208943138b2d01b6364c3ca80ed1a6e213c5f984371baa1a543f280b30ed61da42308465089e1f9c5bd8b471745089630c8a0f141212246f880e7173a2c2c4ad8ba112a22e7c50684b112ca1d0406d80eb044a364c55e8a5117452af66fb85b117462d1c5a081e9067e213c66a815f190e27fc18685450faa2af46354df78e82036c6c987930f2a2e8c5a087e7061a37da55ecabd155537de5ea8ad89be32c2c06d8a0909121d0407580ed134a37c4407880d0eb537c63f38ad89bdf387c2fe4ded87da23da6f5cb0b15b134de1ad889095e718145e3445195e62e92227c44f08a2278c5b482fd1a6d2f1e5d083e1179e0f8a244cba30de612244ad8ba1095625446ea8b9f086e213c19f8b32891303ac07689a5091127b646489ec891337ac4ad80e70956129424e874117461bcc6ea8437109e045c3798dd5174228345078bc7020a25445cf89650c3235ec2e383c309120f9c3d185c8978f263c3138ba5173a35ec5b08b6715c62bb40a28bc708c137ae3788dd50cba2e926e6c2ed11720b326e5c05503a516b67e890070b592a5e3218a969877337461d4dbd97420e5c2ee8e4692ab2e7427680610991247e2858643072e247a396c95508ae1cb26ddc2ff17e60b1a6c2c73d1843296c089454995ce01145cf43a59742178c0308c211cd50d768038ce718be36142a4433586ba0cd21bac375074a262a5ffc7ef17fd36e6584895b18a936de5d084f30f762f3c1f04db3842206ac0af8b369b633a0c2174dad95ce20826d5c3cf13521e322c2cb9f07da1612638ca3318e118c64888a330785138e5d2885916d218c2098cb9d0262138c0914d0d9616343230dc86b0c3536367b28d6c9b1702c45c94351979a1c5c02b805d085e0d442154787809e00b408f470b97b22062205c9290e15100e036878688030a0414184010806102c2174d7197422f64217860506ae2f326b3c9b51bb90fc61f88e78991b32343ff88010cd5357e4da89d68403121410041ef82da07ba63cc181029a31e2632cba3136a31926adc2e90f4601d40b087988f8b059c3e24d55928a3782610cc2107b5354632f8c529a972c2c56c4077811a01dc2334d479baa3b526a1c42b0cbe336a69fcb0b18a9336e66d8db8981b385c6678e31181933d64a88cf49a771f543e982709a631be4516875e83831c940e04d2f80c61b142674d2b89a633da0b8c42f0f4605c2693cba106c6139473580ad17e9)) (q (ReplayFast.packedGroup 6 0x2e8c42b89cf104e294404780f51d2e135c124897f12ca148c2948285061224a2047c07d01aa2e8c4e78a510c4e0b1415e82b5054e03dc5cf8523012614a4503865f038a24a4131808e81ef03dc124444782ce111a2d5c95b0b55121e03e82c1057a0a9c121816700de092442b8ba2846b22dc4e586f110ba08d44e2407d8e7e01f44b28487173a039c3848ba2934f1fe43f2cb0b15a11c266a98ba4890f2e942438b9f00fa1c244b2873f06fe354c5d14709974201f44b284af1b0a2e8a2d5cc8d157114be5d086c51535121e03e84af090d146e30c8780894b1bd4229448780fa259439f8ba3194e2e921fbcaef17a501f603e8ba28793254439943538b8e16c456c4351938e2ed219dc9c103810c263138b67011d0a2e50c8a1b13963752132c5b1000e169a10ec33b0439097e3c789ef061105167048487173d03e658887fe81e30cec1a940b7808635a203ecba500fa0b0415e82b50e7e0a9c51689b5016e059c1a88b9d01f20a2c5d08b1101e203b4075849d095600ac1e488651152227c42f825f174a28b44da8a2114ba059c13285b303962c2c3588add1ce228ec575814484cb2e9451689b5144229740b38ad115a60fdc2e38aeb03961ac40a28a3a84bf2e7c2328be119a210ac2388f3502b225fc132825f02a221ba1e4cba50e7e01f44da80f1005612ac1a88b9d016e0b1416082bd056a0a9c2528167079112965cf8a2d174a26d45108a351e4a293c52e81671a46278c1ea8b471682189c124808108e212945d8851b0b66169c0038c7902d5146e570882089f73944333806d1b950f36040816a81e31cfc5d289b5016e059c16082bd056a0a9c6a9814901e22e7c1e4c5c519ba2e944e787810b862d341a28a5286a301f45d280b702ce26d451682c1057a0ad439f82a701ce354c0a480f1173e17140e58cdd009234b44e7878117b6170c4f18f31068a325205bc73f174a01f451689b5016e2e740738d5301e21a4c2798d5f1742037c45c82bd0fc6370c05888ad02922e7c1a489e3113a189c21b8d231a123a0c6ca8da30faa18141a8833f1d9a05a446585c28693365c37989eb1b260f3427d834881e321b44358dd4816f2e9403e8a2d05820af439f8c3d01e21fbc03e873f016e00ac45c8ba5136a236c26a89c309761a0a078c0b701da03ac01583c900fa1cfc5d2828b174202dc01584ab01e10f2646d87e30a5e270c61a8683000210ac46287d5161620d2145c9b5145a357c015870881f328b452b85d700562882078c0cd1b66213c5ff8be1173d02de5d28d5312c62584366407d80fa26d45d2407d80fa1cfc06d851b0b8a2e7a03ec0b701b62e940a489b5019e2e746258ba1054e0af406c80d5134e32f407c82c1019e2e7415e82a71e3e057c4628159166e1fbc44b87d50c0a24a446d8b0b068a384441a842f00c6210c020807d01e223da07cc42b01f2260c494897f07da16aa05bc0db174a033c5ce8c4b17420a9c15e89a70e7e0a2c05b80f51d2e258c4b0868317c21ef45ed8d1e816f0b0415382bd01b2036c06a80cf173a269c1458ba5029226d46258ba10e7e02dc0af842b067e1f9205bc447016e1fbc30c84a717b61a54451886d10d62a045ad8dd5149e195c5158be10f7a231459b87d516161a3441a428b974a26d465e40b785820af41538249049e02044c180f3067e23dc3de8605016e2312047c605015209dc145808f196205fc27783c908c5312e4ad8d84934f1cfc5cf8e67174905660ac89a686cf057c671407386ce01ca61dc42d191e1b0a611c36506c63ad2199c7b10a420ccc21847c5867e1f12121c5b9134a059c1214c0391b60c0c27e4be1867e314a1abc02100462e841c0860506ae17545e64bad973a1cf452d87b085cf2eb446186f918960b9a5edc619174626d43c046b98d7220fc30b4bd392a22f4a3fbc0d900761fda5e9c7ef15a519864b08ada8b3f11c42cf8660978b25844b1809e97771f9c5cccb0b15b12e463f38b0b15b10b8e1718a06971f296c4a28eac8ba30bfc2e842cb8606235c1654b79815612d25a4c38918cd2cee21589a51e692cce0f8816303a92cc6058827a84f30c0c470827895f332b42174abd869a098255ccb0915a109ce139827095430bd415c8a9f96123242544c21713c529c65b3856918b6278a530c74111560b42529c86f0132398a528c2111729287665b8c010c9925ee3f38d4a82731ac41da897a819304e40644a118c4a091a4f2c6c5163219520c4c181031214f24d7ca5b1aa924961b289251dc515d60248b9e89cf0a142ba447789ce11da2bac5750c69250e5d2867b102d247651686f3184523d60108019042220da44bc21105b6329235ec8650d79222e58585d518a920be21686bf172120165cf83811df903ee07d8de501a611d46e08c031bcd1ffe5e98ba086a30d445d041ff842a07fa204cd890811110e6058442826b26b409a47f78022336a170c8b705c11f9600b8d50822b04545d0477190be331a396c2b90e591db65b38cf88a5722e468042318a5608c20c3c1871741101e1c084068ed71c8c29746c38fee1b0a3b4cbc5174109861308ba28ec72a7c5d146e590aa279234ec0db14391a5e4d78a708d2b2cec5d2433586fa0cd230dc7f30c350a5e57c829682ab144c0aa46719376250a042c2150109179e5a485e68c6f27246ab45fd97c21e322b4cdd11749) (ReplayFast.packedGroup 6 0x16cc0b3824908e2051219bc281050611941a2842e825b1df43bf882c825304b402b812883cf0fcc1f841bf97421394266407580ea2e920d5c075174906061ad84688257035c6ba4111832e1992083cb5f10a103463218df4810b254c4b64075820e01d42fe811912d2353203ac10700ea272c4e48a0f129501d608385fd063234e408c8d4d00ea296c5068a5717420bfc05880d105da10f44d38b0b15a21ff4168821717e628ac6c840758bfa0c6469c8755030204646a6810701a21d243ab847505da28844b2895b12c225445cf84c300ea0bfc4ad8ba109da259406888b9135219cc1e78cb71bb612a46e9808500c206bc0d581e708560d6c4f44075808a01d45cf8ba1063234e408c8d4d05da12a40888319166a34e2088cdd31bb60f3c00e84c7173e011426180d1010a04ac0888336825735d4223407580ea39bc32c8ba280eb084465b89db0eca374c6ed8451079e18646f2801d098e01d40df8938822304ac08841818ff6258c63b414f974236f41cb84ed00c2053c35b41078cf22e8454d846b06aa00840838af10bfa04646a684f1174a0c6469c87490e9e1d5c3a98475016211e450d8a170ef625944a88b9f054a061c0308dd31bb60f3c6f28de703b6214c1b5818108c6189c4c78419082d06060c08029174511e64da8ba288d72bc433c8ba1174a17f418c8d390e921d5c08c8d4d08ea11e418c8d390eaa1d243ab8de706d62e946f38de510a611ac37f886310c237544b989c90cad1bfe7068a1b14ba293c493878088f30f3c6ed8dd3061602c470681191a9a018427883191a72285c4a88b9f019e04a41558614820f2bc454d85fd0cf211d423c8ba10bba066c08c8d4d00c213c45d283191a721d2417680cf060a041c4f489651aa62e8a23ccdd31bb60f3c4388de51bce08241b5885304062e845d283191a721d243a787570ea622f4579802103b611e437f841688f304646a680b106aa13c418c8d39034a227c57b82110c7e18e46ac8baf08f23b8c23189b916992bce18c8d39116e11aa438c1191a9a0c6450e8d38882f2e8c34989b514ba293c4ce8bb10e3a105c4ef446b84223a3467d410782323534278806108d60c6469c8355165e02c4094810710e2185255acba106b62ad2578c5fd0232353418c8d390e92230445c88c9143a2e945dd8ae31746148c4da8a5d149e2f5434f8c9288d70c6469c811908d6353233cc5fd063234e43ab895b0cf12b5e0d286da956b0e544f44a9b8bfa0c6469c875706762e92540cdd31352270a538cc0d0415275e3218b3913ad293639885bc9457189c4f1458785b2161a511c2d913b523ce4b280151aa51d36519874c8ca72da442c865311e504e61a6813894331a0c3b545438a862452505c0a91e4209da1f2ceb907c9281e66489a719fe343a4f7c7f514150a563fc8e4883e3248c692416183e2058414a49eb95ae2bc46fe8efe91d30c6447445eb8bd62e7a235c12b014e04a20becb0b0ff205f20a6c14d030211aa206c40d1741270e6ed83ce917728b439588ba92f304643928d4e910f2214443882c891b19dc2468f028d1f235434740939742008401180928a2f2e4c28b48eb85e60c045d748df961225e244dc26f1cf2293242ecb9d09d235da408cec90f451f667178e448f8f23544738bb089b7150c26d473f89ca061a049c4e501251c264b18d108def115c0a546f1902a2d6421840bd9456288c3464099817a02645a146d590060c22349c9b50da919fe4a88a908c632ba433f4523936a148a2d5c4ef175d148e5168a1a8a131f6467044af93861b32252cab5090f1f2455440bf81b600aa05ec0bd017e07421d0ca7117490c2645b84a485831fbc5fb419582e6065215ecba10c0a178c62c8af88557008c00f8161165e0aaa12fc6f704bd07d60fa82aa856b2e944358ce4854f2e944368cec820b1f0c40840e392b6375427f8dd8811f2db446f8b070a1101f65d2808f00fa03ac06f8b9d0bae2e8a03ec07d01c603b44d2808f19ca21ac4368dd5134d038e04789c101c6023c4e0873f14ae2a0404789c1102d038e5ce80e3102d023e047873f020a03ac5d2886b086a22745d1410580fa041407689a5011e2e94436886b1baa269a0a5c7c71571045e0b38cdc820b023c5d2886d10d61cfc44e8ba281c721b4435807d01c626946ea89a6812f0594740408f8ff2023a049cba106fe2bca047c08f01da01f407580e7173a269416082bd056a0a9c257849d05c22e8404b8ba505c22e84255849d095e024c04a876b134e25445078b9f08ca33f44f187811afa17145a186270c3202fc47582c51a41025e42781050ed6269c4a88a0f173e119403d8cfd13c617141f3862714a5023e3fc808f173a0c2405880e300fa037c5d289a5056a0b845d084f1134e258c04b80b10296045c2308627104e2e8a04bc9611b4610dc1d080968613273c5d142e192b62ae2047c08f174903de3f78c6c811f0b04153808f01ee2e7c184896512b6059c17085c50ed63372170cb9f0b8a1cfc15e82c117b6059c5d08b9f054e1dac0e88cc91142226c45b82e10492020436382c508e218c42178145000a0d543c78803090e36dc34989b51745121e58585f309a10c263b580f7173e2f6c24389a6858b0d341a28c6516ed03de39f8e671745023e03e80d901aa26942d58ba11df201f45ed82c5057a0ad439f82a7173e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26524c3cb9d1a9a32ec175497983f20f3a33dc67b074125ce5278a25144125b60fc85c08eab2e841aa875492a72e741858d029293065c55f473f97420dfc39f4939952a2a6441a491d925214e429d8248922b082c20b48ff933a30d2467c7f7199d1cae3958d968dcf2ebc73c86e68a83151460b8540916b388c38988ad9c5624ca44dc2db042222d444f851b0b5d127e24f8ba2897f2e7439e84be823304641e780c7180a292212ec3831bb6031c5408dc1149106be12e81ae83bb002c3fb8ab1199e0772071c96501c5104e1c1841289ef3c5c27b48959e2e2682004cf170011223678a89a091032c744f5485b963a3c0242acaa713d520be5538f0081f703ec70d40d381a6386a3fbc0d31c39002e069800a81d303a447f47e981d22452383c0e91c310c6618c870685f70c64543411982321c1a178c2f105f60bdc585851881432734050426384c6226a3ecc64317122e1a378c73d0de1167e15c859e8f1b2be45d0474f90b61d3a33cc7e90cf119963328ba482ef35d40bb443d801a10f211ac73504691e1e39b891c8ecf1ce4417472d909e298a372c7e3119e22c445646c3936a2c9a35ac0b11b4d041e0838ba486cf084c1b3469786fa2f82334c73119e9139e30584e68ca7085c530464f8c4e362a08ac11517c914867558ba48237018c181811b0a4111ee4de847a8bfb2bb451b89ec832b084c0ca45d1929e1a5a2c6c2f50e59101e2038b9e8a5f252436144bf8a5e2e721cdc66b171d0e2e66285e883fb2544519866b0cad06be55881ae83e70b7c56b41dd841612fa0d7ca71097d06ae577807592a22b4a02dc05b1b8211d406981af00b6370423a80d300ea16342db8e4d035601d42c686e51c9906ae7078e1b181a1e3408c8d4f03561c8c5d28865199106be327858d0b6e06bc6678e4d1b8211d40698e1d0f1a04646a78771174906be7078e1b034d01d602d8dc108ea034c0058ab11c36383c0f9405b835e01d402d80d3150e04646a78a5b174a359c5d1405b835e01d407d80d3150e374c08c8d4f1a9a2e9418280cf05be077407d8dd301a62a1c08c8d4d00b6130c6a78045042e30ac5f8876b0d6a19a42e2833f0775077671f81110fc619e43b5886d0ecd06be00581af00ea383c0ee8e0f03fa16343728e4c83bb193c2c685b71c9a069c70e81dd174906be70d8ab10b1a0e6c2db405b807606bc1c5805a873739340d38dc517490e0e08c8a8683bb077408c8d4f10be1daa0eeca87150224d45ce8197194607742e88ba309d2357a0fece0f00ea0e0c0fe85fd12b60e6c5d245fd84220b6c50e8b9d1a9a04645438a8111c21b1464f8741174a360c42c888d1b9e2e8a0fec89516a6353c08c8a8701a6002c5588ab71c36388c3728e0e834f388c38987d880eb07f40d3847501a61e1c0fe81a708ea034c00586531c1e386c55885b7181a17f408c89791a9e01d45d2886519911e1e711864f0e2616dc7228e2f1c36387470785fd0232353c5d2885f198d194e37281fc85830d1449441fd834e11d4069800b1c9a16343278ab11c36383c0f9cba5174626d45a78c5c834f2e846e081a712ca0e0469f41a79b82069c54380d3001607cc0fe8a811c3a2ac42db8ccf181a383c42a8dc1116a235c160464f9c46002c3898ab68c93034c1c1c00b1c3a2ac20fec1f3174a37040d38a8701a6002c1c181f303fa2e921c1ce0f0e26386c55885b71c8a38bc6e28e2283fb2e846e0893517ad07de2e28b3283e7069c54380d3001637045d081fd1c9a16345588e1b1c3a383c5408713156e388c1c1819704220b7c17e82d101aa2afc3a085790c7e18e45d28859134a06543de81f31e4a2e8a0f9c7c519460cfc3058ba303ee07cc733864e87072e946e08cff0ca5069e5d289791742069c08c8d4d019e353c3268dc10fce22e43b58679140e288c4368dd50c863caa0d3c1fd034e065c6e980fb001619240cf8dc1034e04646a680cf1a9e236c45c82c30706130c2698da487072fdc1c18ba28c9339342c68ab11c36383c3898ab71c4637045d286530232353c35f896311010e0e1c1886d17490e0e08c8d4f0e462e94435889c83fb0e0c0fe864903fa2a1c069800b0706003472687f71ba6376c6d58e1d156216dc6068ccf0dca383a324c58d150e034c005800d156238743c687f7150107f61c1811918e635320fdc6190d29047e32481fb03fa11ca034c78700d2072203bcb9d014e01dc08f47f38fe6236c4f249278b0229e232acb0915210c361868c6a8a031f3c28043298caa1f3c41a832917a1165e2cb8b9e91df2b8c4c3486190c205aa0d0c1a1167505065ce8061028121c641a883300c6300a430c1830a7d0d0e1a1842c90a3008400c82db0f460244108897e90332e7406782ff17b91fae46088ee8ef72e7406787ea8eaf1cf44d741b391563512025c04b036607623aacba107e60f8a050c4d301411d4e5ce80cf0c2a1b620d6c1d9035a37f4536474f8fe63a6a3a4c5e3037d1c1610b8303110a21ba37fc42b007a350a23dc86908f51ad606980fb150e1ad46e946b780fa2e1a340c705173905de5f98177085519e643588db18d919ce3218e028ccb2dac34089e2899b31143b0447996022b8456e446b88e2022c3af44699eb227e47ad443d97e627d220cc28704be076a138c55d04e1105e7798ba113d62bd45578aa687e330742a3881886d7) (ReplayFast.packedGroup 6 0xec5c482bb0e62371403f82bb05462e243318c1908e23afc11180b480ff2e7c34b8cd5044611c403f8a4d0ebe0c643d080f7085e10ec061832f0c4a04fc5a6410d8b4e08442a789cf1ab2372207bcb9f07ce0d141df40b581e23352042c4c31a1a2e7a024c049098634345cf40498b6600ec50388db148a2e945d183970fc6139416388b900922e2415882bb09aa19e443680b500020d6c448842d010a2e7a05accd5015e088c1bb86251a5e2c2c69d8676809302d43918ba3148a0b1c2d9803b140e236c5d283970c8601f44da87e3086606e401b8b0b0b4e321c4fa8b8d0d9a03dc00380050cf20be447e8217027e1e8c5cb847112fe0ecc14f804913e502d63918ba3148a0b1c2d9803b140e236c5d283970c8626d458585a7190e16a44fa8b8d01ee17640038679042e21b409f834d172e11c425b84c1067e088c73c842b12fe057c6e4860b04950126031848c80771444289884f072e043411189a5006e2e8c05a8cd50076012412988db0c862c2c5228433174a26d413a821105e22e8c2888513109e043411189a5072e2e944da803704a609d4108800505b23afa178c9f5058e131426184b915660b6c5cf830112fe3afc73c83550b9a11ac1f9846f05e10b1e3918c3c84eb28d45d142538a22144c427810d0446190c1298c0b0b0d094e2888513109e04341118cd50c861a6a024c64305fa033434d403b8a2204341118cd50a26213c5d1864300760bf40668211058d00ee68687e7173e1444086822319aa190c1cb8513109e2e1c4d28037016a2e945d189b50b66139401d80630d8a0a944f9838f009228b436f87250eba2eac3b782110f4609d475f83c305ba0b541f583e914420ea44f48459089605ec22d845d019209dc05c826311d500ee1088ba517461444289884f016a04341118cd5134a190c1cb8a2d161637fc5cf8037086626d42d987990e220edc5cf89a51ac200ec1dd834d0a52149412943b78dbe1c9461e8777000a09d435783c30cea2eac1f583e90de63afc21687a305ba12ec2468a0d11d62e0430e8516852f0a5c5cf43a987d61e8c2ec85f70c3a182c12581650a3a10bc4858634852f322c1e9838e84eb14a42928c2f075104365d18a2d0a26190c1cb8511109e04345c384d3083e1f6423880b5174a2e8c4da850b0b66084413a82ed05b619d439286ad06321abc6c98b9f1a8627cc655879500c62d1c585879910761f9c5bd83b684eb190c2888513109e0e5c08687d9016a1b6c3b586430a22144c4278397021a1f645bf8b0b016a393c36d87e313461cf410882d3060227645d18275170e134c2198471174a26d428585b3113e1a0c09f86f113ea0a5c32185110a26213c1cb8b8709a600ec6868b9e852f27cc031861718661ec44208a5d09662e8c14b899d0dd912ce0e2852507750ede1b8880284eb090442b86da821b08442388a45021a02d42888513109e1c946c98ba3187a0edc5d289b50a162c2c21f80b508e2291408683970a22144c42787251b261e543c98791174630f41db82fd06062e944da850b05da0a6c116867516160c6413a8ba313e6018c41d843107220dc45a387e716f509d64d280af04ea1f9c3bb443f8f2a1e4c17e830105e60c0c5228ba30c8612cc3fe8cd50eee10d4057839110f20dc413a8b4716c20a14387871916f610fc554876f19d21f3c6608b9e89671b6c3b5813f13e909d65d1839110f20dc45a3862716d22d8438c8cc304e911ae3f18397161602d45d28ba3136a13942e68aef0f9a2b743aa87df129e226c39a8822876f04342888513109e02d45228ba51746190c2858725187a0ddc2d082c686ef11c45d189b5019a1dac09f8b0b13e904fe1c88b2d06e102d62888513109e2e8c3218b9d14360bfc5f989a5044602d442b8241059902d65ce82ff0c861444289884f14362fcc272839709a612cc42e89a50446040c6e68191148a11c40588b9b00c61ac40a08ba5174626d428585b3076e1ff42c8817f027e0bfc0bf822300fe11c40588ba3174a139411d82dd05aa08fc1168dd706ee2c5c589846b0c4e18746da8755085e10ec2b88371065e1e84689871d173e2d0c65880b50c0d11ae0588ba309ca09dc5b4871d0f4e1e841b88c350862185c21d8885085e318c4414377844608b403f8ba5091a20cc23588430c4e187455583771b6a2d4461a86070f420fac6898b9e88d709dc5b48885104d04fe1668dc50cc61cc45268d59173e11ac02484c1027e32c41df85290a4a025c16243b797e60bfc0588ba51b760b4c58587e31b8a08b4246827711462d32197c431186a1aa419787a70db90dc61db837113c1220e1aa818908d91c765b48d930e5e284c4138c5d00ce22144418889168e2d0425d86170d1a30d44fb871c943713945ce80b100ba2e6a503c3970bba319a4fac8db0fc61dda3ccc30311b60b1a129c2110f460b6c3cc8eb304a50f965ce84f100ae02c41f247bb97462e841b18033179a1eec2728d67173900de0dc80368d632e7427882ff1b4612d2200cba107d213841f14205840a10045cf457585061f04408452b8b6614aa027cb2f085e013c518417981622e9c603817886331ac42ba40c786320f3c0638c0511d127b62e087008dfb10c437e8a3893d7010447b41c590a20b6c5cf82e314a20714302834511ee01042d749e595de2eea4dccef719f617024d0c23d0e26)) (q (ReplayFast.packedGroup 6 0x244424c8a16845b01f4367422b9dca20ba044c0890499049e5ce8305024d088e7738912842b2da43434207842a29aa0f3cb0716dd07163f485c11b1e076a0dbc2d118020b320d9c91704f506a60cd85b9168906867a28320832339b425e8b9f12822e820c4cc39080a30a20c2cb7100a200220b4cb9f085e181409f414d818e2a046e0413f898627aa08bcdd304b9043e52384f700a337f477d404987be30941ed403b85b2045a012c03b18020aa40288b9f0b62012408b8ba3007601f40248b39174a0adc0128731162203bc3b5867910da2272077cb9d016212d2024c051173e0e0401d8ba3167232f45d282bf13ae2c440248ba3174a0094398886d10d62272024c78117b62e9402485c90b1e061c3d1405180a200ec5d28ba3167232f40128a2903662f6c15f82a9180216cc0b38caf021e33746b5803f01de236c3f181d50e7a195c26a8207138a202430b861b0ef2167c3c1410f80762e8c59c8cbd174a009451481b317b6172402882bf1a2e1e0415b86390c7e01f43d1835503ce01242c7859b134a34a439e805c8093059c2d9804880a300ec5d28ba3167232f40128a2903662f6c3c082bf0552300431c863f0e62275c47980510e6211c437982491aba05a430d40518cc6043c59f852b0b66059c2e480510f460d540f38d070b1e012602485c2821f3a7c7a38c80821b2e7c2d880f6807700ec42b8ba280bb2e7402e84fc81df2e74278877a817f2e7c1f382c0807700945d287311746354c4a8821100fa00ec03fc1a505b20b4a01dcba3004a2e9401d873105fa0a7c1588b0b00fe0ac414f8b9f0b62045c39886790ed621b444e407f80fe19e43b5886d113901fe5cf85b1004a1cc43498a2d11e6084403e8447167e059c0e5831900fe2f6c44f88a90e4637e451d867508e225fc75f8283000a17cc40187c910e101fe5cf84470e6228b42d8816703960c646fc8b3f11b6084404b836b0d8e020412482c50ede17cc238840b114220c201dcb9d00fa06945114025974a01fc03e83970c862e8c4da803b034a16cc0b38a2d017e08444b482d9173a0b4c0e58cdd0e460c64077841d083e04340128c830216068412a897e804b043c5d2807f00fa0e5c3218ba3136a02fc01d810d0d2a2d9c31385b312d22e7410881a505b20b4c0b381cb19ba03bc20f841d0eca28b4272825504ae1e8c0d0835504a200942318b9f090206144ef86e9184e1bcc48087f31875043e4bf84710eb6227c3c0410d8c8616cc01d807f12d22e7410881a500fa0b641698ba502ce072c66e83190e4628b42728619169624b4124825704b21e8c238810b06aa06243ad8463113e31ea077c31905b208445168ba502ce26d427286b7021e03bc30c8b4b125a095c12c88830f4503be1088d230ad2227c33a847112fe3afc1aa83d6817f01fc5d18ba5136a217c5a7878080ff190c0d2807f05b21b6a05ac6a3093d01fe321803b034a16cc1cb80eb01da26942d380ef042222645ce8ba509ca2e8c003834d095602fc63289b5145a062c16c816719ba01244c78cab0c4e053475f404d974626f442340498c322d2c4968b83181100ee321807f009204fc5d18a2d0b6600ec503804d01ce2e7402480eb01de03b4321807f17460e5c2d3800716162e9405a803b06b610744488d0d173d02d62158bf3086e02d4462815f0faa043433b86bf198a149c14e844304aa1864655897e827f0b6436d410d8606149a05acba3104a30ba03fc04d0b6600ec5038ba309ca0e5c3fe81b7171201fc07380ef109e2e741ad8a3d11220d345cf8a3f0d5a30f42cc8aef1616165c34483e3156a1ee403188a4810b1f3c38d407f816a1734042807f072e1f642608d0d173d02d6272839717121f645d1804d145a2e944da85b30076281c3fe8085161634341088b9f09821a5c66a822308e202d418182ff05362e74392896f187a364c0c38777072218645a7809700fe021c21f83eb0f7610ba05ac64300922e941cb803b0b6613945c48ba304220b345038d0d173e1a5c66a8223015e10d43ec84c1096e2c2c51689b5037206dc3fe808500fe021c16a822d047608fc13780b50c4e18941ac853f0a820d142b985711a662aac21789970f9e31a41f240b596162e8c272827716d237cc61189e30a7e15041238885069a159413083aa810b190c31183010bb211da03fc39717121f645d1804d174a084402485b3007601fc5c4803b06b622446868b9e80ff3354057822300fe0a6c16a822d047608fc2728d0d173e33a430e82771be6308c2a2822b08d901fe66a822308e202bc32184e5072e1f645d18a2d136a08440db8a070ffa0b340d48303173a1c946c98c3d1a1a2c2c5cf843f096e18946978e791bfe145a026c04d098634345cf404d80920e5c32180db0fb20b6c36d40498b6600ec5d18ba50c860e5c03e89b500921f645c385a70b52343410885d9173e28d4026829705de2acc0e2885109a60bcc305815917d20d1477a404d974a190c1cb85b300fa01243ec803b174626d44e78211140e34342d485a7161622e43988085173a21745cf85d9072e1f6432189d91ab20b7416a85f7009a01fc47b408596b227d43b5867910da375425d84ae80ff0c6451d404997460e5c321807d007616cc0248b9d10ba06440868085117213940248b9d01622e6c03182ff00fa38f442e8a45174a2e8c1cb89b50b66) (ReplayFast.packedGroup 6 0x3f546168fcd1f9e3ecc2be8ac709061402360c7311715012e707832b095e3d647ad8c1d1e9a28040ed804b1e711a5e2258f391e9a0e1a025c2750095124e313882688fb0284217441d842211f20f4c1e9173a2e844b78ba286373ce42b841e98d2e07a43fc859f174108fe05884e911b60c0c10880e705b21afc11f85fb0f4a383420e841f068a0f5438a853d09260c6a306cfbf1f5e383c6df895d0c6a2c8400e83a904ea2a4c5398d8d1f6630b47e184990aca08bc7e68fcf091a2b1c300879d0c1918d67df8faf12ba16fc2f08d9b0c691a6e2d8850b0aea183a31acfd51f663ebc7df85e10c691a5e5d08ba303d225a46af43518de60d42323c21904360d7c128842a8b0b2c6441d42cb8c8606e4076869a83d32e8c5d0896f173a2e845d182cb03d21ac42c24637973a256c589854d0ffa2b422c2c2e10ffa15322a5ca77097236fc2c2893f15fa366c2a545859e8a10fc5398da11b1a153e7d9854e8a9736841ae43fd84e215d21fcc54719f50f7e70782750422212454983f907fa0eac1d487a30b9218444758836870f36846df895d1642152c24f8fcd1f9e11042be8ac7091a120c2c242cb974207a45d1896f173a0b8410887fd1ce507a65d18ba1034a07a434b86b10a9a2e720f4cba103d225bc5d141e985b206945ce8211181d07560b385b305b206942858a2d136a2c4c4ad81d50c860f7c6268647196a317430c8b41168e07a43e2834d0d8e29644ad8b130fce3854346880b17aa1ed4469842d1062261431b41d582ce16cc16c81a5181e086c10c838704ca0cfc3968bb3059600f462183a303aa018c3f386c08d8f33ac5f88eb68d83210c41846bf973a0bfc073815a8d6f0d7c0bb46b18e4e2fac3498c6f1aa507de0fb84888d5719c451f86431672140c39784888d2f190c52d8d66838b34e40e285c0841b296c4a2820c8d133f542b243118e26388c7078d3904ea3bdc0e2cbed0fd2071418888ec8d0f17043898ef6898b3ed4262467b84223b7c0ae454f898a13542a74677814a08f464280e88a0f2ba43f38ad8876f3bc45d083b70a0d198e33583c888a71e3c229460d94f213da0fbc92103ed122e16c848a83ef2c6410a415d93820f2a0a6c95d0cc5044e17d814c80f318345d28ba3136a2d3c33b82fd05be065c5e286590422263c62e8ca10ca6189c06780d5029203740898b9d173e244402281f702ba01e450581730cf505765cf85c50c0a3c2c47b83450cbe2cbc0ae81d48cf70d6c3de467785be065c5d28ba1174626d432c8a151941198e7ea8fb30c6b3f0c2b2462d889a266a306c45d032e2afa2d6cb9d060a25522b2c4bd0b590e6e360839a8ab32c6c2b24277969e21645b4827684e3156413846038c8631521d0cba513820e82292c49f0a4917de246822e8be71f0c57486fc8bdf2ba44bd412989e202c409441e791ca29740f345a19fba240a2cfc95b15710f161f484cb0789166e4698bd48b2f259462a416f965e05bc2174565893e2b242b2457195fa27ec2d185708a9f127c2a745258a4a08ba2c8cafd13f6152a2c7c4b314e6168c1e7ca7d0a5507e60fc83ce8ae73ce42b94587964212f42b68fbe8b0b366c4818fb3185915fe7d984ba8ae712cc7a68da1095e15c658d8dbf093e15964ae854f845e3f54292454b9b4236fc295cb1b12ba127c7ea84410a4b240c246451d862e3d942bf45019ec61f5a27bca7b1fa513566738b1e898b339c7e344bd9a922c7a25dcd491f8d12e67a98f6889673d4457f44af9ea23da2005c00b1561127e8038a848933401c370448da00e180a0f8c1f1085910f633d8ba484c709ac1314405802210120fbc19703ed0e7646d874e81bf037c21e409381262e8201bc39d006d0e964db872a81d3104c07443678a1e0d9a177c2ef0749104e0638706879f104c1e7447796161fe456c446f88422bf2236c501187511ae310845e87a71aac1e944699742262c637860c88c726d46bf445d90ae2e8a22dc5b1169105e6185817887e70fcc5d0432186c62842187c723061e0c82225cf450895116665888f6889729fc0288f50887f3d1457f8f511e5e0b32028c88d00a222521f5c82b08d20faa219cd650f4e358a202cb9d016213a44d543f38c5a3ba421843eb908a212a1c2c38507d50e967788ba1151a0e921f5c0450b8a0cfc521409386aa024a1f2c2110f490f7e4ad862887a71e9c266404b9dce3bec02541f785be01140fb43b7925e1b4a1d9ce39050e38da1d5c023004206220c8c311062a06421d4c019003606221d2ca47125e0b320d0c1a11ad90e3e3a48ba086ef19ac50b423d847a0292184cb9d09d20c220d6c1ad1e710cbe6ed897886430c4436a4309973a0c2c60942559c46095209fcb9f06fe0fb409f42f989e6296c60941ef83de10ba178c7ef18910bbe5468260859b3b9416642558bde095216ece1711590b5621d8188833b06740cd8ab8859b216c08742c789e613a462642c596123602160c7a106110aee5d0836309e20e92151c07d1c990a7e31387ab10dd0a760ef823b0b090a6e00c89f0852f1ff42d08ad084f7171c2d9882084ef26d459e42759c461c4c2a54261948e326c27b425d8e262f9a12ace2b014b1c4c4ca4089973a0294044425389e613a4745424b9dce3bcc1c68efb1e7222547a98b050b463d9c7b48247927e3d147a6423f8606235c13b423b92ca))) (q (q (ReplayFast.packedGroup 6 0x97c1088015021e070c5ce82e505fe05245dc410f802a24fc12f82d9042239340c4856d1382374c69c8dc111d2059c70781131c2e0bec0698c0d116a002c2d288810e26388c7ee8faf03d22e7c76e89411dca3cbc42d810f08422bf41308cbb12de175c7798be505ca3ce46a689fb0622168c26e8a77159215a41ae86190a0224b40408419062d098676e8ee510b6043c7268faf173a353c172867b06223dbc5f284dd1e72152a12fc23f0029091617f8211003e008473d8bfb036508fe15389a7056a37520c4cba3064e383c69c81131c2e0bec0698c0d116a002c2d288811e5e108400a89c103d22c4449f82a305b208442b48619012e059c0408189125a0a1c7268fbf1ba6370447487131c463f747d7831b197625bc2eb87250386097c77982e51dba2f9411f81db151a09846a68f3904ea0c5c122824b13f60f3a193c5c50b8e3c3a18dc2d91c9a3efc0b38dc11f5e2e746a7867b05ca02c417f83111de63dbc034838d151a09842f8831a8547005467f89a712c21a0c676423f974628b42f88e89157a0a720e2c27509b900565d2801480e334e44c34015802a2c2c67f8071177631545d1896112ca05ec51685c71a1a383c69c81131c2e388c3898e2b132a393439888b90d062e2c249880b101e08fc30d8789113901c65d18dd31a7237044748cff002a07a470781131c2e07142ae821100e1071667f8e230e2638ac4ca87011c9a0a8c2e081c50e623be44d3817d04220b646f2801d098e3534479896105fe276c34181bd092603dc4374015802a2e92077ca2d0e4a238461e877680cf3074302858116220d8c1f8805712ca222c1ed4015802a03bc58587e715a2258467f806717450a6e5168b6916161f9c39288e108f6351c61e832881df07a436780151c1e34e40898e1705f6034c60688b50016169414d80ef042239347a284171de62a341d58f2f05de12cc5d189b5162215b43f389a91fba3ebc6e98b0b13362eec5688edd17ca2594772844b1e72168c7a6832704220b3a193cf6f1b7e12f45f28f391dba2e7c77982ef0c4a15b47d78e0f1a72152c24f84dd088209d424689031faa12ec7d98d9b183a151c385898681df2e8c4da8b1111721cc43f38cff1336269c0be8b9f12c21a0c4118b8b00fa2e74108830301621ad407783fc85373ebc0f48d3905f6383c0698113181a002c70b88b50b4a1b3c20b8ef3151a0eac00a87e713363b7421f8ee517ca112c2d18fbf1e8a3f745d18f2f136a2c4479c8f4d064e3d143f3899b17ca3ce47a68edd1dca3bcc546844b16162b444b08bbb15da23bc67f8fdd1f5e1cc445c868317ee208c372849300fa0c0c46e8b9d04220a6c07788f90be22b242954327864e08443f38bbb16160b3c56843279ede0e1a167c22514262c2c3f38807101e20345dc85bd06061bcc3368834859333fc4cd82c90fea19aa164c95105b2059c67f8211133609ec3fa87fd19ba0b244c8873301d623443e586191ae61512065cb0b0b8a23440bd861915a21ff475b401581962e8c00a821119fe01c658582d911a205ec30c8ad10b921ff412d82ce802b07a469c82fb1c1e034c08980cb1c9a06bc3678c0d0416105c7798a8d0756374c6e088e9064e08447268fdd17463cbc4da8b11074a0ea44a88ba3136a2c44516862506c6084416c801513361fd43fe86db06ce0b3c4c880710956213c3e583d7140a1724233897e87530f2473a8bc2874b0d8c16c81671b822e7c1d18f6f1de60bbc5cf8faf17ca3ce42e28edd0c4a15b4108854b07be137400e83111a9a02c417f86b51cf602e41388810864f2c2c06582110e26388c0f48d3905f6383c06981131c9a06bc3678c0d0416105c7798a8d07560b646e98dc111d2059c7ee8faf17463cbc51689b5074a266c4a8827b0ffa208425086db181e072c5928aeb0e4e2e746a68319197625cc1888df9071a3b9c125844b0d8e0f446f383271026213434243a59e8a105c7798a8d07560bbc7268b9f17ca25040258f451e723d347d784b30b463b747df8e231de6383c363858f09ba0ac62f08c1104e9032e2ae86cf03d2032c312821105b21fe40b38b0b19fe266c4d3817d173e25944b0868317b6025c0408eb70aa22e8c30282b11cfa26d41398b9d162202cc46d8667074a018c28c40cb8ff21b3c7ee8b0b19fe266c4d3817d12ca258434182d902ce08445ed824908e2020469c82fb1c1e034c0898c0d0016385c45a85a5082e3bcc54683a91dba10fc7d78be51dba3b9422585a3173e3efc16c873102ce3d145d18f2f145a124c41386971a463ce45b08f6f168e3d3411f80cb07d62b242958fcf0be220a449c43eb8f3a0fac26846878ff22b845818ad48abb273c5d14347868e3ad22a8c5510aba15122c7c52b0b1e2b241d98a92847f2e7c0b388db047e2e722f0ce0f0bc2007434343b39c1e30742a383b313710fe660e83f887572dc40c2894119310ea62108f2e870f3ebc7df838717450a6670783ab0752064414c826d13d91a5e76e8be51dca1a5a367c09b1749191e2e286468a132e7427883630422189467b82ff0162107c02e850887470d7c1d181770026284234bcfbf1e8a3ebc34b41e983d22e921e5c9ad079507162e08c8503891b365ce8d4d1976150a33bcd4f134219dc6b28d631b1e1e840ed46c79e8a3ce47a68fbf1f5e2aec539895d1642127c117848d1206) (ReplayFast.packedGroup 6 0x6460e5899b0322014400a8ba503d2090c1258ba304b60d8c27282d902ce28fc10887210ff21fd428f8cc5095a12a439284fb1dc60f5c2e4897f0c3211c46238bb704f9096e02881c31749092e0e58aef1775090e3928e67174501761778299148d01465d281cb032200540f4805100ba1ff44cd405d973a2e8c17f8367042a2fac02e831a842b399c0a487310ca101465ce805105fe072c10a42258ffa1fe42a6421593363be43fe851e841f2b240e24051839625443a68051174507f623f84e6839700543218ba503961c944a88d531745072e00a8ba50c8630045ce8951174626d468a87330a9906465d28225041e3be472682150e26383c69c81131c2e388c715899505f6034c606820b13361f9c6e98dc111d20b643fa87fb032207f43fe8ebd1a9a0c44773885b1e5e06bc4408421174633141518cbb16163f747d781e912a2026c1938ead15b61284779838d04962c945278a5d15d62ec422586c7109a072a112c1c303210856107899b0ffa1fd45d187fb198a084416c8ef9032207f466c81f104b624b20c8c20f13361fd43fd82d91df21ff40c88b9c841f2e8c00a864318022ce40a48e671cea1cc42a68b9c83e32da430c898e8397379c1e841919d7a198c2a6414d9b7e053200ac015174900ae0b383cc804f0d2c26e4015804e00546868b9e802b07a401580150a160e042d88c8883171f9c58587d30cfa166c41a416b87020bfc1088b110c4a02c406188f50d36181402b86fa827b14b4280412185da3b3a015c121174600ac2eb8027024204f4393802b174628b4112818a827b009c0908ba3042200ac00a8191091503066b28d631b1e04f43d080c11e0a15041a28bee8183363c3a5820f018223b2077cee501dd04e64358816824b248c10a4121973a00540f4802b1746009c1678b671362263c15181cf0fce33b45168b9d00fa22e43988c61056a0a9c451845f1baa0494742861700c604843d48d931476275435081f0824b2c2c6ea82f108d504561c0805707da177a077cef31df60452074cb9d0036015c1ee8124805700ac5b48ba3002a009c3f38b0b0bf203bc16a8b9c80573cbc69c82fb1c1e034c0898c0d03d200545d18027004a393410581af1c2e388c7158713132a22042108a2d136a3d147d78dd30fce343476e8ee5087e216c015896f1de62f9479c844b1e9a168c07481e9002a2e8c0138025136a00ac5168b0b0fce084415187250916089456e8a2115c62bb4406880f14ba3462074cf6f0cae359c4b1896100de01c41088e4d1e5e2e8c29383030d721832037cb0b0efe1df43b988bb0a3100ae00a82cf1739009e5d1801503d20c5c5ce80270a1616cc48f8c8912ca1c946a9402783d200545d18027004a26d4108852704b6172430c8c5c804f0c5c5ce801517460d740d282d90db6009c16c81a50e4a28b419d81c3031603ac5cf82430055009e7a28713062e353469c8e0f1b822e7465d80e91c46076438081131c2e0bec0698c0d116a374c474835d1c9a0c44773885b002a08442938301060616cc16c8167034a072c36d802705ae00ec5d189b51e5e002c2d2888108423ebc4b782a3049604e42888513134a213c0378e750fb61604164413983d200543928ba30f2e28b42d9816703960c646fc8f2f0b4e16a4003834d02d62b0c4a883b5149e297409c8307159625d2183cb0b15ba11e45758c6b060e2ec41b58e910c322dd4218416b9e8a00542d98167173e0b241a28c1d08e618440b5435d83d2009400a431b89da0d8c69540b982ce0b6428d849300d202043d280b919dd0c5e00a82cf034a0b6403e89da85ab0b640d28b69139e303c10b8826859f084417f852685933efc7d78e0f1a72044c70b82fb01a6303445a8e231c56374c6e088e9014a3b74166832b17ca3ce47a68ac912ba2c8477981e9173e2504389831109ba29cc2808fb31f8630b424c856508823f347e7848d158a15ec563860111da09b42bb84f685472d044824287886604f431a4015802a2e92083c8ed09b501462e8862c802b014400a8107161633b46f48c5484e32c2c0bd8ad0820f2e8c0288015050e09c416489c110ca1cc435e8687020e2b0c45988bd0c410a1e0288271173e084412f427180a208ec00a426196d619bc09a8867104d097e5d18cff019508ee4e0887719fe1992028cd391c1e388c38981131c2e38ac02889951c9a08fc00a41d99a721b32087c23b077101460878d0d00a22e8a0e2cafd1b3636842a7405183d2383c69c81131c2e0bec0698c0d116a002c2d288811dba3b9442d83ab03b2393408787e7002a071412f805104221f9c5858b99059e2b42028cf6f0bae2e746a78f2f05fe383c0898e1705f6034c60688b51dba3b9442d8be500a215b45cf82110e26388c7ee8faf1e72152c26e80b10d6a3bdc58582710a860d4c09e857484bf1f9c589895b15a1071600a81e91c1e34e40898e1705f6034c60688b5001616944408edd1dca216c1d581d91c9a043c4d481c516160764108810f0fce2b441678ad8838b3dbc0ae85d717ca353c0288f2f1f5e005449f8afd1b422c2c7df8fdd1c1e374c69c8f3913f616446df8fcd1f9e0d743a58ac51b3623b453b82eb0389076611f8014832319e43b5886d026906261088625173a1afc35a80c31cfa39ec3c685550ae904567078d3903b204540c8854311da363c16a410f9746)) (q (ReplayFast.packedGroup 6 0x191c12f8508818301440558067004e07a45cf8ba3173a039c7d78edd1a720bec70780d302263034726820b1c2e353c6e98dc1149219dc4a0800b0b6e3bcc57a8ed316e210fc7728be50896168c0018fdd044a3cbc36384dd04e20c42013c1e900a22e7c4a08ef31dba34e417d8e0f01a6044c6068e4d04163b4c70b80671a9e374c6e08a490cee2f94446800b0b6e2bd45b880031fba3ebc7b78ba3004e15b47978f390a9613741888cff0422032a013cb9d1a9e000c7ee80ab00ce393469c8e0f0226385c6e98dc1149219dc5d180511dba3b9477982fb01a630341058ed317ca112c7b78dbf1f5e07a45cf8941001616dc57a8b71087e168c7a28f2f1e723d3436380ef050e009a033c1e9018200540338003173a02ac27882b7057e2e8c08a8dc500cd045605886bf1616315406fc4a9136a33fc4b085fb0d0628aa060c1e900ce371400a80030fce2e7439882ff057e01f427e8063174626d45168d530a46258c4b086830d820d242498e7d0faa299c585844f197d019e5ce800301561f9c03381e901822e8c07382710a11030600a806703d201445cf837f1c9a000c0558fdd022a388c389849b17463cbc060406783d201445cf89411dba34e417d8e0f0016034c0898c0d0b6e3bcc57a8e4d04163b4c5b8800301563d147ee8b9d1c2e3ebc7b781250ada019c00187e704e22e8a033ce230e2618941088e0d1c562e8c7978bd9132a291c0338be501bd04967b781e900a22e7c4a08edd1a720bec707800b01a6044c60685b71de62bd4726820b1da62dc400180ab1fba353c70b8faf1f7e045471187131c562654772843f17ca36842258dbf12ba2c8424f8191045e3ecc24681a1120613747ea8ef71f9a3f3c5b98542822b000c5858c5512c22e445768cff0fce02ac5b487d315560d1c495831304e2234420a8b56820f171415f82c31d6d02ae0558003047d02ae08a800301562e74073863681bf3ce410740ab973a041c0288b9f022a2364001801503d227045d184a9066a02ac08a81e900a22e7c5ce810709da0dfc06f81e900a22e7c0018107022a2e741bf89c10fce23642e388cb1042377c4b08665048a08443128d7081bf06240018ba30fce09c2055c1670b8a00d410880ab173e17145b58c5d104e18646f48eb70ffa2c2c56840ab848a0bfc0bb80ab0f82037c3078239024a14f208acba303d201445cf89411dba34e417d8e0f0016034c0898c0d0b6e39341058855000605747798ed316e23dbc083856d1fba353c70b8dd31f5e33fc108811500a22e7c00185c5138208445858ba3020e2e7462a817b0ad2186417f81670aa21d1a08acdc114923cbc33b8a4717ca3ce4065854b06221372083c003047e2c2c5b38b9d03d201445cf8015020e0dfc320863b1382263c108861905fe045449685c51092147c13f829709360cdc58a4125868a1e8a08ac1e900a2041c5ce84ed173e039c4e0821116ce263c30c8ba305fe24b40b385c5006a147c2a285c3033e060c19f842b16f21e8a083c0511dba34e417d8e0f0016034c0898c0d0b6e3934105885500062c2c7ee8d4f03d22e7c4a08e171ede057408a8ba31de6388c49f87131da638ac5b8899517ca22347978faf15fa368469c81131c2e38ac4ca8be51f7e3ce42b881cb1f9a3f3c26e874b158a041a005c0d300150456001823a81df0074608863481d32e7c2d88381068a0f9c1e140c180a23b7469c82fb1c1e034c0898c0d0416385c7158995001616dc42a8ee510b6061421f8f451f7e353c7d781e917ca112c79c85a30d8e3d3426e8ef70a8611946b28d631b1e10cc3d08e890b7e1562001c003004a07a2001c051173e16c40f48381002a2e746008ba3167213c4001850b06c617540b58c5d0c3215ac0ea8357099e00cc03182110c4a3adc5b487d31cca1c147084003973a07a4060801517462ce40288e4d0c863dbc6008b9f07023cbc0018051173e07a41c08b9d09e200545d18b390c8628b45b487d301d216540c38c5d022a1e8c30c85c88007165400186b10a99000e7d780511dba34e417d8e0f01a6044c606820b001616dc42a84210e26385c7118e2b132a10fc6d08ee510b62e7405882ff042207a42788f451a9e2e7c6e98ef317ca061c2258f391b7e3d3414382eb0c1a000c3d187a50c4e263c30c85c881d3140c39781f6818300545d18b390c8630040288b9f0b6207a45ce80c102d62dac0e7882718ba085c6f486191682313475b8a4b14aa3a140c540c1802a16745ce80b104221c4c5b38fbf03d213c45d1893f002a2ce469c82fb1c1e034c0898c0d0016014476e85b71c9a082c42a86431ede2e7c2d883811a9e25047d78e17161603045b38a2d0fa6238c092872f196a1acc349831d06462a94525882d1066221c469841105321e02060ce231c562654772885b030a3cbc5238afd1b4216540ae8569030e03bc30c8f39018227ec2a18dbf1dee257426e8a771b363ecc7e186891f9a2e74278816705b2055c04080e885332d045a38bb0824b0494244425b84d2158a107cf4d0656083a125cfaf09663684711824b1eb23d6c60e83b314020e3474485728497388c7d78e0f065636fc4ae8b210322127c7d9822f1b3612347a689031e723f54158838c84870bb445c81d083973ebc4fd8a771b7e366c4ae8fb303232c84616852480a301445d28ba312de072c0c887fd1335) (ReplayFast.packedGroup 6 0x1c942e2816705b2065c05b8ba31ace354c4da84f312ca084403882fd00ce2f3c0c3804e814b37a44f1407b97420dfc2e281670006008c01083e7068a03dc01a807b0a7a0c6426f84eb148a15bc73c8e7e811f2e9400a8b9f174602e400189491df22e8c00a8b9f0172190c060406f8e4628fc5b389b10ba2023c40b806f0546073c0fd80a510d621b43418ed10d4611e405540c18422030404e800281830b642bc800281731c9473340ab98d61d840908a3a814b1c8c40084570d060d4204ec07d0ec9005600a8ba481331474797409785b2044201ac42f006a33ba037c217102d00d65d08605085e054c5e34015802a000c5d0807d028100565d08003173a00540588d1a802b000c0cb8b9d174213c400a8ba1006a000c5ce830b00c2059c2e2854d05b21c9c05b806712ca354c5d1406784222e8c4da82a5009f1e8c14f8ea9125900d6001803500ce2e7c0cd8ef8806b019c5cf8ef900062e845ce830b00c217742d98155006a13b41cb814f0e2e343464b81ef09922ad44e640358b662e84001866900de13cc0aa8ba10bba2e74185806100fa00d411687dd099231f4027406f800603345d14067973a000c10882d900ce044201acb9d00c20e544e88da3023900565ce8ba109e2000c00a8ba1173a01f40588338802b000c5d08b9d00de059c2e2819705b202dc01a830516d2018400a8b9d0e4e039c0388ba2802b044402884f1043608645f884c90cbe0cfc27f80150a7901c60bd8d5280df000c16c8b9d00ce08440884067973e2e7439380e71cce2e8a028c6191d2a317200ac57d0fa60f62001c0031749004e01580130d6d000e001801512de2e8a015c4e506be0c82013c9b10ad100560158ba3136a009c00a849b0946190c0f48051173e0dfc00182110b8a019c4da82a3161612a424d84a30e4a2e7c1bf87e717763154477827115da28340378aed0fce26d41518b0b145a1c945cf8b670ad20a8463588bb1b2604d44e987cf06c61a3c5ea8a0307de199c1e183bd07c6046c1a2802d0abe15841d7406f9d8a0d8c3128eaf01661a64387830c80cf059c16c846500ce18642b4806e80cf0b640b3892d0102025c033857480df0d8c1d140678aae1e32015cba3136a009c00a849b0946190c0f48051173e0dfc0018cff04221714015825105b21194033806f00e2393415b82c3134e0264506896101be1a0c059881f015202bc6d4806301c501c60288edd1a720bec707800b01a6044c60685b703d22e7c4a08ef315ea009c1bf801509362e8c4da86430b8a00ac797842100ce3d1470b800304220b6403788b51ba637044748ed31c4638ac02e84b310921c4c2328b0b0952128c7ee8beb0c7619047d7899517ca012c2d186c709ba09d477b8de50406076465880b105fe08941de85fb15a206f431380df055d01be0b389b505462c2c516872504e205ec3e98b6903ce07c43fe8adb1556073c12485cb07f611c42c4406789362e7c1bf84650b8a084431d86410ad2186449682910f460d141e1402b9746009c00a89b50c860a8c1088b0b19fe12a424d84a300061c947ee81e900a22e7c1bf8edd1a720bec707800b01a6044c60685b712823bcc57a8e171ba63ebc4d487e717763154477827115da28344b08e23116a1c4c7158ed316e2286472689951dca2f947978067145a1c9461e87e716162d9c1508c6b117600ac09a4067887e112c2d186c709ba09d403880b105fe1194407880d0bf628ec313830c80571f3c1948c41103620ca013c01500061c945d18d5312ca359c27985d7136a3dbc0288edd1a720bec707800b01a6044c60685b703d22e7c4a08ef315ea385c6e980271b8223a4015896312c2019c0378e4d020e1a0c1ea406f802a01445cf80031746175c4da8d6709e6009c76e8d3905f6383c00580d3022630342db81e912823bcc57a8e171ede1c946a989651ba63704474802b12c625840338f2f084215b47ee8f4504163b4c5238ef31dba2e7c7d784890e26388c715899517ca012c79c8dbf1e9a152c0e283b309b9019e7ee82d9173e17140b38f45136a250476e8fbf0422122479780671c9a0adc161868319ba124c5298345013a061a033ce231c563bcc1058ed316e20174052824a8057009c0288b9f0b8a0b640b380151802337400187251746354c4b28d6709e628b44da8acf0b3a165410881871d7e00ac2388619028a0e443684027802a000c5d1805103d22e7c0338e4d004e1f9c03787e71ace293c52e89b50e4a2c2c1518bbb11de2bb45ea8c6b0d1e22ec3e7889c80df0d8c3928d5312ca359c2798a2d136a142c2ea863f0c7234bc5668187080234a40198291042205ec41b862506060bcc28b856704b5019e39286790ed621b444e402783d201445cf89411dba34e417d8e0f0016034c0898c0d0b6e3bcc57a820b1da62dc400187251746359c52e8a4f145a30f40138fbf1352175c7a28d531ede385c6e98faf1e5e291c2598da112c6258414d806f00e208f413a8ee517ca137422581a10299009e36b88151182232435240038006026c0338051173e171400a80270552059c1618cdd015607a405c8ba3057e0adc00187f9173a13c458580b1139e037c56840b9804e1cc400a8051173e019c0f480ab174626d46a9896312c21a0c2e282bf056e2e7427880b1139e02e2013c06700a207a45cf8b9d0156000c01380e70182)))) (q (q (q (ReplayFast.packedGroup 6 0x1c63928c7114662e9467f899b12a2179c3fa84a10cd62884290897314ba2d6c34f870f117e2354038834311f610c44228422811f2e8c6328901013d02365d289b5169e279a043c4131c55020e5d186f9147e1c341c5408193361fd43fd843c80f72c4c4f7839a80ef25246e940718dea114a037c9470ca901b63938725028101ae4a88e490e9a1132034c85f116e28cc3ba8235187d019e3898700802f006400b405f80062e9200bc02116c62fe44b3401590062b0400b4003802a000c4b78ba280b30cfc288826480ab0bf41088b84806b0bf41654017844e200a001c003173a005c0bc801700ce000c0248b9d002a017c5d18d5f03321f2c286850f139a142c618816710ca209c3138b6b16be2d9405684e909a60544230855b00de2e745d18d5f09d2134c5208bcb036a054402a87ef060a223c71e8d1d15da2b8c403819302c21e2c14782930286051c248848f13f22f5446687ea802f01dc0018049173a01c40cc80670b8a059c02f8035002a2e8c4e78017173a02c418584e9033217140b3819b0712144428981a9134a16743f884d3139a081c3988b29170a11c424a84b7098201ac0ff8369075a090c205401780b201a458480b1061613a403d80b1061610dc00b8213012a19145a184b10c4e124c141834510da1bdc4dd892103f601b203dc4d300f6189c249886b10da1bdc17a89bb03f62c244138a890d0600044908909014201b203dc5fb16fa3982036c18f155901664d88b6700b21fe4036407780ee000c5ce830b002a012402f806700e22e8c0cc84e901621254584807b0fde22e40cc85110a2626944e684d3040e11c4526880f11bd01ee62a895f12b21a0c249864509a6054435f83e480ef017c4e78ba280e3017c00a8d5f174501be1af82ab03ea05d4323847c80cf2e7400a805f00922e8c6af806f09d2000c0cc85c502ce01c40ca84d300ce01dc001801500922e7402f81671746357c0388199032a02c418585c50c4e124c10b8b8500d614fc4da81fa80ef01a45ce80b1061609cc0b6815112ce10bc3f88077067e07840eb853f04520742034cb9d01620c2c27482d900d1019e0018049002a017c0338ba280e3017c4e78ba280df017c00a8495174501b609c814a80d72e74274833f068a2734050893a80cf357c5ce830500fa26d46dc81b10c860e2422d82650b9e176c10883451c7e33f45c28d5902b6217421781371b69017e0018949000600545ce8197060a2e8c51689b50a061c9c328405182be08644ff4035802a00d44b78ba2806b012400a8003006a014402f8b9d174628fc4a385c502ce19c41628aa11d4e067454f87290d0633144b88aeb15c21bcc43f8789028a02cc12189cf0546209c3138b61061613a43c5827303ae254a02fc05112d22e7202cc86d138e278a028c015006a357c5d1403580062e7400a8ba3136a084401a4049974a01245cf801500a21d5c5d1405180062e7c00a804912921b2a024cba3000601245ce8179139e014202acb9d014e35bc5e54051974a014404d801480a32e7c5d18003173a012400a81790d56000c5ce8b9f174603440a48c5680932e94024801512de2e8a024cba500a200545cf8947000601244d3894880a32e740248b9f002a000c0688ba30ce20c2c0aa805102ce33340cd84e9080a134c02a821710ca1a0c5c28b090b1a018c184895301c227346828a83134a03c414f81b3085e1f5404689251545015600180491746014400a8ccd00aa01640aa840509a62e7405884e90336059c185882709261db413982d903a234f40eb807680b32e7402480031746273c0684055973a000c02480d1173e00545d1867108da2e74001804901a20bdc15c886d128501460018b9d173e005402487cd01a101265cf80150d962e945ce8b9f002a000c5d18d5f136a084401ac993012d00565d280350b8a059c5d18003174200540ba82d9032e02dc028805500ce00ac0018015006a2e8c0b385c505b2065c05b805100aa2e84033805902ce065c2e282d9016e024c024405986be2fc202acba10bc626d45168657162225940c3821100aa1c94038405585fa20da028c2bb1739012613082fd106d00d65d28003174200d402c8ba3002a178c02f8363071e01244b283ff00aa01b40288b9f0d5a25da02fc05f173e02e45d1405f800600540ba8081173a000c5d0803500b200545cf8ba30bc60d8c27883db00d605240934035974a000c0cb805f002a000c0ba8ba100de0d8c272803509a6020c03d89cf1745020e10882fd142220dc2868393043902065d08b9d1a4e346a037c00300be01ec5cf8ba3002a059c0378ba100fa05d42f18b9d1a3616b403084ed060a05bc63e80ad17e901ee001894900bf000c0cb8ba3136a2e7c0018e75173a0c1410a405182ce0b640cb81d2809f008c4218170806b2e842f1805f073206fa00ac04f011e17140b38ba100060b640cb80b700ce01ec27280930106023c5d2804f17420dfc001816705b217140cb80b709ca2e8c00a8b69104e085c39289b5145a01440408249006a11c421d814506e2200a041c94904220bf43d18ebf00fa2e145a1886f085e05cc5ef80870106134c0c086fe80f7000c0b382d9011e17140cb80b7009e2e9400a8b671746209c01382170c3224b44a4809d00de1e8c391863b00f5019e0cb837f00be03b4621404f80062e840478ba5002a) (ReplayFast.packedGroup 6 0x393417e80551dee1ffc30282bd09ba2c2c5e783e11f7e29cc1b28a7d0bfe027428084a50905018600c82171a16004c3228017136a28b402f804900c21bbc2cf81a31292140a030cba100da2c4408e80610c0a0f841ad8da3012d010e0248013003224dc5d0830b170a1814278806100be306c1528b0b0ba617940f1886f0c6204ec02140298026017c69c80290b0500ae009805f1a72031c014c0e31b81006600c801300be269c23b8ba512c625843418a8f1516186c38440219de63d1476e87131c46265426c8110803300645d28b0b0026017c22281670092171416c821103d22e8c5a58cff15a228b44da88210ffa1fd43d985ed007611c41248ebf0fb614e4298802106aa120411940198026017c2f780190026017c62f8ba280333d146e98d391b8223a44b280130e260bec70780d3034e388c0898bc11266002c2d28e4d132a2204108804903d22504585805f0f3e2e8c797867f12b628b476e8ef3059a012c60f80eb08aa3d3400c8dd31a72370447480130e26383c7118113178239344ca8f2f05f6034c0d389331616017c4b2867f1dba0b340248f451746256c779804b042207a450784e500560d647df802905fe0b9405884a9093611942fd40299e8a012400981e912823b743898e0f1c4634e40898bc1132a3bcc60f84551e9a0bec06981a71266002c2d28881059a03ac6e98dc111d22e746a68cbb062213745398a7d0bfe026404e40199ede36fc586811109aa2e9404e80ef136a3efc1178b11091a0414262801d05fe02c400c809314be061a00ecef31dba3d146e98d391b8223a402481e912821c4c7118e0f173a353465d831112d6137400e84c7005104467a28110813314041fc80988223366c6c683b30a59010e1f680430be9004e00988571745029e39780a681cf02742bf8fbf0b0e15b409a40e39616141a056c9c91396283c4a5409f974a2f146a9409d8aa62c84077822f091a04146c3811080ef02745d24071844606b2004c0e31d32002201ec21105b215e2014ca73124d00564ae84bd0269004e5d28ba3007a28b45d18b4f00262e7437c8049002a004c5d18b4f004e00a4706401587421b0c4da8659178a30bc4ef898f042e354c16380b105fe189c39384b5002900f65d0809a80532e745d1827705fe02c435f84ed01ce2d3c37c8049185e277c4c785e90c4e085c00ac089018610bc1aa8481144e0dea009cba3174a26d45d18a2d1746004c46180150f7e2e9458587e702420bf4014865d0df219d475886a1085a0dbc5684029974a2d3c37c871f10c621fc3c2861304221c0a00ac013174628b45d2865d11861f9c5d18b4f0df219d435486a1198a049c1c88eb113be03fc218887d13ee27f41b7889314ca02845d887c7069d004e5d18ba5169e138c5d18ba5169e32ec58586f91e5e012469c8725074228b44da8c6512de33fc5e282111e8a0e4461781270cb6071c04f8d4711e601c45d08ef315a22b6c01480ad06da3b744a087fd0b8e1cfc7d781df04da049460f84551e9a04dc03b849b07760c6401e841b099a004c00a407780922e844a08e4d1a72370406382fb119e082c76e8ef31da6291c2578ac903ba105c07585a31dbe01dc091401590060054243407780ee04f209bc5bf0b021e440b18144826b03bc08285f6824b37040638e4d04aa049447440779a9a388c6e08e4d00ed048e2bf858701de1104091848c81ff0e4407f4127974a2d844c741259292374a091c105022215b47df8c148243229462089a2823b01244b2837f1aa501de69c80770319013e00d801f009d028e20f821b0145046e08b8383065d04567eb849882233f5c2d041079fae1802082cfd50b4103de7da8fc281df3f7424f40ed96e212ca004c009096503ae21084b281d32dc457e40e380122bf2070c4131261037e1e883b681a303a477a4027804e2e92065c2a3174903062d98326817325b42a140b78512098a059c385173d02b65d18b5513661a2a055cde51bce080c207407f918601fa00cc0190489024e05882ff044218945d082110e1620dc4b2837d00ae195c049402b8b8a191c128802a814f1a845d5402b84ce00aa050c83d108223fa04ec9bd038d020e0fc811280072e944da8df318ba2d3c001407f907e1aa4082406b8b66142c644404984220122034cd39173a353465d87e880932e7c0358ef9173e02740248ba500d61cc403f8069173a01f451982ff01422e844a286bb0a5e0ddc27982f901623a8c031808307a62c6430d87b707e50286012806a80ff01ac5d2809d0092190c03e8b9f004a2e840508b9d05fe01fa050c39d041902765cf829500d5020e18782c1024501ee5d28b67169626c434a406b80f602840d28b9f1466020c02f8ba5013a1534393877500d50276041805f173a01ec3928ba5173e28cc3ba806a80f7020c02f8b9f013a2e8416c80a1034a190c6078ba5173a2b9c03d409d8106028432182d9034a303c5ce809519b2017c5d28b9f03862e8c0b3809c81432e7c041805f12a236b204ec0eb01da190c1cb81a505b216cc4d285a7000e14e4127844304ae09641e040958c86122a049cda31825023e37c85bc81072e7c0418093173e1cbc0478ba4812728cc5d28ba30df226d45a78ca90e1a1e02041cba5173e024c76f864319fe266c3fa808281272e7c5ce8ba30e4228cc5d286f9136a2d3c32d81c719ad)) (q (ReplayFast.packedGroup 6 0x255c025407586821eb2036c8430c0d01ae08d8be680cf39d45d1406582320b7202fc945136a28a434e404580be00e61d08002800f0bbc6fe8a468003001c0338ba50c8600044cd87f50ff62e8c03b8cc50c5a24043b14001973e000400380671616190c01c837f17462f1456886030b8a1ff410f8529037500e60038067174a190c5d0809a8003001c03384a9000e019c5d28b0b0c8218ec321804513ca020477c899b0ffa1fec3fa82df00ca13945d18b4f00ee01ac66283c71da2085c31780010a0a240413d8cd90c4e0d945378461015e09a479a842b007202ec0e6820113b901960038067174a190c04d8ba0808b001c022813f000e019c5d28ba10c86026a022c007173e130c0338ba51616190431d864300da0dfc27283a1015a14843138ba3178a215c1088adb0c062b442e387fd043e0b7c022806519b20ef405d81ed05e608da036c00700ce2e943218ba1013501ae5d2864300ee0f1c4dd85e880d30b7c095844680cf2e945d189b500ce32f45d14067800e38cc3fe80db03e6266c5d28067000e2e7c1bf8e0d0b8a3b2c10f40678422001c06d8ba112b62ea416f80691742019c03c8b13000e036c5d4895b097d01a64ec81a51571019e00380db17422ea44ad81f31571018605f816880bb2e7c2dd83b0809f130c1c4804e80b30e5c3ec404f8c862e245954007974a013c42f80071745013e0278b9d019e0b7c02c8b0b1746001c5e2821715a20bfc3fe82d080b3013c5ce8ba30cb2085c76b404f974a2e8c4da8bc5145a195a026c0b10261012e5d08a5b0d8a103453a891b0fa2012a009c9450025012e5d086330b0a0cca024c0450b8a02fc1a2810e808726fc5ce8a570e4a07046bc87510d0100f6067803b85fe04a201ac95b003900ae2d9816710c23022014cb9d14b62b7a00fca1d17390076067874118422e7200bc9fb048e12e2009c9b510f5001e5d289b51971000e0018ba3000e37cc02f4007974a2e8c5b488590119000e5d18ba5145a26d400b805f185e004c5d28b4f136a28b400182ff016201b45d084f10092002c1c08211178a027c003898f0cae1d0401581870c4e02246d8401780da2e84005802517462e94005806d1742000c02489b505fe0e041088359059e16540588ba109e2010a009c00312d2002a001c00b003a004c02f845d00062e74024806d17420e045d28ba3169e1be40308a2d136a1c943c08017127a39ba00ec01d174a000c5ce8013126a017a00ec003173a004c02f8ba30df22e945a7865d1186007c009805f17461be45ce800305ce2e945a788c30092002c2d8806d17420e04272864300ea1c94632808f1a6228b44da834d06321abc07f89df021a0efc27c849708760fb430287a304fa028c0548ee301920d6c120801c803f1c946988a2d136a0e443f386d10515007666a86da802f002c0aa81b10069004e00b8ba31be6004a00bcba300062e7400b8ba3174a26d43928b4b001617f43f38d530a462b34093812112c2258c52780cb0d1a0134042842c802f000c5ce801700b1000e5d28ba3000600745d18df30005007602f8b4f09c5000e0018b9d003a00f402f401d80062e8c009c00b00da2e842ee804907022e9417e8211136a0d6407c40039746000c69c8f4500da3bcc6a68b9d1976388c389806b1c1e2e8c02c8f6f1e5e2e8400580251c9a01244a08dc1010e01a40338583062216d422a8f4d003e00a417d80830fee03844998a8d0c92169420b805d01da2c340d285b90076084402f8ba5169626d439283811616263c73a8d531622007456784c5009e004c2ca8fbf1c6a061c697899f106d00a669c8dc10b0601b47798e230e262e7465d8d4d05f6020c3fb80e1010e24cc0358e0f00d2019c5468f2f00ba2e8c6e98049174225047a28311009616d422a8f4d0051007e6e98dc1003d01660b3805f0092002c0368ba10702084416c81a50c86009402c809519b2213c28982650a72110a035c211174a31941a68ba30df22d3c4da8b9d0e4a002c02485b900da2e843b886590cb6027c03b809510e612742de80b5100900f60058725174600f4321809e807b117401e404f898a013c0358fbe80eb1aa4516867480db002c0f48025174a2e8c0368ba3174a25bc5ce404d974628b45a58787121a013201ac643006a0164072406f84220cc202cc00b00b20122036c00b034a0b3c358854c80c328b4053401381ee2c8408a8013045d015e5b086e2809f2c8407b81150882004e24681071fa2004c27b40438056061c3d2402b9742015c5df4029959229f460e854714e633ec06f401f9b3636347ac8f5b183a29cc50081db01bd005e5aa8a2d0fce2ba403f8b0b118604843928b5d0be5004e3cf8fae8017004c02f800b002e33fc54588d08033059400f801b0f82013a00bccff161619846bd810880170064009805f1746002c5738a3f121e2e945a5804d0c9601d403788af1e4a2e8454e836100da10244a4889c80172e8c00c801300be2e944578f250c4e085c005864f13020184398886b10da23cc02186ef0ded002e0098ba51746017c792800b10d621b46ea89a680173cbc0248ba517462e744b78ba112823b7477980131c1e388c0158bc10e2634e40148cbb1a9a02e43808c1f08aa0bec06981a712660b3402f8c5f1e8a3d3425c800b0b6e215407589b516221c9447980191e4a085c4578627002e) (ReplayFast.packedGroup 6 0x3bcc7698ba11ede2c2c5d1800b100e3cbc41a8a470faa1f3c0748da10026353408d8025183e115400b8dbf01ce366c7a680431e89004e17f803d166100263f2896516160d4c76e800b00b600040158e0f1ba603ec0d3820b10aa004c7118ba31b82017c23a8f6f1e5e270c1708bc1004a2e84779822b059a250405f8c1f001211546d080171b7e039c0108a491a9a00f405880850f46375c096405f816601a2026c0071335011e003899b173d001e5d1800b0fce1ff43fa864d173a001c58580930c962e7a003c093013e2e7c7978077018a336431d864105e63674005864d17463b6c5ce8b9f1f5e001c779807f00f9001e0008e0f1c9a370423a80d30056002c3268d4d023206bc032802511022e8c115800700262e7403b89491ba6292413a8223001201c400b85a302ce2a4c53b804701ce03040e8811f0a0229cc0418f448057002c16d802b173e024c02f80970fc900ae5d1800b012a2c2c413899900c201343f387fd0ff63b4456d80730b8e00ac0858afa80bf02345d1404981d63a64237403581fa017a014cba100f600a40018ba116121bbc01a832d0e8a001201ac2e9174228741088035173a32cc64f8f250096334c181832480530f2c5d040259c460972002c0250152002c1748b9f0ff200a45d08ba3009605f43f2800519fe25842288619088e012404d8b9f042202046ad833f053902a677c8025805200945d0402992b61fe45d1804b157200a479b40a7834a111a024cb9f07ce0122047c4250852023a010c09b00410076000801c812f025404b403581b600d2052cbdb1749028e0008850813f0004424409d981a06bc48a403999aa19ca000c0010071026e0008038800b00145d24099936a2e9203bc0771749025e0528ba4812b2da45d2408d936a2e92044c463174902166b38ba48107070c5d2407f8ce22e9203ec515174901ee04d8ba480e733145d2406190ce2e92026c8691749012e4da8ba480772e8403f8dea800b00141fb807b000a273c025804d174226d40308b9d019e00ea030c819173a08443f780731616165c030407380020b6c21785af03f6189c0614061973e2e8405f8b0b06a501360028db8809700143f7804b12b62ae2025c9b5000a1fbc02589650fc9012e03d8001000a21443f780cb174208443f2896312c2114430c8b950e7a1fbc0d5807b104605f40308088800b00140128ba0800b357c03d80050e7a26bc5cf8a5b120e1f8c46d8b190d8a00940268085097e012c6c1891b06ea282419e846906f221d2002c211010626d403e807b00022e7417f8073173e00945d0808d04a62f6c7518b950c2a00143218ab3012a2e2428880f0800b01cc5cf80251742023451489b5000901ce0398025174101ce5ce807b009a357a002c503136a1e045a38b41042201ec0008bdb172a2e7405880731632025c3f182ff00fa229c5a68d3b0d2213d44168841017a1a3403186c90c521d4c36c897d000a04cc0508a02812f01ec06689071abe2e82046c6710119020e04b80831abd025e0128ba08107020c5ce807b073e025632180d70eb1023645586a6810702341cb838917422e7c33887ed0d0602341cb8ba107122e7c338896500f6241c3f987e31632236c3628083136a1ce435c89a30dd60fca046c9651b0a1cf44da808c80f7000c03d804480432e7c5d089411de63b743898995183e115470782750042137449f88c68127002c3fe87e7088d023e2138bc8811322c43f7873d094e23bc743891880e7237431e405f81ea092202bcb9f14d20812025cba1173a23c4025401f8e861cdc00f404f842631fa026c643009e2bda023ca771bdd00a60238a97004a25a45ce88db0e7a2e8402f807312d22e740268ba111b61cf40148cf3062a015a039c95b173a2e843628a5b131a26241b9833280bf2c4c5d0405791b62c4c3fc8072809b241c023c003008a01ec5d1401d85b614e429d833f17e21e6c21540139746004c0018c5f0089004e00e8cfb13522e9400982d9008e2e8c6f38de50026080c426820910a60004424895110422bac5d289b514520374108899b019608945d48b9d00ee015c69a8cde808f2e7c22385c50ffa026c5d080bf12ca2c2c568402b800208444c78619195d00760b38001112d004e02f864317462ce431f8639174a08440478ba11352069400082d91bce37941048bed1822004c0478ba112b6017c00e805f0c862e8c0478ba11672182200ecb9d003a37cc5d140139906111c5cf8013128a28a45ce802b134a345c3388bdb1a82287200ec6431746023c5d0801d0c7e18e410881a50c9a0bfc6ac8d85009a02aa015c01d034a0b645878447008e2e7c0098a2901122e742f584f3086210e4015860b19e23a8a02fc9a9034a0b640498ba50422023c5d081a517460b6402f808f17422c4c10881a517da19cc57b883880bf004c02f8b9d05fe0b4a049c447173d023e5d280931746023c5cf80db0291024e04780950c86024a04ac1a505b2009436d4093974626d45cf81a5004a193473a8b9c811f26a40d282d9088d015e58b805680ff171c577807f173d02363cb8ba0811328a44a28a1e810f13842d5408596322e7436288db175a27d2041cbbd0ecd02060008d171ae901fe1bf80be80d71c4c7078e4d143a082c6a6806b05dd01963898e231c1e0e0c06981a700c901e63a0873d036d01de4da8e748097))) (q (q (ReplayFast.packedGroup 5 0x1ef4016843702be25443d780351baa186403a851a805f000c06c8036804718740fe402192ca306c5d0802f05fa0bcc018802100a6008a018c00312ca2e84051842f12a20022017c00312ca306c0028ba1143a2e740518ba30026084416d8079036e036c06c80d51a520d541ad842f18ea00840178031004609fc18f403d8c7e0c040bf4023800600145d0803d06b6259460d8063042200a406a8cd500462f8c001896512a2162c494403d80062e844b283e309de138461b8951125100a6001800517420d6c10882db036e0c0c011843512c62584566851880470c0c4d2842b19aa01443ea8e10802b000c00a821105b60004014801b00463afa014c015174225444b28003173e084416d8001014600a4302891c802b2e844a88965000e000c5d18dc7173e0014000821105b616c401e8b950c22182c29c8407130624a400a81b6807b000c5cf85b1012211c45d180130c0a3cb43d6403b8006084406d86730986016200bc00309ae005a015c00305b6029a014c00305b6000429b853504910086001803f161d007640e8688802f184417140058e620012001cba3000601146d78dc70c56263a00ac3e911d5004e5178a2901a1002e00b8ba280132e7c2d880be800f0024108800680130ba40054007800e1cc400240078012001c0158b0b001626643f28ad90a0e25942e385491746002c5cf8ae5014609440b3809f00be007404c81c900520eec494805d078a077c1ac80bf09ae100c4758e628013001c0158b0b0016011c02680090fca0d4c4b28013173a02c46ac82ff019e000405f803d049a1e942d78ebf025e0404311861102061162009c2e1174100260268047000e00ac585800b00121f941a9896505c20052004c00b008e01347d78007000239340158b0b1746004c18188e711aa31043f28ad906a60024010800705c100864b28aed11de2e8405f804b01962ec430f8a4f00422e845d1800b027e3772010c5af00422e8c00585af1d7e1e8c30c847116860e444ef80a103c900860528cd90ca6023a00ac2fd00aa028c5d080bf0c0a10bc020876911ee174c2f281eb0996135c0374013800e0b84023800b00262c2c0038e4d1f5e0134004812117461ae43ce87e512ca3b7402d80010056383c6e980fb034e082c42a80a317423bcc01d808d128204fc76981690be216bc7978619148e15a44c780e91e8a189c19580c30b46353408d8025183e11547a68ac9002a3efc71a80190e35004e58580071c9a3ebc023804d001204845d186b90f3a2b643f2896506a63b74005805b000200ac7078dd301f6069c105885519fe0b845d08941017e00040158e0f1ba603ec0d3820b1dba) (ReplayFast.packedGroup 4 0x25fc07a80f301a2392c0ac87bc8013256c00280151f5e2e8c7978009000e002c0018009000208445ca861918b9002e4a880031de639340008e0f143a35341c180d3034e015408b8025013a388c6e9806b00922e745d0803d04222e5430586110c32028c00d85f1050225945cf83f5007600ac0058f6f0b4636fc4c780270c4e3d147a68acf159a003c00d8019107e3efc2df800c801f1c6c3ea841d04f232c45fe8616801b257400e4009800e000c00a8ba301462e844b2800104220b6c009803d001209bc1358289051a0a1430e860b0dce25fc02784710116008c217802f085626941ad8033001a12144f0834d0892314a006c0b7046214cc4a88b9f074e0342004c0031742028c004860512a22e7a004c003000a000450e8b9d01462e845d1801312ca084416d8c1b00420d34018800312ca306c0518ba1001a00b421789510011003600180a317422e8c0098b0f0052000c00282fd05e60c0c01089651836018c5d0803d01462e8c0098211001a003c00880d9037200dc01c8e13085e18e41aa800903060f8c694894d09c2021c00f87e1186e01b430b40298006001458782fd0606259460d8063174228745ce80290006259406a82b3055a2c8c6cf402980520f8c2728d29003e1cec58589610a3100c603c81b701b634a41aa835b085e)) (q (ReplayFast.packedGroup 2 0x1450e8b9d1746012c0058003000a28745ce8ba300020224001800915de2e7c0028a1d1746012c0008b9d174200ec5168656801700ac54b8067173d00266f180018002012c5d14001800e00044a88b9e8003000c00280a30012256c5d085d90b9a2594000821105b616c42ca89510b32164c00b80570db6) (ReplayFast.packedGroup 0 0x70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884080000000000800020000000000400200090000008a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884080000000000800020000000000400200090000008a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884080000000000800020000000000400200090000008a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 59, 84, 87, 101, 114, 157, 175, 219, 226, 231, 235, 250] 0x4000884080000000000800020000000000400200090000008a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

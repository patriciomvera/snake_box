import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e6f52a6)) (leaf 0x1c634c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239471865)) (.fork (leaf 0x13625c49883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635469893)) (.fork (leaf 0xee1d439863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14e29451883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1181ed)) (.fork (leaf 0x1722c454889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18bf102ae)) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x85)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23a473869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x120810))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10218428821) (leaf 0x420740c815)) (.fork (leaf 0x17e2dc5789f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1857032aa)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d434865) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b472865)) (.fork (leaf 0x16a25449815) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101b1) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021fc3785f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1f22e45a899) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc35867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8a1)) (.fork (leaf 0x15e2444788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10115f) (leaf 0x15222414809)) (.fork (leaf 0x1822fc5d89f) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bd)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1a433847) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c53867)) (.fork (leaf 0x1722644b889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e62dc59893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b43282d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6b056)) (.fork (leaf 0x1762cc5583b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a432829) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1822844f899) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3985b) (leaf 0x129822))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x121892))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x131832))) (.fork (.fork (leaf 0xd619431823) (leaf 0x620bc1682b)) (.fork (leaf 0x2023045e8a1) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x181efc2a8)) (leaf 0x1ca324628c3)) (.fork (leaf 0xda19431845) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x1e22c457891) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1c629c51883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10f1fb)) (.fork (leaf 0x1822e45a8a9) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc558a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14620c11803)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2b5)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762dc598a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x4f01e)) (.fork (leaf 0x17e2ec5583b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21a432849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0x10716f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c4778b1)) (.fork (leaf 0x15e29c4782f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce19431843) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 2 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1887092ac)) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1d432845) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e2644b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61ec39833) (leaf 0x124818))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b435865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1d638c5586b)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2022043c861) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2ec5589b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x11519b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x108177) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722dc53837) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622bc558a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10c15f) (leaf 0xda1341680d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232463889)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b22644a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x12689c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d22a453889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2102202402803004)) (.fork (leaf 0x1f62ec5589b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xde1b43584b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c22844f891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19631461883) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1548f8)) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39471865)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1d439833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822c457891) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c629451883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10d1fb)) (.fork (leaf 0x1f22e45b899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2d452895) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d22e454889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11620c05803)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18ff1862e)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2cc51833) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x87)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc5783f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15687c)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1a432845) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xf61cc31833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e2f45d89b) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219c32829) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722dc53897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x202384688a1)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10915f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x63e)) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422644a889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e62ec59893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1622a453889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x73066)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4c821) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3585b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0xe619431823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(finish h)⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1558fa)) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1a432845) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3a472865)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0x123896))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1e634c59873)) (.fork (leaf 0x1e22c457831) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1161fb)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x116a2b)) (.fork (leaf 0x11718d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12222408809)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b9)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433847) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6604c)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233448851)) (.fork (leaf 0x10a16f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xde19c17827)) (.fork (leaf 0x118a2f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(conC h 11 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15787e)) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x20238440861))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762d4598a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2844f89b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e43b869) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e2dc53897) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234467891)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2ac5388f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10716d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1da3946686d)) (.fork (leaf 0x1722a452889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1f62ec5583b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x1822844f821) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x122814))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e63ac71863)) (.fork (leaf 0x13625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1a631c61883) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 97 [99, 105, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x154878)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31843) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1a625c49883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1d439853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc35863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16629451883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63746d85b)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1722dc54839) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ea2e45a895) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22c454889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822f45d8b5) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 59 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18c7112ae)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d21e434867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e434859) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x120890))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba1540e815)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x185703604)) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219422825) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722d44c839) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10815f) (leaf 0x19222424809)) (.fork (leaf 0x1822fc5b8af) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bf)) (leaf 0x1ae33c63847)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b22644b889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1942682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15229c52889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x72064)) (.fork (leaf 0x1f62ec5989b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d21e434865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c22844f899) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x202304588a1) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15587a)) (leaf 0x1aa334628c3)) (.fork (leaf 0xca18c22825) (leaf 0x19e31c27847))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x123816))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc48831) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61ec35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c62cc51883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x110a1f)) (.fork (leaf 0x1822e45a899) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xee1cc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10e18d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x18620c21803)) (.fork (leaf 0x10e1bd) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [35, 39, 99, 103] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b7)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc34867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43282d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x5a034)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a432829) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xda19416825)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x188f0a2ac)) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1d432825) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2d459833) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10e1a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2022043c841) (leaf 0x12c828))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b875) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2cc53837) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467851)) (.fork (leaf 0xde19c2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1622bc5388f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x130830))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722844c889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2e45a895) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x610a212422843084)) (.fork (leaf 0x1762ac4d83b) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14227c48821) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722dc5a839) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a631461883) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1816fb2a8)) (leaf 0x1aa324628c3)) (.fork (leaf 0xd219431845) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822c457831) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15629c51883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021f43685d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10ea1b)) (.fork (leaf 0x1722dc4c839) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d236464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12620c09803)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2b3)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x4e01c)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xca58d240))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1de2bc5388f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639471863)) (.fork (leaf 0x14224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13e25c0f817)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1568fc)) (leaf 0x1ca354668c5)) (.fork (leaf 0xea19422825) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61ec39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2d459893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2d452825) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2f45d83b) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d19b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x106a0b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec5588b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e27c4888f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1a433827) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1722644a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2cc52895) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722a453889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x79072)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f891) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1722dc5a899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c437831) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1622bc1882f)) (.fork (leaf 0x18e31461883) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x184f022aa)) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1a432825) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d454839) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c63897)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3382f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2444788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1322240c809)) (.fork (leaf 0x1822fc5d8af) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bb)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644b889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43284d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3546685d)) (.fork (leaf 0x15226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6a054)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21a432849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10c16f) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd619431843) (leaf 0xee19c1b827)) (.fork (leaf 0x2023045e8b1) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1578fe)) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762d459893) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3282d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xde13c1780f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22e44c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722d452895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc35867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1d22a452889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6789f)) (.fork (leaf 0x15626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61b43584b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c22844f821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822e45b899) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x122894))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822c4578a9) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1a632c61883) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcae5fc820281cb2ea411480e486533ebc7d88a6914d6061a193cba9064b08d4072432381ca2ea2190c187102224ca18fc7e503dd0c761f38bb281bf2ea45f280de86373c6479743199efe065c7c0431795b62ab2188cfff06210c4e5d4822d01bd0bae175900886230bac803430f949a2ed2081c1390205072e0e58bab0eea1dba186c71d0d190b9e5ad82e686172b6c5524305954e31fc55242fb9f5e115c7d842f9918a30c446142f7912e318c44a42eba006067c80242e996a20b9e357876485c72434171409f81ee061a00cc019013d03ee07e80fb0edd0b965d889b912b10b8e485817c85c3232c4668bc28207040c0be42df905222ea16ec8bd18c622ea169c817164628620a1c143175d0a863158bb0813b2ec4315809c85370a8414d817485a318545d740539766107c213805308a60612140c2ad05010b3e26784d10de104f64a8813d12ad0b365a98764859704cc22042c98d5a05f2162c6ab0de108261048bfd04090afe4ac8c6112ad0af65d789ad166e2e5c43b82a5925231b449542979762258c5a28952852b1e241484293917e317c4614291919e23240c3428f90d22b4445d428d8a96148a142c96105090a2e4d1899d17850a261d68395050f0cdc19c81748287050c497828592ca061a140c2a502e909b62a5854d0ed509ae30a8ba7018609a607480eb0309099e59e8b270a55099647888f502f909861e68bb112c2256a0a1cbaf1256050c497425f8a962ed212dd025206907960f28e8e84af0794746425583ca3a2a128c1e51d11093e0f28e86839b07346d3424d839a3692125c1cd1b45091e0e68da0848b07346cf41cf839e3662121c1cf1b2d09060e78d94847b073c6c9423b839e36420e9c1d31af908be0e98d7a8443074c6bc421f83a635da10bc1d31ae907b60f68d22842b07b4690421383da347a107c1ed1a39076e0ed8d0483c3078467a41ff83c233ca0f1c1e319cd07560f18ce483a3335c0e881d5199107f60e88cc483f32e8c140409d97460272044cb9f0111015e5d1805683e720c452341f18316183c47e860a83df037c5d441e59d06000474241df8ee61dd43bb8779030e23a44758bc283bb27e44fd817c83af2de455041d39ae206346b941cf9b1a1ac46c741579b52055c6d541cd9b36064c6ce400b801635646a5400b83de07c40f68d2503ce345c0f28d0903c233ec0ef81cf03a6075c0ee81cd001640cc8188c8a8017002c64c41cd839a329a0eec1dd1961075e0eb8cbe83a7074c66741cf839e337a0efc1df19d907c66938d3683df34e46a341d183a232cc0c48cb483a3074465b41ed9a32063c68d41e783b6079468341db83ce07b40ed81d503a2336466d8cd3198e33246618cb7014632d20f6c1e319d1079e0f08cf683cb07940f181df19d507960f08cf883c733840018ce283c333bc0c58cf083bf073c0ed8cdc839f074c0e78ccc83a7075c0e98cbc83af07740eb8cae83bb07740ef9031205e32220efc00b192d07760e68ca483b7073c0ea8cca839f074c0e78cba83a7075c0e98cac83af075c0ed902f205a321a0edc00b1929075e0e68ca283ab073c0e88cb8839f074c0e78caa83a7074c0ea902d205632120eac00b1925074e0e68ca083a3073c65481d103a640a48138c8083a7002c64741d1839a32720e7c1cf03a240ac8148c8283a3002c64841cf993e07365d18c9a80172e7c6464009801230ac00541ad801230a4005419f8012309c0054199801230940054197801230740054007801230040054005800a2f4c0034193800a2f44003418f800a2f3c0034003800a2f34003400180022f2c001418d80022f24001418b80022f1c001418980022f140014187974a2e845df418597462e7c5de417d97422e945dd4175973e2e8c5dc417380162e74004416d971e002a0b3caef00150596574800a82c32754005415d908a001a0adc843000d050e41f8006828320f4003413f9076001a09ec839000d04ee41b80068273200400141378ffe000a09ac7fd000504b63f9800a82471b1400341218d86001a08dc6c1000d044e35f800682231af4003410f8d76001a086c6b9000d042e35b800682131ad400341078d66001a082c68b0005040e342800281fb1a0c00140fb8d02000a07bc63f000d03d631c800681e718cc00340e78c62001a06dc62f000d0366304800281ab181400140d38c02000a068c5fd000503362fb8006818f17cc00340c58be2001a058c5ef000d02be2f58006815b17a400340ab8bce001a054c5e5000d029e2dc8002814b16dc00140a38b6a000a050c0070b66001204dc0070b62001204ac0070b5e0012048c0070b5a0012047c0070b560012046c0070b520012043c0030b460002042c0030b420002041c0030b3e0002040c0030b3a000203fc0090b36002a03cc0090b32002a03bc593001101d62c7800880e7162c004406f8abe0022036c55d001101ae2ad800880d313cc004406789e20022032c28b0009018e142800480c30934000405f8496000202ec24700110166122800880a704fc0024041827a001201dc10d000100e60568004805702ac0024029814e0012013c0a5000900960518004804701e4000402180e6000200fc06d00090076031800480370184002401780be001200ac05d0009004e002801f000d0046002801d000d003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xcb61968fdb07923f42196c32d1fc90efe1df8fd907923f3a1dfc32d1fc50ee61dc8fd707923f321dcc32d1fc1095e12b83cf1ef9095e18c8f8684ab09541e78f7a84ab0c647c2425184a209541de8eac84ab0f4c75d425187a23b22125c24b04a20ef4755425187a63ae2125c3d11d8d091e123824b077a3aa2125c3d31d6d091e1e88ec48483090412383bd1d4d091e1e98eb484830f4476141e583ca090421b8e7284830f54740423d84ae08f421b8e70847b0f5473f421f84aa087c21b8e6e843f0f5473e420f84a2083c21b8e6c841f0f5473d41ff83fe092c0f18d87048107fe0ab8db083fb07f4123823d043e36120fec1571b5d075610783b9077e07fc0ea81fd07b113f634b8baa86a327145d842bd92c6257c1a88284835b06b415e44598002217c415880287d705541fd43cd87d60f345d443eb92fa0e6208ac18d07d6046408a407b8316026403d4315937227141cd41cb8382072a11cc23304710666262819908b20c5427e41f18c9a1c7c0f8453f84062fd4103452d97561d44619874e828b064c22a8129034604740a24527976e14b45fe852681bf037c071413d827a2ec2295c52b176d148e2918bb68a7b14b45db444188822ed229dc74d175514e63a58baa8a6f001c3fa45338002200a294c19915e114965248bb48a3b29445da451994962ed20cfc19f16c9145600288488a27291c5da4509949e2ed2282c1ad0b1102fe05f8ba68a07063c320450192622eba27fc959176113ee4a98bb089f3256c5d844f7925a2eba129c00104a513d64978bae883f107c5d943e3831a04520cbc19707c513ce0c986c689e3062c03d40c381862e9a05dc0bb174d02f605e8ba6818303045d344ef831200b214cc0050531109e2138bb2883b10745d9442388462eca210c421176510962128bb28897112c5da444988922ed2223c447176913b60cc84fc80e3000c03844eb831a1a32124c007049113a650e8bb289cf287c5d944e594422eca271c1ad172d13764ab8bb089a325445d844c196262eda25ecb17176d00260048b9a89772c3c5db44b98e922eaa25bca17176512d658c8bb6895f2c545db44ad96222eda06ec0dd175112a62928bb6857f0afc5d844a78316182a22fc0090b2d088622c845f1781084e0c687250d521a320f1c2210426359c6b48d5f1aba34e45d380f11a92353c69e8d2703c5084e1098d391a7a349c0f142b78452082a158c2b1056e05d21b6cbb716a21cb41b644a1876626841cb42d385a62eca1f8c3f102e903860708ba8893b062442885df0b8512665d380ef0179124e5548c6515410f661ec8cd486930d247fc449186923fda109c2131aa90efe1df8d0087730ee468742ab854e0aac56d8aa089172ebc40b89af125511f65d5861308e111ce5508aa50682220c2e1447197561ddc3a6445d9fa63f5422e84dd176911b626b84c5178111a65d783b3102e24ca22ecfd315aa3f52226ce2d0ef638ba222cf4912ce3d2a221c70b0372061c0028184886f39a41198e66886b38ec7168bff1c5d10c677a88d11ded10a605d8ba6882f2b7c2688bb4882b04cc22444118c2626bc1dac291076a061a207c5790415102e1cc8c0f072510264b1895f1785101e47988f7051b0a345db42639766098c2298422880713540a68496846708cc5d443fb8422080a1fcc21104060fa60e481c702e90f8635786f087bf1b5436b817c87bb11145da43db8312170a0f3c6d10d9605f20edc84f156a227a0e9cbab0ea230fc3a641cf8d4e1dd43b441cd91fa23e40be400b87b60f740e681cf03c2362c0e9800b1a4e076c6978d391a81002e69c81e71a86355c0058d6e87bb055c6da43db9b6e3712117c1571b65078611783db0426355c0f081e71a890f6e6b682131aa6352a109c1e11a7235020f1c1d11a5507860e881db1a61074610983db07ba07840f183d903a10f761df8d0287b70ee468843d999a2178c66943d59cea001c73b43d39d5e001475843d19d7a214c75f43cf97523dd41e68f7687933f2455c8fca86930d247fa83631fe50d261a48bb6842b40540d6901683db4074004901e83cf076c69a81ed0772079c68a41db842a0f241df81da87930ee468943bf99fa2eac67f82d0877b2ec475088331d450eee35787d50ed90ee668582a11a190ede7778f031e0a3bd477b8ee9182a3b821dac811113d0ebe4d689ab17850eae1b18af30a590ea63bb877505210e9e00082a304ba094a1d2caa918d22a8a1d0c74f17550e7e4278391956a2a9a162c2c502f90e3e7d7845d1f61041e5d5810b020e1d2a1c5c6f506e203340c3437d9766287462d8a1e86eb0dbc3c582e086e724a45d741bb83762f021b8c6f102121bd21b7c78d0f220a421b6cbb7161e31c458b436b9546312455543638a760d8c5d943698a522eda1b3cbb7169e27b4587436593c627940be436396762eaa1b0c3c7072d0d7e3e38ba7007a02f21aec86110ce05f21adc45308aa06121acc49b09462f021abc92b175d0d5650c8bb286a73ebc52e8fb086a31c145e1434f9766115408e8422869b08b40a482088697112c5f6844486933fcc7fa8b29175d0d1e3c28bc2868b297c5318bc2805f00bc5d3434392aa2ec21a0c9f113de05f219fcde11bed0cf6405893081c7038c5d4433592662eba199c95b18722562198c6a90ec90cbe5258c5f149d0cb67ee81991fbd)) (q (ReplayFast.packedGroup 6 0x9ac31d842284ff184430e8baf07620e8c2ad86350a4612a40358bb116c213fc00185f304fe084429f8203040e148c03a86d3054218745d783b10746156c25485e100d62ec40a9814f17520f1c111839317820abc0ba84f1016a0b4403e80e306ae13d42f182db05da20644b3863d176612ac227834f053118f631c8bb48c7720641ab463995a60f8213fc5f3176613445d4820100ea08a4111876517821ac43578bb504fe11b422784468c2313fc5d8863918ba184231cc8cf0c1518de7d38fb48c23233c308463589fe2edc5d486350c4618ca31acbb1119e18d462e86108c6b233c3054633878e0e4a318c83115a22312317c5ad079e0bac2b082430622159a316c44f178118ae179830307250d36108834c839707042fc8c39039518a6414880d13c614ca30fc777030d181e3038bb489ff2ec427f83510c3e0e6227fcbaf17622edc30f839909fe148c2fa820116c2188430185f904522ea227fcbaf176207043008c5709fe2ea2312c55b0729188e15a82af07d1187e5db855b0c02148c5b084a90bc20c842fc820104522ea230ec39918220e5230cce0d1c41185e3058c5d0c23176456d88c08c1b226462b889a8c17176456d88be8c13183c25345f59762148c5b084d1027a20c42fa413d827a1ddc3b545e98c2624d227fc5e916c230e41d581cb050a13dc27f86131046061a303c44f098e1122300c1c1175e18042fc8321050a30cc2808811030e18163bb86210ed5180e5d88285030e208c27c460196c230e41d581cb064117a61a88bb10bd217e43108187104609822ffc35502261392100c20117e6081a14cc299030917f62e283da8bf717e41148211040d17e635187750ed917de091810d0ed917d61468bb48be72ad440b80c5912e031444f4321975e050c1428613064117c61428187102214022eecbb3156a27642ee413d827a1dac3ba81868bdf127c20145ed975e205c59c83568bd71b4c1fd45e9976213743b587750509072e35181ca8bcf2ebc0c382850c2614022f2cba9045203722f0cb3d175d17765d9845909cd122e5d78b390915176e20b84d51175175e5628aaf155517560e281c30ab1173e353876c8b9b07041134101974e00dc08080bc8b9705ec5f581808b93105c26688ba8aaf0a443c085568b8f1b34364817c8b8705440ba432f865e2ed22e0c8bb117e04ec1c5440193fa2edc20089f3176916fe0a383e28b7b1b3c56d8aa08b772ebc3078b390b732ebc40b85548b6f061c14888251189139e5d984e509ce204c2dac695030d16ce34a85388b6327744ef817c8b5f1dbc622876a87e327741f8445994b2296c0c343f1901e11621f7c3ef07e1160e018814b09dd15ae0e281c302e915761ff83fd02e905de0bb8bf102f1068e0d181a70309089e11382110292082a1a5c34b1769058e019816309dd156e4d78bae8ab30ae415d81748aaf0b843be8290827320a42994135827204d42894555975e26841ab454f9e463cfa2a6cf231e71152677d8f108a833b4477243d59da23baa1e8c3d507a1110e7198e46886f38cc72643d9853638721ebce091c390f4e7048e22848b09146fb415782ae37421decdbb1ba1093e0ab8dca848336ec6e5420f841e15747a7420f841e156c79d420f841e1564792420f841e155c789420f841e10dc77e420f841e0f4c773420f877a083c120824f1d310ef61de8ed2841f0f2410785551cbd0f261e4854f1c910f261a4854d1c690d2614d85491c3d0a6e14d85411c150a6e12283d91bf1091611d82451bc508ee0ab823b1b99055e10b81571b7900b6007800d0312013c14d802c861b1c0c0d8844284e31b244ef818d0d561a4c186405b87ae016a12dc58304e107460e8856a83fb07446a781fd0792359210bc1d1042e096c6a8432d865a0d222afc55f0691158e19685628b5b157c2b145ab9f5a3eea2d4cfab1f75169e7d68fb88b4b3eac7dc45a39f223e7a2d0cf911f39167e7b382568b3b3d147ad459b9e8e3d622cccf451eb1165e78c8f308b2b3bc478345939de63c1a2c8cef31e11163e1288edc83cb394c0f2458d9caa07922c5ce2b1c7d16267148e3e8b0f38ac72045859bfe38522b7ce011c2d07fe0ff8dee8adb07fc6f6400b9bda002c6eb456b9a9e085a0e8c56b03a234b22b5cd291a7d07b680681ec8acf402c0f6424da01a4042121d00b202107860f08dd4845f07846e941ff83c2002c6ec41e383fe36fa0f0c567045e093412181e303c236222b3c1ff1b8515960ff8dc083db403c0f642eba0020baa1a4cff10691158e7f7834889233fb424845619fd61242196cfc70659157e7e2832c877f3f0c1df43cf9f820efa1dccfbf0771095e7b9825684ab3dc412a43199ede0c641e78f7886330c647c1455d9e6e156e79085599e1e155e77c84379dc60f4e1de8ece84a33a7c128424b9d3a092a123ce9b048d0f4674b8240877b093c1e883d31d2a0ef475243d387a63aca1e8c3d11d81079673281e4847b398c11e421f9cc2087a1eace5d041d093e2aa824f07aa396c21b8e6a87ab0f5473c45559c8a153e718854d9c36152670385419bea0f666ef82459b9208ee0ab8db8842f358c0fe41578792055c122823b1b06358410b415782ae36b21e4cd4d04b734a469d41d59986075210accc103a907b612d81ed042a406a0f6c1ed2045096e12d83c9042a40621e4c1ed2041) (q (ReplayFast.packedGroup 6 0x1b7c7c6473f8dbe3e3a39ec819175d1cee5d380eb006e030a240c48115720c122a9c55317611ce63c9878f030d1cce5d587130eee074a187cbb5030e1164412830e8e5f08440aa81788e4b03045ea80be8ccb20ac332471b89ee315c27a44c196461302168c2d117551c4615182a902e912ee5db872d16a612ea387c62106851c360a783fa8e132d44357876c8e0f2dec2de47059f6a3edc1a98fa31f491c0611482068dfb2194377c9b9133504f636c8fa9027a16ac2b183cf0d930bac2b083110d911bb63b38c4d0ec91bae37383df15411b9e425885102f91b8638d8baa8adb213c553446794ba119c5da422f956a2aaa0ffc6db0ada07fc0d58dc683ff08bc0ff46df9f1210047c546db9afe1b6c6bf811f1b011b6e5d984fd1b011b6656d8fd48d9b07545d3462d8c5a2eba364d01303d917c62f88bae8d8f08b432e46c5804e009405f404f82a6013a361c1550d83133424b46bf974e084401880ba8d7b054c2734045808a00bc27746bb94ee29d40c344df89be133c55246b991820dc414846b796a227b458d46b59abe03c46ae413f827e1422109c17d0d26079c5d5817d06ca084a324cbaf0c9109fe32886af04fe079a330c9a10cc1013e02784e68d672de44f08b1a8277056c09d84f884fb094c346827d15b622ea355cbb7120a1a72273c03109dd05765d9818709ce204c0ae889e8d3b2edc5a986008283056c0a084f68d37133c24b45b397561dd42d9469997561dd434a83a08d2f20c452946919132050444b445d82fa079c34e845c822312e4088853a8d1b09e4129468b806a13ba09fc13f0a2514be298852e8d1308440aa82048d0f0a440c38813113d1a1609086fa8983276c26046578a9614ba079c4d1089e13e40798186842b0d6c211400b8422002a0b4cfa90b5618bc09ecfb51f6e0bec7d08fa48017002c30e839902d204f429f82070bd608541148ba8842b2b6c1a88bb1042a2d4c07b86568d033e947d9467f9c5a1e0c71741fd9a7207f210acba904522d4c33a41d5842a00fc0ea467d85221832338ced51dd106ae6ed81ab1bb9195e2e0844f0bb2061a31ec62b05d903de07b8bb08c57233c30b45f5857a1bd222ec1dd0c790bbe352850902421be2137cbb507ba3024224400b801604f4108820704522ea20e8cf971f49002e5d7816900162c9c5d5400b82d219c432b813d0cfa3c345d88f330d022b6c00540c7975e20645cf826e801717ac3258bb5075a2ebc2f582111cae37cc2ad85f3176617d46db8e1907260804222867f1ffa3e5422e8fa305f60eb47658baf0c5a390c3418dc7045e37a46fe81e31b9e37946fd8e13001615bc712858703ca163c2c18ef705663ef43298f1d07620e8c6938f891eba2eac701844d1c1a38ec7108e4f1c6e08f4725824b043e3b6412385931daa0c6c77785991e06167c78b85a11e5616947a08f551ec609547c78f991f4e3ed41e7855f05d6090c2b3831109220ee47d98fa51f2e3e3418c8f5f1ea23cf47938f151dfe0f541e8862b05de176422186f10dea0f5c35880b1018e0cfc22381d51abe09043318d4903a1192e1f086af0c951a0e6ed870b1bb91a061e38ba88cff2d4c5d8467d842214fa32bc1691756195c2fc8b531761195e32b8bb08cf7381470646798d461be408d876e8cef2c0457f8aa08ce319c40b48baf164e2eaa33ac6a30eda046c37c46738062172a338c671119e185c5d846718ce22eac32b8bb08ce305a45d585f916a62ec2337c9f90cc919b671687871c5d19ae05a80e282171dac08587648cd30cd407a83568ccf205c55a85fe8ccb202c2994663844608c4228413d82d204f45d58bb116a62ebc59386010c460e4c1e38ba88cc3206406241bf856a0abc0ba413d827a233c30b8bb0837b06f40df81748cbf22fc62e88c08cbb08440a482048cb7376c3818ddc8cb32ed47d182fb0b4a3e9c7da862e8aa72d3c2a98bb485330a645d846539ed6156c7b6462d9d22206474940f78c42137407b876a827b04f40b48bb116a6194c300445188a218b232bc55b06410b4e5d989e1156a1a541694655807e02f2329cbaf164e2eaa300c4af18fe130209ecbb102d207045d58b530bf22b6c09e83510732156c300413d976204f431082ec8ca31abc56983e10c9702b437c46158ee61852324c811113e056c19a46478d2a296c25b45cf8eea173a322c81703b5190e307817c8c830b4405d463f82260e8231ac635175118f60be868f09d518ee1b2839e8c6b08b406e46158ef22f0a308cf411ea9180e06680af0df501f603e84f08bf73d547b145f59b02047c6bf458381220234057838a80a301442c1427b84f6094a27fc3ad072a0aa415183e8889f2ec441184f902b6231214cc299050a1372034c06917810bb614881871046231214ccbb1187218843014169976e05a41d68399072a18741a882a905460fa414c808d01220bb45db82a905460fa4108853e85db182c2f58adb0bb20e2a0b4c16917550a665d88bb705520a8c1f4852316c22ebc5d585f50c42180c2fd8ba884ff189c3b24169976213fc31a84a90bc2184430e855b07460ec45d7827f06a20e4c15a82af02d20a8449e821109ea080c30a84f1029e05d20b4c52316c212a42f08baf0be62ecc035821107f6080403a8ba90452088c3b28bc10d621abc2558bb508da113c223827705ae13b40b58169035e) (ReplayFast.packedGroup 6 0x1b6e5d789a106691b365548c6b154d18b656989d9154d13ae36a84ea87830f041d1839682a305640a88286848b00c41224517843e38dc725450d8a42145c10144718a1a014a18cc4710fc108f608c841e826304c408a420f8e7e0c6436d862d0d9a083c7b0421f8e7e087a0f2c73f0b0e389c0f28e3b0b1e393c2ca823d06361d042cc8eed0b3e3c0c2d28f170fd6194a1e8c73f07a120de39f823c8b1b1cfc2c648358e7e0792419cadb03ce2ab2417cfa1176a1e147d381690b563e5c3298f9506a63ed2415c04d09dd18d65d480550c6920864f2879c8cf738ec21a844d0cf513f6102832b09f903d607a8921123e056a40fcab91406100420f46ff97622d6c31384fa8cf31a9437f86f88ceb19e461c86748f6721943d947598faa1d640be86a90edd20765d8882312c20cca40dcef511c23bda40cce391c060f5a233cf931f2d119623384649013249449084b6900f2194401c5df117520065da851318ee14923ffcfa1085e3e8a23acfaf1f6229ac23a46bb823e107a2c5c091013617c2232c4650d750afe5d882850b16188415f4727812e1d82391c7230e4e05f230bc5830c2d1ff635684ea8d6f1c6435b42cb976a136c16544b5976e27845bc84b48e7f396410e8e5683c31cfc0f087fb1b9d07860f08de88ff7376c6ee8bf71b8d11d67d784751f611fe65688bb48fef2eac59284b8803712dc63b8354802b006c00a81808feb0e743f9c3b107462f0213ac27504a50b2e5da854b05951fc642d85fc835306a40d28bc089f72ec42688c6d09f51fbe1a883928fdb0fa41f983e28fd73cac7da8f411f4e1fa67aa87bd0ea51f9e6db83bd1bca379c0d58dc704811f96108832b865608123f0c111030d1f7e0f386f08f7320cc5d8478f976a1abc56985128b172ec41428187104e13e21dfcfb3077d12d647d8b230969161e2c585871c5a38bc7128bff1c31168e5d98b2506a912d65db84ad18a612d22d0c78f176d095e12b85a2848f095c2d0421f843e091a39fc1e11bd5168e39f85a28f0b1cfc7cd425186323d347b0424b849618b41288ede8e97092c76d474184963b6218cc3190e8109567b282548cdf2d845d8421d843a2e9a07fc3650f71021e04380fe85df0bbc5da41cb8dc2072a332c8f30e9507ce0f98bb48aa7152c2a94629909619922f5c8570cdd13fe5fe84fe8b9b215c31444778d9e17aa156c5790b99058e1568162882b2ed42a58414871f01343c241b79f5e3ec41c781b688eb11dc23a471b8e362eba1f8c8f907e10d8e2bd836315ea0da2044c2d101110ef62b283bc894f1c5c25347db846608a437647d7902e2ad444b47d186a226e41cc421384262eaa3e5c1c90d3a2eaa257cb27095d1f265a984ae8f8f1c84256433386662ec2260cbb711e62d3c26047c1831205f23decf6304a91ee60be81e70d521c543ce469d8d3a2eda3d9c5df0b811a764798b270e321a723d4cbb111e62d4c26e479191e61e423cec69309d518063008bb68f27209c32881868f172d6c3c58bb48f2307743a5478f895213c41f9478d846608123a5cb270e321d2a1f9c3f307ea05d23c5cb6116a6149c1f38bb6894f183c2534789878e0e723c3cba901c22f6c071459f8b3e16823c2c14b09cd1e0e1a98bb48efb08ec36f833f0356371a3b1cbb1088a2eba3b0cba901c22f74191475f9ea21d6e3a08f5f06311d66395872902f917ee7a085fb04a91d5e17d832917690bfe17f8ee08eab3bd460a8ef68e8b193c32683408e731b544f88aa0851f20c414745e18ed631043b444558bc22eaa095cbb508aa04ac13741f395a207ca392c14f02a605d2224c725174d03fe132860881f3114407c80ff06b5110670c844d1c4238da10bcba71a72085a032c44100ca1122379c6a515ba1bcc62386f6859b189c39882cc8d23240c483817c894f241c31384a6844303b4077822104d110d671e84351c32388233fc8990d22180c0c3466d89de05d2231c67f0cda061a0dbc4631781042e71687391c5d027e085876b013e0d0a0d9c1b3036e2f0223ac45708ea2ed40c28a690e891d4e39f8f9889c71f1455d84e28ea32ed4267844888cb119452e8bb48e9f193c326817c8e9b1cb43a5cb5316351d2602480de8d771aec00181848e8f1c845938b1a867b2ebc4d0833c8e8b000c0c34743905a14ca27ec2330ed9009e0f7802701b9047e08f84fd17651c1677f843082b7227c062815a8db3205c55a889f0be6056e0ad81868aa72edc2a98bb1120a12ba015c0bb005602f20dcc57d0d1105ee6ed8ddd036206e40c2404182f201040bd43dd8d621abc1ee462f81da03bc5e0424582a605e210bc1fd042e1ad46a44169848a1b640b4424597661b647d485ab0e0a18ba0eac6db1b8e2e9c0ea8d391b6e091232cc6d90cb1194e36c862e8abf1b642af459f8ca6167a1dcc6d907710c6632983188acb1b6c2b243d18c5a0f42123c62d048d092e316824a8b1f18b42c741e38db6078a0abc6cd0db6055a0f0c6db03c10f6636d86cd07b10d2636d86cd0691093e36686db049d0f2636d86cd07911b7e36d86cd048908ee36d86cd0475085e36d86cd042d07f636d86cd03f90a6e36d86cd0536388a2c2c1ff0b0915be0ff856e8b5b1b642d6432d8db20cb22b1c6d90ac50efe36c83be879f1b641e745a38dbe168a2d0c6df0b410956329825484af194c7b482568e83)))) (q (q (ReplayFast.packedGroup 6 0x18dc329479d93b20e7a275c9d909d62b44625822e89d72b441cf44d5880211ee1cf8bb285cb0a14176818705223174408851484c32ed440184d50cb211ec431826117022ec44dc88310c6224cc467864f0e8a1d3c5d5871f09d60a44142862105c91ab6356879c82c701340b1465993de18a2300c53b0a7208744714485902e2ad432c447b9006135442784d3098609843008bb5174e120c23d8487090a2b945d88831175624e44018601055a2e9a49cc71316b62ea43878943176a2d6c4188ae506a224e41cb893f011e1a9c49385dd10020464211493f87620e8c0c68ba9109e2b9414880f511822ecc2f1893e92870b7431884fb0bc6233c14882a10bba1a9c49385cf1002109c11985350a6218bc191493f823201bc034862f127708940f7493986a20e4c5d486a1871e0a1a2eec5dd176513ae34786a109d50dbe1b782948bbb2ce42ee4927976a1a9c53585248d6f2c9c35b402d806600b2401c2610c02200c3ea86e117621b3c5da8ae5038219d417386390c962d6c15085e3057e0d440fa80dc90072e9c5da860104c2200c5d88ba917561f5449347f18ba21fc249bc455105e12a408c8286924f26843678489090a2b94424821104161abc3258b5b124d24ce4d08859133524c659b8b31178524be3e186ba925b0a1c1c9492b872a0e5c143830109cd03d61d68ab51672122c234860f107203d2494cbb3102e2ad459c8354900709843678601176a2b9440181f50faa18e432585e3175607043708bb103962d6c17382bf05420d4406e4803974e12142448211041608cc13086cf176a2b945d88803174e18044248ba890071abc3258b5b1752200c1d98bab124f08cc3ed87130c4217e4492c5f1121730cc190480397622ed4243848515ca0e5c423835110051d1e1d88bc08d8f27b45bd8b4f0e8d09865d3848504c21b1c5d4479392162eca32cc695144509fe2a0854884c32e9c1088601176a120c23d8489090a2b940dc87e507f62eac11986e10d5e2ec45ad81cb04c218144928455084e244c0c3865104fe2a7c54c84fd90161d0a130cbb50d5e1b8424284891756121c5728b5b03960b9c27e86051752189c1308a990cb2079a130cb5b0c961e4c30f832104c21282492cbb505ce189c5ad86af13b22004492882d03cd24965da82e70c42248e5da8b5b0f261e3a490c7150e2e05f248ec9650e3518065db8bb50c0227b45bd87c71755180648e86e10c0124765d38489090a0fea300cbb716a2239430047c7976e2c9c3e3491b90b22ab2489cbb5104e244a48cc7dd00112456433817c922729a42924911902e0dca387cbb112ca1c3a1dfcc45077d243e5d9818708b2043c1be490d8e322eaa474c8e91769208636586a91041242e2f985dc911720c4445490986ba04e2412c3df104923b62ef80fe901f03fc2ef87de8273203c4f1813891d7203c09c41058b4a1d4c0824825956a213c556470b9b6e1df21dfc09101362092082cfa71f2e3ed47d283bf0209170e5d988150b851c0e381870b030d20965da84590a3a0cbc41286a7030d23a65ad81f291cf0f0c1cb48e5964e2eaa2a2c8f3105a17aa297c5450a5d010e01780428a272ed4289817c91c7047c0bf48e191162ed246fc7770eea17c246ec78d03951fbe4dc87ee91b71154133842b084d2366534818691af235c0c3480390622ed45d886ff16b61e3c54b8803068121be5db85310a8614f22b0c561062121b65db85310a8a14aa435c5310a6a2f02417c4551672107a32cc82d0f1d085e693821688cf21bc417416990de1e140b4865908cd1df64358d270ef9083e436886b1a4e083a0f2c86d10de079246ac86f02d104f6437813c83ab349c43581d491a721bc32c465390de194a2a4c86d0a91165e4368596863721b418d41579a4e055a1eccd2710d60f621a4cd2710d60d22127cd27049d0f26693886b07911b7e693886b0dbd07f669381fc867f21ac19f429b90d6349c14d458590d616120ffc86b03fe37fc70b42eb90de0baa188c86f062122fe4368f14917b21ac6fe48b990d637ea458c86d1e2d0c5e3678ab516f6278442783168a270d043568512915f0a4432f46bb83a61aea454c18d050d2296213842b0a79228e2ec88af11620a141994375976a2d6c4ec88310a390a561ba829505c1010e02184ee91432edc29e8bfb0951224e5ae84fa828704440a148918146176a447c3c70725187e3ba861e911b04641f1488b96b61e3a35dc53b0a5a115435d4035806a20aa444c287095101a6211806900df107c03784228d932ecc5db85310a7a01b4213410590de158c36440fd81fa04141aa48879c7238141eb45a38d26168a43ac3d710e710dc10f4871807a04642598178824f205c36d4117824e045c1f147558eaa3b82437cffb0cde3ff2436cbaf1e162ec447b8f0c8adf21ac6fe856e886b389c21a463f824618fa435cdf10dc237ca434c3ad0729219e04185df10851f865db87e10a4521161d6884490cb1d4c7d3428b85160cd22e1cbb314b213920acc1590b85110e22183d090bf2094460485b84520802424c22902aa08442bb820a87370e6c6098398908f0f1c1cb4845878e0e6a11dcd271752352c35a823a90870d7432f484186760e4a41fcd27042d20667078e21103120f63a08eec907718bc06f483990ae21740be47e1983e0da239fc10103091c7e38e871f02f9) (q (ReplayFast.packedGroup 6 0x10241708b4509f1087e35c865f05ba1f3c3ee887d10ee24f410f82e0886f11cc32f421f966224d205ccbb1109e06547ae8bb515ca0bf439c806f1dc21b1c7f48bb709d63e5432c883108622e9c2228db703c6078445e856f1f7a386422687130b1227d404081890dd608445d48d4b13ae1ad40fe87e71c0622e47088e0d1a7210d4220877d0b1a39441eb8837086e092c10f85950e963bb478188b10b2e15e40a4822d081e0fa419b84ff1d963b547748eff117e3cb42cd859f1eba3c747938f431eaa1ef4233875b1ea23ccc79e406f97620bf45da86c7176e2e9c1798303060e01bc2378b810b020e4c19c83371752211c06f80b9062511be037830706060bcc5d882fd176a1b1c5db884f174e065423786c70af22eda237c39306720cdc5d4884701be02e4189c1c1056d06564d086ee80df0c1c18182f317620bf45da86c7176e13ac5d986591062213c5d38ae516b61c4c4fa81890dae0c4c5c085810726086c3878339050e0fcc08c83c100de06544eb406f95ca256c2a28ab909c21324037431385fa2b945d88bb50cb220c438989f50dae0624183830305e61b1c5db84eb1766213c5d38493154a10044eb8ab909c2132418982fd17622ed43638579176d0c4e10d84a106261bf414383c1023201be037886c832b06245db8bb3043613242708bdf08022ea41e3806d06720cdc143814702321fb4092cba91766065409281ef01da03bc317846f04d101b65d483c7176e2ecc10d861d074621b4298842100da14f2436cba90c5e24ec5e0419792ce065a41dc3df10722a92189cba9078e1b24189472b81da03bc317898d08df21ac237842085e32ea431780e080e71cac31387d505cd01a65d9886d17520f1c5db8a0b043601a40338ba90a460e4c03982f110751d265d480eb0e91283e10882b68cf31f3c33c4a0d94ca067a505cba9078e0ce40e2807b0c3a0e4c05a82f101bd1cd62e885fc80d32ea41e3861d0fc20e4c1d1807305e206fc06f811901da01a22a2c7d505df2ed45ad82ee86cf2edc5bd85450e6a0d9a503c6d50dae274a31bcfa1176a116431b47358e6a0f7c249427384e6094a501c65f0c62178c1a880dc806b0aa401a49fd8386071438849f78ba6197a4facbb516b6144c304c6270c1127ce0a5814702e9211614e83ad108a306c42349e78af227541054035829600d239dcb5b0faa1cea48ccb551231275e3678b5b0faa1abc31c86ed0bbe189c1a0461b8c361822445c88b17691f7e5ad87d50d5e1f7c37649d19c6e21ca28ac28508b214540c347eb91621faa4e4c1c10452103a17ecbb105fa1a745d542fd974e0bf41a68ba893372ecc55a881706a9225644e8c651129242e22a842091d326e431842fd97620bf45da89ed0d5e23a2177c2ef12450bf65d58ba7176e15e45da89d713b23e547f48f331c863e845d884451b6e078c0f088bd0ade2b947de8ba916b61abc2268d4b121607f43f388b91c2627240e383e91c060a1c706884f1e3a266c200862305fa094a4cdcee10c56274421889e71eba13fc4cd49c9976a2edc2bc86af13de08445ad89f313e22b9410082330fb6272431c86270682028c24e48c7919e1764463490b84222d6c0c481530682242c10449f38da627ae0f382091217189c3ed458b9216162a4f4cb31033d279e7d88329144e1c3a4edc1210a49275e5da8bb10d5e23a24eac579038e188c143839293a720e427e817c93a320c44dc88070dfe0d024e7c9b9100d273639283f8939708a40e08200902b15e440a49c984661f6c3efc6270fbd216e4ec8bb2902b070442d478f976a2d6c41689ef0f1d145641388150a291cee35786ec842b0b4422480e91766190439d816f02e208524e3c26b0e3527163f388b893873c0445f49bf8ea6234a4d2c2d10891114622889a48f8f10041f387c6856f1c9415b49bd81de26f2438c211029e21c24decbb307ce21ac02949b7889a38da4d9c97f175126c612b8168931f3d444c749a98e221a2a4d2c86b08432ecc2138beb084106ce0d981848a6b11541ab4313975213842648bdf0c5e0c4a10dc4b10a6a086a282c22d0415086e1d8821b0a090b5601e84b3075a1c4416a498d976603b4077898d04d1268e150826901c118de1948f950c6d1e4e5d98b390f25267e40888c9113926761a084928f8f2edc5bd87c68fbf05f405387de93373b2c0f2462d956a18b22dac72504050df62da837c93272edc0e085790fc10c3e050809101360c3a4c8cb8110c625c23c2c7851f4d0836106820a8d5b1c54356441d8846307c20e48d79dea3bdc40d88d6931f09543a9498d823a01a2382c8bf0e09261e774896a845f1004117402f806205d200ac02f002a13ba4c0c19d1b8d25fe15a804e92fb07744bdc1e7092508be1f3822f176525e67aa8f270f7a3cf412b875f02d125de727883692eb379445c4971954a31e4550496f861a37724b5ceff117d25a601f803d112d256e5538c4b15550f4655a89d907a2312c55344eb909e13aa4acc18b107113ce3538a5b0d2a1dd42794957867e383a40fc493103e2a924aac33f07ad254e55c8aa489230ee4188c4910621254676b8ee8858b079c162494d87ae110a4a1ceff117e3c9a49fcddb1bba05ec0c78702910f383c70c84411c42221a49cce4b043d238e19f8e0f1c410f464ec822e87930f241e8480385a20d5a31bc5a50ea6) (ReplayFast.packedGroup 6 0x1b4c10282330396002c2ae897f006218ac33c8285019e11a41cc41df8d6a11347218ab51f7a18b41828fe91a9607541eb84430b1e0ca42cd87ec82772e9c0278bb10af22eac7018ba91b6e078c0f081ff1c22161c22682011302373c108853f046616d41fd86d31c862ad42228ae51f7a1ad440a884f1c3218b41828aa71c4a100441f8e3b0a4609044bb8f3316c20a5c1258e0d088224e43a587f11672205c55a89991312260c5b58b75094e25a41b2867901e204ec1d686410aa904ee44b889f014604ec0ef838b12ca1d1a3f8cf5d0fe200f420580cf0cf11fc67658ed51dde0edc2c883670b321f7c2c7844307ae07546a547ed9eba3c747938f431eaa1ef412b81690eb63d447998f3c81972eac0e381c9042200f427f83ad0e2219e419b8287072e1c9406584ee8fcf1fc414247df9fd20ca47a08f550f7a095c0b4875b1ea23cf47938f1c8e8f184c3108502887710f421d85228e57308c254472397562ce449a85b312ca1b62381c9e3042d141610881490a090d7e078835e8dfb07f412046f393b21abc5ad88310d2e1c3c22c46ef9dda1b6e78182fc8b6b0cdc19c85b4841f3ba44b583290b363c9c7a08f3d1eaa3d4412a820f13611a867768f0306ce166436d404f95ca013c42786cf12e108be3508394817700f41d680ba8273211c1118746809f15e45d8806915ca2e9c10886ef07f608145d5823302722b9410886ef040a08cc5d583fb038e188c06881cb0de62164117843707f2013c5d446f381ea24aa09cc84f1672072c09c862b0c1e0a1438d46ef8da6213c4b8466d875a084401e86d308ee08140e380c9019e1c4433683370739042e4b589c31036150408584428dd7095412b413981a20d744b8813903cd1b6e77482fd12d63d044bc46b38eb605a2356cbab1c0611344a64679818602f4168848a8c371cac5d945eb976a2d6c418880080830104135445188a22eca043c829010d179e32f80a90c1917963a781948b571ee41a5459787520b845988b49033d06d66ed81b51bb9163e1ea843112d5163632681948adf064c134456988aa014a2a2c0e901da03ac4de453d93421b6c27ccc330a01138636a890907bd13264b78dda88e71c9410444659f5e11947d8446f96a61aca233cddb0e06377222ec287081510de19b868c849716341254435906a092a1f1c58d0b1d0bae41a858e849b0bac126424385d6090a1b3c8b10b2d0ca64588f2c85fb22c479541e183c222f215bce51106d0a5e6f388b8852b26841a889af0731087e391845c84371b5c10f421791e223aa0fcc1c1109102060408866824b0f940a6849f0d3503562b4821a81a7277c35640d18e2a2082043c8ff0bd5015e2f1805680df1ee40fc406d868205f407f80b90e2a047c3fe406997562e9c5728bb1176a0bf4037836700d203440538ba900da217432f8db703c607842b788bd042e1f9c45c8e130b0e352c69c86b50efa383c21a858d010a02040418fa10f7e1b1c7f48f1d1192233c2188ee11c1e0f447ca8f5d088a3ef441d888510fa21dc76585e70b1e0254701859506520f4c18d89b71ca220dc3a08eed1e0622c4795859b0b3e16943298fb51f4e1d4c3de8f551e663d02038c03701d6069c023807080db2ec45728bb505fa15e40434069975601bc17e80d1174e2b945d88bb506ce021c036885d07a22ecc0c486c70af2282c1f9806880db01bc17e80d115ca2ec40698bab174e2b945d88bb505fa01bc1b3808701a215e442e83d10dae062404280830d8e1f7c3df84e117be13245d9821b17520f1c5728493080201b41438119028e049440f850b07c5034e5d580a7176a20c416e89c110ba197c5ad80850102020c389846710762adc21b87ad0b9d034617e806f0f7e2eac6db81e303c215bc45e82fd00de2b945d88bb508e6085c3f388b91c26161c6a58ba717521ad469c877d1c1e10d42c680d301aa03440c584eb1f2a20c4427843108de0d9c0438fa10d8e0adc77084f909262a942008ab9156e380c1e989b71ca220dc1258595052a0bf45728bb1176a15e404342958a7a0d44318829709a22d5414a892f05c114f67708fe917523d742228fbd1e3a0c6c79985990b3e15147768f0311623cac7a08f550f7a1d4c7d385ab0ca63ed4315853c8a8b1d0476583ad08160e5c19b89fd141d14f67d88329144a25941a144f985fa1eec03742b797620bf45da86c700de2b942398ba7031613ac2378367010e1b3c249840100d20bf45728bb1176a15e40434069975208440e082b7066e01a2239c341140e124a237cbb517622d6c57282fd106219640398512883b0d044e94367970221643a2864f0c9a1ce44e9406f80de2eaa10fc5df0faa18e2043cbb713da0d9a037cae517622ed417e8ba700de021c10f846f0d8e2edc5728b6d16ee312c156841c88df1c4c233cbb516da2ddc4188b5b08de10dc2e786a70f9a119a237c08110cd119e2928a6505c110de46488cf050a061c30286130f9a1c6c59882e0883b0204427862b10ce177c24e88c9119a21fc43c85e70cf21bcc1708409023604845a289e8843f2b945d88bb505fa1964418871f13e902e620e8bb2810f01bc5d882fd176a1b1c5db8ba715ca02e4156884f0e721b3c5528087010206242ef8436810f2ac455b86cf109e20c432c817d0e3e183c30d80870542087c2f185e506a218c431e89190cf2))) (q (ReplayFast.packedGroup 6 0x982088c2a10f0d04061f4850481830ae43e7403b8bbe1d62017c261176200ec26689b9109a00bc5d584170af203045d3804f17561ddc3098bb10c422594281818f005e00ec0888579042205545d9849f07da0dec1fd81010a16014a060c81b01822e9a088c02f0076013c2bc8bb104c22ecc24f8bab174e0fac344823303962122083cbab0eea1c54347853881830fac3448233039500be01d804f176200bc08381f117660fb424f8bab082e0e340a8837b0d9e09845c08859174e133425f84cb03860a1c0ca8ba90062139c2a280c10bc602f4168865f06e208740d687dd0f460dbc35d4107805e013c01d8bb103e22ecc1f6849f1756105c42689b9071a05441308ba7099a12fc26581c31752151440d8287106a063c0218568805f15e4027803b176209845d38bb307da127c5d581f1077e0cf42a58239082e21345d489b9099612fc2a280d502861b3c2448b811266070c08382330f2a0444168844907460ddc22880df01c208642f180990cf209f4017410786e2178c06f837708920b4408386f9021e046c29c42398dc21c84291414387da2eac1df808f109a26841bf83870472112406f8b7f05a2178c0ca8143020e1e543cc82ce867b13344268bb307da2eac1df84170ba907c65d5841703e2133413041f1906e21344dc881b0c2625943bb8621170224cc19e81f10c9e1d62424cbb307da105c2668821109a17520efc29103bd070e0e18130807700ec130482d964e24da1dfc455164e228201dcba7099612fc0278bb307da15e406a8ba910922ea45d884cd009e2ecc1f6849f1756105c2bc882d02a20ce4427884b08aa2cdc59888db105e108401d8559050e1b3c27380430bc60d6c32f818f11920efc1c5484b809e2ecc24f84cd109e132c25f8ba90a8a2ec45d58417106a07e441b484983720fac11181c7039211442ac83a311cd20de3ea871300b520d62f282910cbe176414283210e36156c4d2482d809e15e45d98ba9082e0fb424f8bab099a20840fc882c9067178c1508322905b2ec43ea8713109e016c2eac5e505221752410c455164e2292027c04f002e133c1304801815222723f8c84b10a21f9a3e7c3e907f5005e0278483174e005a394cb390bc913be2268872802f013c00b84ee8cf30b4406144ef83f22ea21dfc7dd0f9e0b8200bc04f04c22e9c02b804f0af22eac59c84cd0996105c5d883bf0672179400b87d50e26016c14884ef10a6156440d865f031a26d44e085df0bb20c841728285030e26b45368a710e3618545e1860f0f8605f429689ff042d13be59c8bb10bca1f54389805b0522213c33c4017866e0ce40a881b907f608440e383e90ab200c427384ef002d0efe2668417077e06e40aa823307f61b84427800a8cf3206c32f83510bb2128419046698c0a206a1dfcbb1167217943ea8bb10e26016c59c8291077e214c2ea43bf8faa2ec4389805b07260e541a8848b1036183c1df45e58c2624722eac81b0cbe0a543f8415b8cd2056c19a43bf8faa2ec442586e70b8e1ca435486f10cea228a12acf5104a9015e0278057099e098215fc74b1dd908fe7a9825480af015c5d841c5838a01ea0efc5d91181015e02b8ba7009e15e40ef8bab0b76213455a8b810b9a20cc4f285e484730e342ea828c83bf05543f24057809e105c5d5805704722eac02b87130faa2ce440b804f082e13340ef8bb084732ec45da87130faa0efc02d8073057d077e42689a11372208402dc6a30eea077a02bcbab174e013c20b857900ae05541fd81b904662ce440b8417099a20b45d84057902e200429e40178cf2017400b823900ae016c11f44ef806213bc0648678900308440aa8bb50d5e080c34486e104662ec45ad82e712822002416c84d134226e40e58821903617a64b285e890370a4440d82ec903f25840e58291030e206e2ec865e8ffb09c40be476f98721dba3f8c5d906411fb64148758819b033437b47e782fa16c41aac69306a916ce1f4821104150f4e1e989b688531a642d9821d05a210a22b3c5c70ace05f2391c5b30509159e2ef87d507c10efe5da873b16b61abc4a78800857f2ed45ad87d50d5e0afc400864b105a171a121c2430acd0c3e5da83bf061d1bce352852482f705ec4ba46b38db63d02336cf551ea21ef4359453f850a13dc309860f052224520efc76f187217e2065ced5088224e2027c04f01962e040348c4b156a2b945d885790f421edc3df8bab16721824427895b080227941b2847d0d32077c148808083bf2e9c0c48b3901ea1cd430e8187050a0cdc19c8287000a1c6c1f48725022e0b442248269175104ee62e870e8197013c5d88ae500d215e45d3813b17522eac2268db703c607847018e11038238647128e3b03fe162472189770496071c2228fbd069a371c6e780cb1756034459c81c90dc2084440b8ab51332260c4ca8b6b16ea25a433c81df156a205c4b48bab094e2ce410883ad0cda190436689350b661f9c1b241df913e1c8c320846901ea258c0e587d305c1032e7ae883f04820a5c706844112721d2c42780cb1d963b54777859103be14841438f1d1e663fa44bf8ee10c5610c437986a083bf390c5d5844d1b6e078c0f08e031c22070470c8e251c7625dc1a68dc71b9e20fc12082971c1a110449c874b03fe162412580cb1d963b547778591076e0d9c4278b3903921b84108844503be) (q (ReplayFast.packedGroup 6 0x38ec1f18595063616642cf88d30ea61ef47aa8f4105fa3c0c7768741056e11047018e0c819b2ecc1f38521028501b67f4843b11a5014e30585d90199011609c8211009e046c0348bb10af201b40a884d7098a011426284d704222ecc06a83e71756304415a82d9055e188c1bf83f9105a081c1088bb307ce2eac5d48223042a186c22881970e3501160b78bb307ce10dc108833906f61c941fd87cf0a1600c4022802b00a505be03c820704362ea20a8c11b00da21644d081390422013c0348bab176215e44dc817b03e2054419c83370e4a23741fd4151809e2ecc08d806907ce2eac2bc8bb1027201b44d08859137205ec0f88775042220840b78f1d1756113470c8db703c607847018e111c4a38ec0ff85891c8625dc1258ee1086216546e38dcf0cb625d4706844112721d2c7768f0306ce046c5d8804f00d211145728fbd0af2072c02d81510e320eb47f4843b1d963ccc5d48d4b1daa1ad469c820e84372ecc06a83e70f120e8c111845080f32ecc1f38437098a135c06a81c907d21c9435e80590602114403c87f482df2ecc1f38bab10420d3c119820104122ea437081c90e4a09d4129842d0172047c0b7826b0a7107c63158bb307ce2eac572881b0216063c19c83370e4a0c843e784551752010c029417b90b218ac4d08bb307ce2eac572838d06fe0e1c410810b02a21a8c5d983e717561dd4108834f046608041048ba90dc21b4c10a8539023e043c21186f708a6178c134831e82a302544dc89a104222ecc1f381cb00b60fec23b87150e2e1ecc0be8ba9101608541ab410b97660f9c5d58821064101b60278bb3023601a41f381390af201b4179843703c901b67ae804f1766046c03483e71756113470c8db703c607847018e111c4a38ec0ff85890272390c4bb824b0422371c6e78bb1088a3ef47ca85791dc210c42ca806d1e3a0c6c085865b12ea383422089390e963bb478182fd0b36167c0a88233040208240e381c902a61c94144828704a63ccc765842d087e3b54210817b0d41042e0278bb3023601a41f38bab089a38646db81e303c2380c7088e251c7607fc2c481391c8625dc1258ee1086216542bc806d1e3a0c6c5d8884f0c563d741088dc71b9e11147de8f951a9607f479982410b320a5c2cf8e0d088224e43a58eed1e060bf47a08f550f7a1d4c0858339066e1c941fd850d0285016610882050f9e016433941e5860e0c0c35e8393067227320bdc50f1fd1050e2858fe9084210bc469410b90420e544d7832080db3d74036804f1766046c03483e71756113470c8db703c607847018e111c4a38ec0ff85890272390c4bb824b1dc210c42ca8dc71b9e196c4ba8e0d088224e43a58eed1e060d9c050884f04220d3c5d8844515ca3ef47ca85791e3a0bf42cd859f02a208cc3e987e3040208245d48d4b038e0724369815303fa1c4414382411d96208419f8ed507ae3ba4221810b0a823c9c2a48f430a9e3d547a887bd0eb61d4c7cb88d51fd20c142878ab71562108420f840908a605bc4e3406d82362ec4427862b027208440278bb300d20f9c5d5857900da08cc10082091752071c0a982871042050a036c04f1766046c03483e71c062eac226813900da046c5d8884f0c5610c47708f5d0422390c6db81e303c238446e38dcf009e2ecc03482fb07ce11145728fbd1f2a15e40ff86d308ee081437081c7039208cc00587110a42142c7658f331e3a3fa421087ff08ae114c0f282e51c1a063c0bd406d9762213c31582851c3236dc0f181e11c22389471d81ff0b12390c4bb824b1dc210c42ca8f5d1b8e373c2228ae51f7a3e542bc8f1d06362ea46a581fd04820a5c706844112721d2c7768f0305fa166c2cf8f331e823d543de875303e210bc32c863910622d6c2ef806d068507c64698fe911ca1c6441a800b01d203ac23841518422016c0e587191fd216d4799843b1e821fa44694143850a1c6c190855b042901b6313806c8273213c2bc804f02362ec403481510286131426b8bb307ce2eac41b86cf01aa2b941838303027226e45c089330b1a2ea4327861b01c60a8440e821b13721f5446385d9105207c4378421b850a187c3f6833282730c0c5d983e7060e131426b80d50782114403f8ba90c3604e40f741f18d521d3a0e1c4dd18ba0d0a0a1c11b1762013c5d9806907ce2eac41b87d50e261b3c572814313722e0440d8933154a163430987770c4218143278ab70d762d645a487590f8620a40d6414382362ec4572804f176601a41f38ba9175620dc3ea86cf0c2e05441a7857902860c8422a8c33105e208446d84210be204641438453031e06140fd8042835b0b84462415182362ec40278bb300d20f9c5d588370faa1b3c572857905e6185c0d689a102a106b608d8bb115ca013c5d9806907ce0bcc3ea86cf0c2e2eac41b8579028605461428bab0e260d3c5d9832108aa30cc41084210be2237c35d837908a6063c3108503043a1cfa0a1cf5d02362ec4034804f17662eac0a18ae50faa1b3c30b8ee1086220dc2268e191b6e078c0f08e031c22389471d81ff0b12371c6e784451f7a3e542bc8d391752352c11d86b503aa0a5c799815118ae239438389f913f614fa0a8c3d7110e3fa443982b70e96092c77685931e060d9c2cc859f11a61d4c3de8f551e820bf478e41438d9e10bc32c821b00e601b208dc02f099e) (ReplayFast.packedGroup 6 0x1aa41324077890e0e4a036cba9008a01b43898baa80db005457280451d9601b403b86cf08623b846db81e303c207fc6e38dcf107e090414b8e130b0e3864712867b07c616544278fbd1fd21f545d58e031c1a110415b87411dda3c0c1b38bb11e66111447a88ef0cea16647ae80fb1756213c3678971167218ec3d080cb010103ee5d98f950b3e3c7417e8f411eaa1ef43a988d316b60b9c4a48196819711f41484079880201e203bc06d002a015c0228bb1174e2eac4278713106e0cec47780f9042231b40aa84cb097e30843ea8ae5175601dc07d881715ca2ce403b81c9038e15641ca87ef135e032c40d40fb8392071c5d9855910de127c06a87ef1782208431e8197000e11f44a58b5916921f140d640f987460f0c1cc40cb8c260dca03bc4cb097e2b9407d820b0a8619bc11181970fe61f42036c01511e62ec202bc015176e23cc5d8404581f215e400a80f9008a2e9c108803d075a032c05e4045802a01dc07c8b0d0676036457285790272011421c80570da21b2c1328bb0808b005407c80fd0af2011407e80770dc2005407c8b0d0af22ec4218833b0a4623c42228f3302723ef421d8f5d1d963fa406c8e4315ca36dc0f18e1903c207fc770806d109e18ac770843103ce11147de8ecb1c8636dc0f18dc71b9e38640f081ff0c76020446484630b120bac2ca883f04820a5c7098e251c7625dc3a08eed1e060d9c2cc87df12d63ba476a8939175611047018e0c80db2ecc7ca8bab1c063c742268e110b1238941758e3b0b2a25dc18d87410b323bb42cf806c827315e4370815507f62e9a07ec01511de2ec202bc6e10fc20da42918bb308aa100440b8ab501fa015a087c7e109aa148a07dcc210aee148a07cc015176e23cc5d8407781f215e45d38077007a005407c8211075a02f4065c33b019623bc5d840cb89fe102c10080cf175101e61f3847a80ef03e42bc80f915ca005403b840118420f9c5d9839f0da21b2c1328bb080ef36dc0f18dc71b9e20fc12082971c3207847098e250cf607fc2c38e4312ee092c76587410862164c07c8ba7002a043c5d88f3300f22e9c76588f300ee0cec4278ae5099a121c0dc83eb0fde08cc5d581970396252c5b08c39075618f42e486130eee177c29c80fb04c901de7de84451eba10c47218ae51dc23bb4781836700ee3ef447888f503ce1e7477088f31fd211142188ecb1c862eac7018e0d088224e476a86a11e3901de78e8bab1c060bf470680cb00ed043e00a88ef176103e600a8bb711e62ec2036c43d11a61d4c3de84310d663d5202cc233040101161798303108100be48088ff16162c144bd40179c1a110200ac017002a01b45db8ba70271005e1308068802b01140368bb7002e2ecc2598ecb0af201645d8802f1f7a00542228e431756113470c8db703c607847018e111c4a38ec4bb874103fe16241758f1d1b8e373c41f8241052e383422089391daa0edc77782fd0b220c6c03bcba7176e390c78e8f5d086201e47ca859b0b3e2e9c7f48ee11dd225ac0f68f271eaa1ef43a98ba91a96235435a81d51f2e05ec03b407984fa0bcc0f240778eb615047a885490a9d01b60368077174e04e203bcae5176200bc0368059008a15e455c8015174e01e41088ae501f214844278077060901e603c83fa81f31c645d540798da6213c240407780161b4c3c6406d97621a745d54059802e0c72022c059008a2e9a02ccbb10d3a2eaa02bc839072100be017869d175500ae41b8834802b08e402b8bb3049a0f9c2bc8fbd15ca2ec42228db703c6371c6e78e1903c207fc4d08859174e0114107883f09562fac55c84b31c8609047658211052e384c71285870cf60bac4bb8741002a084442c8ae516a62de418281f10da611dc398850d040a2eac1198077094e016c302898b175218f4311821a802b3c745d58e031c1a110449c8ed5076e3bbc17e85910636166c02c8bab174e08445d983e708aa108421582670a4e07240e3838d06f60cdc143872500620054015835a80b30b6402b8bab0af23c745d984b31d96390c55c8ba710b226847ca84450bca1924233833f02f6163c79381ed1eaa091c0368059038e2e9c168807906f61afc143407995ca0b3c0e4898904222ecc1f3881b1752064c0e58233040a05c4392821504d60dfc13a40598dc207245ba8b6b13122e9c10880571766035442c89a107ce15e4572810f00b215e4572850b059e043a02cc4d704fa188c21083e90e4a01e4018805906f603e405e42d9954a1b4c23b82050dc208cc02d83210c5609f41f489b280db084479985b51e7a263c03642cf8c4601e2087c4f512c62eac2f2862b103e206c46f87d30a7210241708113021e14a2004c9bb16b21f8c004427d855e10da126cbb10d3a2eaa02bc057096908e65d8802f176e243447286aa841f00bc0228ab90d9e050a0f8caab060a1b440ee41ed9e663d020cbc05b0cd104fe284813f0bee061a0bdce190d5905be4b4864082a309340f64139823601a409c84d70d9e013c5d980450962019c55c83e715ca15e417983070606213c5528b810782114403f8ba90c5e088c0f7414390b22e0455241399756046c0228ab90d9e2b940278bb30966213c5528b811eba0c147f48bb10ada10c47708f1d1d9636dc0f18dc71b9e38642228fbd1f2a15e40f081ff089a275c2c48f33107e090414b8e131c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x14b401f849d0205013e5d5871311ea23c41ef8aa511de2ed40bd87af013900ae5d381b9009e2ecc0158ba9066e00540a48211020200c40c885ca819b1d04377402b974e2b9403b8019157200bc4ad80d90372013c5d88bb3096600ac7ae8ba91dc210c47658e191b6e078c0f081ff175611342c48e031c22389471d83e30b2a3ccc2588f95002a1364200844500ce3ef40d580f908a2069410c80ed044a09243bd81111fd23c7418d85990b3e033446987530f7a3d547a082fd1e063bb43a082b7088238344ba883f077903363898b5b106228f4066876906a20a8416e85e306450446389895b16f62d4c18289f913f620ec31386090f4a1daa066c71316b628f4088876880571b3c0a14025976a27641874019974e06e400c833b00ee2b940178015004a00ac26d8bb5019a00644778bb0819b0f444298393078e2ea2015cae5005e01dc00c8025019a213c5d883d1002a06e4799802b1eba3ef40f68ae5005e01dc00c8025019a2ec447888f507be18ec5d48189002a06e419d83ad072a0a8c08041ed975610c47708ecb1b6e078c0f081ff035634e441f83bd12ea384c2c38e191c4a19ec1f18595088a07b419f823a83db3b2c40c82b70e82113476584311fd2380c1eb88731daa1a8478e41e597562ce423e8699052227dc1764171807e25a43068917119e232418c810b8f421e6c26f40cd91f223f4045c3df132100965d48e191b6e078c0f081ff002a06e45d5844d0b122b9401787131f2a2ecc00c833b00ee3ef40d580251fd2022c7ae80d501f2033426d84c709b20f9c43784511dc2151470181a91e3a08641128431049238443bd8e251c7620fc1de89751c1a110415b824b0b2a0c6c5d88f33088a16642cf810b17622d6c1dd410b91a61d4c3de8f551e820bf47818eed0e823b2c07dc03d075a02f2066c08b0372006419d8ba915ca00bc00a8bab019a0f1c1c982b5055e0402066cbb1176a0cec427871302f61f5404ecb5b0c0a173c148865f0c62028c2e98351030e102c1cc8811135e2272045c01911de2ec2044c7cd0ed900ae48088ff07be065a012c90111fe0f7c0b84019974e005403b80d909b610c477081b9009e2eac2268e191b6e078c0f08e031c22389471d81ff0b1206ac69c883f077a25d47068441056e092c2ca80191eba3e545d884451f7a3c7418d8ba900563ccc2cc859f004a0cfc11d402b9752005406c84c709b206e4027854509b62eac5d9884f15ca00bc1f38bb1104200aa012cbab089a380c26d8ee11f2a38641eb88730e963bb478182fd1e823d543de8753019a1412010cb7b0f21006606c81b9009e2eac00a802f1762136c5d3886313422ea407d8bb307ce13645d48ba7098e035430d837f070e11243c38021004a02240458019013903ee1c78101106e18ac19b810a80ef06e408d801500ee127c55c84a508f22eac5d984cf176a205c59c8647067603ec4778bb081f70e4c1a88395135e2ec463688f111ea20c41b987e70fe2176c2e9841080ef06e408d833b005e005407d8bb3174e0054427848303ca06e408d833b0d92035403b81b9023623bc5d8407780ee0d442678bb509a6130c5d4861b07862ec45e08b5b106208942ed883309f503ee2678bb515ca276440b8ab503da01dc1a8884f090e133c5da8ae501f60e544d78bb105ee05ec418889083db2e0447c88fd104907960dc811b11e62ec20dccbab0d3a2ec20d6cba71a7208ea0cec6e10401065e5858b05154105ee5da88f111ea2d6c418851282e32c2c582849281830aec060413f9e060d9a09acf3d0cd90366130806880772eac1ec803a805f00bc5d580cb8af21a745d8403b889a110a017c015033a19745d34015805e00542bc8bb711e62ec2017c02f00761c4c5d5403b802a00ec01786e100b203645da8ae10d5e2eac38c8715176e0cec06580d903ce1e3c5d840cb87c204d402c8bb517561abc4ec8bb116b6032c177413597661f845af81350bbe05f2065c6210dd9011640b8896805f005401d8bb515c200bc3ea86cf176223c447a8b5b008a27c42b34057976a27b402b402f82e215e4017801502e204fc01d8bb515c2032c00a88ef1761032e19d80cb00b213fc5d340cb976a0f8406589f11762177c13240cb976a01145ad8bb0805f05c42bc802e808b2ed4357864b0eca01143b6402f802a05c401780cb002a23bc5d840cb97520f1c1798840805f3b2c7218bab089a38646db81e303c2380c7088e251c7625dc3a081ff0b120bac0b8813f00762ed457086af002a371c6e78ee108623bb46a585931e0607f41b38241052e383422089391daa3ba44b5832902f63d74017803b176a2b8409f8bab002a2ec45ad884f019608cc0dc8ba6805f3ef4017879d109e3fa47ca8bb11e66111447888f516b620c43158f410b323d5429285130b3e1ef40408637075218843b4417b802a23bc5d84171802a2edc4798bb0827f005436886cb04ca2ec209cc1c9040103f6770843104fd015e5da8b510d5e0ba4384864b008b039c09f403b80ae15e4022803b0e262eaa036c219017900ee036801500ae00ec5d888ef06762ea41e3840a81f7121c5d383ad072900ee02287d515ca00545d58bb111e223d42e3884f007501b6036801500ae0cec1798303176223bc1c9403b8cea032c4a58c39128e206c16e87770075032e0cb8605128a252435c87650bbe) (ReplayFast.packedGroup 6 0x61a1f0c9ef07c110f6119822d0ca1005e0e08bab1c06005a21dc6e10e420a3221cc6a90faa187c1e6440382a61f920bdc9e102f5070e0e18bb0840b08cc3ea820487a72ec4142882311de0b7a1c7c1c711190dfe0fc8ba886db1814148429f894a0a7a173c2e70c422d6c35786750c96061c22c882714a50a7e14f86c0845f3864226887482f72c941e940a7814e2eba093cac515ae1852053cbb11756049c0538bb50afa1a7409282b917520a045d341278afa08bc5d987bf02f6049c19b836d175105ee0bd8bb086db2e9c140c101044f0aec1c74127814e2ed41178baf17661ed43cf8ba917562ce434c847d175e2eac59c83f7102e2e9c28281c70392089c1408997130a1b64093422f97522e9c5d7822f0676029c5da83f70afa2ecc3da879f0a0a2eac0e381c91672089c34c847d102e0a044778bb08503156455a8395109e0a4411c889e845f2ebc5db88f31761089e25282810845029e1b68577014e07041138ba6814f08bc5d387bb06da15dc5d48bab1766034c21c81c9038e2ec44188559071e04040008ad10e9e0a1c5d787ef06fe0b7437f80a702f908be1b684390392071c2ac836d0aee2ec4418843d06da0fb424f84390392071c5d88b5b0f6a1eb42bb8ba91756173c3028831152e1d1454089f10ab22e9c117838f080608e41d68287175e0ed43f786ff0416174c21d443d824a238221dc8cf052510e61b68577175214145d3436d976e27b43df836d175d0fbe0ba83ef111901164d08044886f2e042de412b976a152c1f3812a885f1c941fd409d93da2b44550406f852211643538a5280bf017c04e806e82772ec4310896516a623cc09d87a8885b21843814369976e1cac1b4442b8bc61a2a211c14d0d35107e148829283c707846db81e285870eb4161428b85162eba07ac0f5175d09d613a8baa83cb0a740f2410b82162eba14dc6df0535077e04781de883b306c2da4417920a11ba130cb39090905ce0b9826085ef277417b42ef82aa0bba091c10d02450656477819481f703ec5d3407987ee01e203fc29f00fd00562528014817702ec5d3441191ea1822206c5e5175d0fe63948bae87c323c427e43d991e61b1a093c127175d0f4e5db84bd18e612b21e6c76f0ed908de1198236834b06945d74051856a014213ec3fd04f90f0611c83cc87772ecc7ca89be837b14f45d74131855e0ad40de82af037e1c94098434f869e08621d5c6e108aa2bf425441f183e20eaa1dbc6e103e22c0c29143b387da17ba1c8c3ef0bdd0dfe2be837e870f2ea41e38055004d086e1f2857d0566086a1bfc2b3111d0dae56d88ae86cf177c56d82dc86330c645da42f385e62a921a4c40107da0f9c3fc856c86872ec45ad862109f50cf632f80a30c1905ee5db817b18f612ea18cc27705950c3e30a87130b5d0c2655a836a860f0c8c0f78bb105420d445a9890509a10c0e4b6897317850ba64ec82e8860307c45a9852285ef20343a1421584d2088410a4219976a08640c242df976226e419941eb93720b7a049c133046a07aa03ec09300f908f611e8bb28517102414542f398fa2a8a177c6d305d32b4c36642d99c1a389c33d42cf842211ca163c9b910c620c445d417f957205fa0bcc11f043a00fc0bc429b907e15946e789751c1e0a6c4db8baa858726bc0ad42a38d26190a141c6e7042d09d61a484ee849f2ea46a586b5049d09863bf855681fb3b2c07e425b88020f9c4cd424d975e23f42dd423987662e9a11bc2a101b908965d888311125086e24f86c284330d6c10ac277089506564268194841f15d4061420b84ca1072100c26905421d820f8cb61176107b618d859883cb0eb41438788837308dc22f412382461dbc2fb41b78f9a10220d2c8ef165a258c0934191964e0c820c0cbb116b61c3a0bdcbb70e5a1f22063cbb70e4212ba04ec09d018d05c647785e8828b19342534111976a3e8c17d868082170c8414284f88207103422540d988d613b2065c76718a21da2061c2b30c65027612d828280ff12942014077975203a4393406980aa0f1c468830880cf27843a6404f9c0638341e98baa805f38dc15b402b87be267200cc1450309005655c84b310b6256a003c00701962eaa003c84f174e00645728077157200bc4ad8015000e136c5da8bb100d227c413288ef03720cec0c48ba9078e0e4c1578100800f01dc00c802f176206e400a802b000e2ecc7c98ae51572256c4ec88f506ca2ea47de8bab11de2e9c59c8713176a0cec55c806715ca205c027807f07620e641a8810b03c901fe7708bab089a38646db81e303c2380c7088e251c7607fc2c481ab107e0ef44ba8e0d08820adc12584310b2a3b2c3a08eed1e060d9c5d388ef067603e43898bb509b23e8c7ae88f31fd231b42228f3302e216642cf809d00fe06dc2d286531e3a1faa04ecba70c5e2f0410c80c3017a0b441d98372809f0b0c1638394800f2e9c5d8802b11e62b9403b8019157200bc4ad840103720cec00a84b3009e21bc26c8bab0e2612c447a88f107be2a945b68b7711de31b4033809d140a28045048ba90c5e03e45e081a9000e086411282490b2e1dec32289170a7102765728015005e00640338bb1005606e419d88ef09622eac03b8ab9009e1364479895b080221bc3898beb11ea23c41ef8aa5175218bc07c84510352086411282490ef6052408587bf0302)) (q (ReplayFast.packedGroup 6 0xa7442983ad0b7a10dc2c0839906a22ec414785df175e2eac21687fc810715e40418bb0805700ac2bc871105520a1c14e89fd075a2ec4041c7d1051e2ea42f1870100f6026405980e480571c441548287175e0a741538ad10316214c1d6802b0e220aa41438baf053a0a9c568818b13fa214c1d68083010a1b5c04e851906a20e14087822517620a8431884f1110a21ec4408bab05a20d241df82a48a330a9c36b829d15a2214c29388850a3220c45d8452785e6050c293402b8682256c442802b10a60d443188bb080572ec41f08631005626e4293c581073114662ef88c081e726e4079450d835625d227bcbaf167213da284c9cf1761140e02a86f089fb205c4d0889e89f326e4483895c86df26e41b744f59c4200ba141c28302f907f60fe8975052e1fec37e44ef89a2373c14b84e99b6e1bf2258c5850961134e26384d50b0e13342694215842a2ed20abc4d102ad0bf678282fc86533c1419444e59e060ca2271c74b1ddd0cfe3a0833e89bf1d0477741e383c6384226ec1e31c2507fe0f181fe83c3078470844d583c2384a263c1e103fd0f5e3be83d6897f1df470743bd907e0ef221cc83f0ac907f60fe83bc88570aa4215429b8e3a10e213ac29b04e9030660980c081b7036c5d84217842e2eba25ec8fb097912e614e84c6890f121c5d44441966a138a1c7c3f5071d0f4e05083d283bf11045da4147811a077a08ac14702290bb631082ec80bf018c02f43e190ae0f82208c71708210bde42a890305ed00ce01985790a0a040419b84fe8963161c258432b84220caa16cc4bf1c8612e4709843512ee380c16c44d392ee10d2258c4b10869057e56d839e806700cc0af82a9105513460fe8564899b3864226847a897307fc7098586892b2ea46a586b502ad123639e837288df23cc5d843318faa0cc208ac12f0229117e10880ba87773e542cd859f0bf60eea05fc55b017d070e159884681b7259406d81c287df0b845e18ac9118903ce1d080f281131f64044415982b20fba023c047064d106e2a8845e80ef2ea41148076842f2ce4488413793ba085c09b8628874311bc45d436f909a206a176c6130eee259428141038206094a14ac5ff02b5047e46785e6803f007c24a82bb057215fc10e8bab17621e8410183e90d39007e5d5801f0e2613445db849505760ae42bf87cf174d007e00f84d1176e2eac59c849505760ae42bf853b023e044c3e78ba682272ddc5b6836e803f13445db8bab16722a4c2bf8613003e0a545bb8b6d023e0dbc14883a10226098214acba7092a0aec15c87ce803f2eac5d384d1176e125415d82b90afe1cdc3e78bab05660a9c5428a8d15362ddc5b68bb10e061c7c00f833c823f2e9c2688bb71756125415d82b90afe1f3c3898bab023e184c3078a9b150a15fc2688bb715262a341768261052a2ec208fcba7057615fc268848d152613345db8bab1672047c4cd84b908360464370888889a32eac153881708fe125415d82b9150a2a6c2bf8b7b09a22dec24a857f174e2eac59c83fb0dc211f434c829089a3183444f89af174e084401f864107f61f3c39786e1176e047c3fb44cd97562ce4153847f150a2a6c26687190e5e00fc23e86990cf913365d58b39102e125415d82b915262a145468a9b0afe2edc3e78b7716da13345d582b3054e2a145468a9b0d2a1344309829117621c0c19e82a289a30a9c2bf8a9b151a2a1424a82b905762edc3e782b309a22eac34a87330521134630684d10152197c5d844d185660a9c5d88bab0d261a5459c8817067a0a1413284f6899b288c00f84cd17561c4c17644cd8e2612e200fcbab06de007a176cbab0c26183c5db8b390c7e2ec414ac2a7102e227c30682b305761c0c32f833d015205f4176818d050e0a5200fcbab16721c4c1d0401d803a007c06f44cb92d6270c3aa8540898f0eb43c44057976a2b4c02b42cb976a09e416544c390a60acc1488631176105ce148829315ba17642db408982e6022417044bf83c220fc2b244bd96f21ada25dc2a70aea125a1b0c2b306c1031e5db88f3018d12d61d6829d108d0cae0aa832a89630b644bb44af9c060b62090c121021a1bda256c2390c3906de1e687d9036d0836111820c894f1c2c1eb449d8b8a226222ec5a317650d1e4188add100d09ce1398f48867f16442c987551dd9013e0278ba88483380c16c423b878e12720eac83f0481013e41f89c5009e08ec6a58ba70d6a07520b9c8cd119605cc1a38556847736dc4e2804f03560cfc5d38d39047500d601a845c893b06fc028892c89271ddc1e64489909e206a176c84f05d9121e02a83c701b912161e389d489072ecc4098a59045d005e72180171271118603c888a856f005c15b422f88c22eca027cbab1c06013c0e0822e865f0424090832e8037006c5d94335975e23bc19a4481976a146463e852488f7389471d447988661092239ca6f14e62f0a184c859061111c6385894c834f3b842188986813b2dec1ef809c83432ad448d4177823e05da025c04b034e0682237c0af1189019e5bd806688d7061c30f86210ee110de431843688c3139461f84e886071b54069417b82f62eda139c3031e9502761ae809c84b30964139445b8cde2d4c295429f87ee0a7a110c22108b61184317446391860a4c2d540e78eda039c3b2444b91e62eba220ca6b0de510fe30f82850e8e) (q (ReplayFast.packedGroup 6 0x7e00f8bae82db227c44e816d0b8a0c3c0f986270591058e5d888310e26130400983ad054e058c1448067031a1bfc568835d117502265d88023175e15fc38984c1002620c414b881703b62ec438984c113b220c42bf80130f4e1eac06984110dce0a0c2fe8ab515a223045b6801f024a02220edc2b103b61c4c5ad8605086e0ac428a881710a60a5432f89c1136a2b2451f81f3157626b406241db856e0d4425081da856f1bfc14982dd0dce2a3c06942b196b610dc1b6429596b610dc30284c280472e040118ba90afe2ec425a80c30386156c5d78b3911ee205c04e83b3156a2a6c549829480472ec404e82b1176a2e042bf8bb1156a213c5468a93175e2ce440b801f023e04942ff8023050a197c14883f90c260cec312821685632ed45d88297013907ce38981f283d71ba40f5424d8dae08da120c04f0a0908f64dc884d083d08de34885cd02f908be5d883b30139083e11e8bb28417071c08a41d59c32113427a40e795b6197a066cecb1dc210c406640899766205c38989d903aa08bc5168a3114ae022407341f5976609345d788171672268455a836505620a5200acb6f0029077e3ec82e083ab2ecc59c85c308b20df20e6c4e503aa0ca208bc3ff022d06863678adb12e105ee367830a82d30a4442f8186827b04f42bd88d4815f3b8415f80ae82973b5c7748704826b2ebc14284ba815f1b6c21840a980262ec404ecbb70e4205ea045c44d1c32255c71089d11c062552037c0af100100b621b8237039d00564d3844080272ad40118303002627642818ba7175200b40378015013a2eba037c1c3041e0ecc19d851b1762120c5d780f507f202a448784f2805b13ac01140158026140c5d38ba9005a071c0f240138a0607045d780230606140c3708015174e004c0198ba8802b2ad44278817054a2b444ec8bb1081220c45ad820b067a01bc45383428027008c5d3809d01162b444318015007a0eb400980af11d22ec2045cad107e20a5c04581451761009626a8241056d008e5d7850303822ec4011842d014e104447640239e3a2e9c0128ba90a062ec40d08ecb1a7210e424a850d089a135412082b7098e38642c483e3067e05a47de84df1fd211147998439098e3864226858909aa09041f182b7067e0c6c2cc8ba908623d742f18e030296383471089d11daa04d44b58ee91dc207d40e38023111d05a67de8f330862213c55a84df1fd2111459c8f5d0dc20cec78e84cb06363b842cc883d0db63d047aa87bd04ae05a43ad8f511e7a3c9c4b58ee9009e3b520d0c025174e00cc5d441359e66077c7938f4106be04d20a5ce03174e2ea435a8d4b1c3234e46db83d6804b2ebc012809d90b22ad402280a3102e268444f8b811156229c04e89e513c61d3c0e6409d97021b8c0d0402d829600b2012cbb5052e027405580ad09de2ec40a28024813b140c5d38ba9007a2ce437083ad08522ec41e9809d030d10265d88b5b106223d431386ff0302073c4538514804b2ec44778b810ba6218c21684e106ca022c1d285d711662b5c559840905bd004e59c87130852009430f81870c26004a281cba70a0a2ea214bc4cf07ee0a5a054c0a9015e205c03f88950ab6070c5d4433593420cd2065c7130c421ddc06544ef8f861f343b98536854b02bc15244df96f6278433244cb916e22b445a88450c8a0ccc306891f01521c8a25dc60f11ea1c6a252cb81093b1d3c0ca4297829a0a5a24bc2670c4209b20e6c1cd1265123e2658f2688bf373c286443796b6173a179c7b70f620bca0bdcb7b02f507ce30a83cc821304244ed410d976a20c4568851d021a07ca20bc7b10f6e2a821eac44d005d0ef64f7871e87670acc2ba83b280472ea41e38023037d0ed64b583288047008c06e4191975e23cc0c8438b964a105a0dcc547079606e21c2ced503bd00ae015828883bf138c0ef435595a21ce2158cbb3167223f40e6836506a908f61fa823c83a707240e382b0810b1f643e68930808f2ea404b80e90645004e5d58b3903a6021429c4011802600445d48269008d0d8e20086d3091e2a821afcbb11e66111479e8f551ea21baa1a4c8ef06410c962a38543178106460c88bae858f2b4416343158daa2a8a17eced509bd0bb62f18502817f0b4405f42ab839611aa154ced707a90a96054889a81e703cc5d841af88be2e9a06cc1af01b1055e35a81570a1a0adc2824297894a12ea147cdb700f508966e384ee83bf1b6c17e81d58eaa3ba20bbcba9078e1d220a0cba901320154134832481cb15dc1f6849681971dac37280ca81670a4424e83b481072ed429281df11b101ee1de8975052e1fec0ea406786a20c5460d839680572ec45d782a9050e00ac5da854b13fa020c03383ad06c62ea404e808300ce1ebc03d409d97561c4c23e835f05d901ee4fe82a9050e1c445d7829d00562ed42a5808300ce2dec3f08bb3085a0eb45c0839906a2312c5d5818b10a60ab456d85c10bbe03fa033c0830d9e00ac5da854b13fa0aa4143809d175600f4041802b176a1c444fe82a9050e062c153829d10a62ea403d8099175e0b445d8846f164e02cc5d587210a96024c033877b176614ec29c84b3010902ce56d85bd03ba177c040814102761f541c5409d8a4610041554085843a05da041c815175100ae38882a9050e0a744fe83ad01060a9c0158bb313b21c440c582a9050e) (ReplayFast.packedGroup 6 0x38646a584d1098e11342c480331d9636dc0fe84d5099a0f8c2188ee10b2a2ec401a883115a2213c5d783d91fd22d6c00f8ba9088a3d740098f9500d23ccc0418ba900262ecc09282b90501020e7d08d39035a055c045883d1daa04fc0d38599039a167c7a08f550f7a3c747938f3d1ea21d6c0828faf0e761abc3158621010501a670c8d4b09a2131c226858900663b2c6db81fd09aa13341f184311dc216545d78bb1006a0f645d484451eba004c7ca8fbd1a7206b40ab808b107a3b5409f81a7039a166c2cf8fe91eba3e545d98f1d1e4e3d0c7aa87bd0ea604f47cb875b1ea23ccc79e40358af22ed45d48013176600d409282b9050100d65d48069066e00d4028810080d32ea401a83c700a20e4c1578100806b00cc00f8baf1eba380c7998e191a961344263844d0b123b2c6db81fd09aa13341f184311dc216547de801317662ed417d8fa317522ec42228f951c1a0754120883d1daa04fc0d38599039a167c7a085a51eaa1ef43a98fa71f6a0f3c196815106220ee40888f970eb63d4479e8f271e3900ce0198ba8803f2ea400f83c7006a0212016cb5b005900d65d8863505421cea00fce0300263e547ae80351e662ec45d784451e3a3b842188e191a961344263844d0b12007c7658ba91b6e07f426a84cd07c6165418d85990b3e0cdc5bd8fe90b0238340ea8241019a3b547a081a71eaa3c9c3de8f3d0ea63d443ad8f9711aa0a047de40359c0616045d88baf010a01a41a8839300263e547ae8f1d1dc210c470c8d4b09a2131c2268589003e3b2c6db81fd09aa13341f185950636111479985990b3e2dec7f48ba91c1a075412080cd1daa3d040d38f551e4e1ef479e87531ea21d6c7cb88d51f7a089c15c8100803f02145bb8b6d0b022ea45d7801317620eb4422883100d20d444da801f07320b0447b8181176220c4568884f16b62ecc259803502320fd410780b90a1604542df89270d620a4448984810cbe061c5308a67015602b42778bc280d320c44278b5b16ee2db43898068810b3c745bd8fe90b02352c2688ba9175e3d740098bb3176a021419c83371e66380c0f084cd0066082c140823b1f7a0272042c5811752021444786230a0902166a584d1010a004c5d9858116f62ed470181e1099a2ec45d78ba907ce3c747f48f5d0a0a082c3e580a91f7a3ccc04e40a9893e1564211409d9dc210c470c8d4b09a2131c22685891d960f8c2ca831b00262ea45d884450776033469c8156810b00cc5d440698c6213ec1a181130562232c46682910eba06dc3e68085141a0fba009c01309d601a2044c5ff02b901a65d8809d175215e405483c701a61c4c5d780c7102e2ad40288b39176a2ec404e84a101c201a45d78bb100262e04044406987262104034828706ae25a40c6860f107101a61e384a1102e2ad426d805116720e4c420828706ae0634307883901ea227c0c9869900d2087413b826a81c30f1c2508817156a1e241cb88f710b225a4214815a81a72ec404e8579175202a415780511762040404e40cb976a088426d8215025209ba063cbb1015202745d485791762027414e83ad00a21e2419b81008153004c054884f03410226216849d028a279404440c38636166a054cbb1013a0ab43ea87130b0202a40098c4b175e2ce45d88837109e0dac0af862b026a18141fc8365128e252c1b3408b8356022a044c86317022ad418a824d074901fe5da83fd0595019e05a80e0803f26e40334013976202741568bb1002615d404e401380262ea200ac9650c260fe410b88f70959004e5d78013045e0acc5d8801f00ca0f1c03f8baf002605345d8801f00ca0a7c1fb82b30d362ae41e38817045e2ce4389884f002a070c42082c308d2122c3ea86950246202203fcbb516b6032c03f84a1109e1e4a03fc05100fe10140f240139762007c5d7806500262ea2032cbb716a6031a009cbaf17620194418884f0026259430983f9042e23dc1e0834280272ec45d780650026022400f88170186058c55a8ad10bd6047c353816881872ce447789a10bd22d6c0a28195047a193c27985b1065d022641889d9052e213c55a8ad11176047c460808907f2259430988f70782085a044c45904c20a42032cbb1175e2ce400f8713176a133c1fb814d102e0a5c4278ab50152005404487c50186233c1d480d3012a063c1fc862112ca184c09a88f111ee085c2ad887f072a11fc1ef85390c021a4c0d1826507b61e5403240d3976a2ec43898baf1672205c55a80a901121f1406188cb0f86089c148869501a612dc09282b9020101961e6826d0d620192069c1230fb211ca061c21d029a2ed414b884f0cbe183444f803f0ab626ac24c8641017a030c0768bb5109e089c26781b907ee126c2518221064a118c3a883c1025e0a1a061c179024e14e2044cbaf16721c4c23e884f176202a4044401596721c4c5d888ef1342051400a8195066a13f40ad864f119a0ea40db869f046d022641b836a8047214c4268394803f2ea45d8802316b62e042bf8713175e130400f82b3096a0f1c06180510942032c19c839115361e4a00fc57f00461c4c5d88baf0982004c5ad8b8102c6205c09b801f02da2ebc0118713176213042bf801301121e9c3e687ab01a610445468b6d06ea210c52b81de82db10dc30282b10a2a213c38982b110620a4c4608351138226d456484a102d9)))) (q (q (ReplayFast.packedGroup 6 0x208c36e82cd03ce0774402853283cb2ebc34e8bb081db2b6c076837083c3213c56d837106d5077e18b81df0da61f920efc9e115b60c5c195839e833b1c643ba819300b62d4c1198ba90bc20f1c4d1409f806a0eb4434839706760d4440e40399e3a25dc12580c703da02bc30887bd04ae2554221819d00fe027c01c41db83820a320ecc0d9075610320a3cbaf0e262b743578b5b10621cec1e682b101b2051c3b9877905f211ac17289b51382252452f8931075e0c820eac6e10f620fea0e9cbaf081a0a4432f85d9050a0c8405f871a82fb2ebc2378b27081a0a4440d865f0bb2177c0c8813502fa22a41e041cd975e184c4b2837280470a440aa82110afa0e6c1ca87d100460ae415d881b0b6629f406786550c19070e5d78777092e10320ddcba90d6a352c7018274820f1a9408341b982da12b40c840f3920a03ca0dbc7b3024906d656d86171882014a0cecf1d12ee02bc03f80a882db06745d74157976a2d6c3c78157058e222c418834112421764313816d09f106b609c82ce806f00dc5d741ab8aee0fac0a58688818b0314085403b8076054206fc57701be074c1f541a99a9600ce6db803282e708140b941a3956a08444ec82ef0345067e55a88591672067a0d3c0c50d0d068e0088ad313b21abc17b8b5b1752080c0c682050dc20b9a0d0cbaf10b207d449484b70da2028c5448120814f2764053419f9342205c044416597521bb40f982a101c60bb40b28096833b26841a441719672268440b8170809b390c4bb8e030099066e1ad81058a02041438d418d8da627aa0c0c6830b16119a0bccba916b61abc31080d90fb60672073cf951766235c3ab80e682e7072c101416d839e0a1207bc0d90d5e2b7441881730d2e0be453280f705c1032e77082bf0195027e04f8f9482d30a3c26e413d827a13720b1c7d30515057e3c0819e82bb0ef420b415793720d1a065c0cb086100e63de8f3d04ae1d7c2d2878500710546154848e829b08fc00f87630171050633889430281052e5ad86af0dc208cc21e82aa829322d42ef85128287177c49041419e7a1d7c069407f9dc201fa069cbb31f2a007e05580d30116090c0418137003e0bec7d081d0827f2ce418e82668267187c0c386a30ee104be094812f0485039e36d80e6803b04cc36d86110f7a095c4a889431e7a1d7c3c285a90116090c0418137003a007a073c5a50c22022c3de824310ca04dc04140a99e7a02a43de886500e2022c1218083003e039c0e8404789ae08ac023413d844a134422f401f9f6e007a042cfb5010904de7da801e82673b5c271412f9f7a1242045cfbd011504a67de855e813b04fc04e40cb827e166204bc2330336025a02cc7130195003e3ea8058801b003c006400996ea0022093c4b1018d002656c8008824b2ec44dc844f01e6061c414892101b1048e4778840823f1234003411588de27845918b7b0e99044e56d842d101d04466ed8ddd036a06ea083c63f0a49041639e890a82032dac17040f78fa60ac2076c5df043d039e3b1875e81c32b4442782911405037e24f83e50d8501a64f080de803b01a400e40338066388206fcb7906110226062808881b318843bb85e081972d6c35787d508d5029e52d8260813f01a47c940978bc61bea049c5e3058902363678ab1158e050a03fc14b1e4d01c605685a906a63e8a036c09b011a2ec45a982e30c4203dc62e809e80d30bec3c14063976a27b4445405591a22312026c1e3099900460088baf0d3a2ec2025c8710e21011e1e28573083500e67de80d8806f23bc085401f9f7a0f3a00ecf9303a1004e1d6871107390046008834d175100465d7801f176200445c080a7032900460098ba9002208b41c340139752007c4318bb1175e23bc5c0801101d2063c0098bb3003a025c19387870bc60e0c1c48377058e11245da82d100721f1c21d83bf0aa6024c34e80e7008e0a440ca8001020e1d3a00ecbaf003e2ec40a28b81032a193c070401197622ebc34e80111762007c5c08baf10c60d5400cc3e1094900465d4801f17622ebc477801317662ed43e38019046a04cc2a5801109b601fc0958319043205044f9804a8023004c5d9801f176200645d788ef176a1f1c4318bb3176a152c09986071752013401b807101d6004400e81d907060e241e183cb06ee195c036886a809b2ecc06a89b9009a2ed42a581330c0e2ea411a88ef06b610541a58ae509b21ee419988bb050a178c0c9818500c610842bc85310c5e037c191830707060764146401997522ec45d7801f00262ecc4778bb50f8e1c4c080822d176a2ea426d8069078e015406a848703de0a8407580ed01de032c3378543064a17840d484ab0ef6066400c410197622ebc00f81451702065432780e1976226e442c8713106e1f5456d881b0c421ddc3ac81eb079901365da854b00060d6c20a834b15ca1ee41d04047975208d42b5804d008d03660458fb504860f3c04140d38b5202b417d8fa081573e5c05540c79dc2165421840b99ea20942056c7530b4d02ae3a98fa881533d0c7ab409d9e821672048c1ff0b11022e7f485ac810b3fa42b140839fd2158200ac015175d003600689a880f71c641c540698ae206e2032c4ab01b101460a7838e806b02441e9403380f612fa00fc01f176e2dec5d88065175d007e1568ba9003e01441e3822d029208444f3401f8af2) (q (ReplayFast.packedGroup 6 0x1f5430b81e5003a043c2a581e9176a038404d80588063071404c8066803f177c44183da803b2b6c38389f902f9004e0fd8155109e1b3c56d81df07a2097c087400d9762213c00880070d9e07941088ba913722e045d788ef001a2ec45d788ef000e2e044dc884f00221b3c56d81fb06c606d41808298801b27240da8035050a0a6c16f88290e9e0652003c1e51dc2084472181dd1c3211340488053003a1b4c23b81d5009e0824102804d038e072421a80c70026146c288828717623ccc5d78f1d02e6111405780cb0c22001c108801d0da607945d88173109e007a003cbb31f2a091c00380310da608441c6837b1752139c06480bc800f3d743de8007075a1c44006839701ae2ea2003cecb0862213c33889431e7a1d7c0698559093e03942738245000e178c209805f06d60f74249401f975e2ce4315842d026a079a009c84f1c8607742268e190122079400e86d3009a10d40638211040a11dc02781d50d961b440298ee117623ccc0b98baf1e3a111413280af019618440098baf0422007436981e5176205cc427842d1672007c0f3401397663e54123803903ca007423b81c9038e0844369820900262ea406780fa80733b2c218867112863cf412a8039176218ac5d78adb02ae04940b683e703e100e67ae800b0ebe0fb4069401d80a600440ee844d1c32024472181e51dc2084400e833b06720cdc5d88f33175e3c74167842f0e4a1f3c22281c70a3601340b98435018e07b401c8f9500aa3b2c0668431109e184412380631eba1ef403581e5003a3ccc5d78bb1088a00440ee8339066e1c940268f1d06760b3c3e7842f038e146c10881730072015406686110466018c7ae87bd1c86113470c8091086a031c0f68f95048e213c5d980530136184c0bc8bb51f460bec2d28865010a090c04181370ab2139c2f1803c80d70dac2f18d4b0d7a08942ac80170281018e5d7884f0c560a145d9803115b608444d08ba902ae0e341bd836f008619040c7819a80ab00c41198baf03ca004410883ad0e2210ac320809f109e00f656d86f5175e2ec430b865f050a10fc0c3816702c21c6c09680db16b224c201cc189175e2ec42168b390426213c00fc62b026900760f28adb176201544278bb1002218ac218803d1eba3ccc02981dd089a38640488e4303ca3b845d78f1d088a007401c86e1038e07240e584ff0016380c1428ecb11ea23c40f182eb08f616544bb81ed019a18443de825700ae2ecc7ca8061003e1d7c79e89430ce20a3c00b4039807a014c0f28adb04220fac103810f095201d4035806300a612a422a821107f60fac00e8bb1175e111442780110c5600f47ae8f331b8e07742268e190122390c56d80d10f3a205c7d18d3902d211ec5d486b500da23d413281130102177c35188c903c210fc0e680f1047202f40b581a9049e380c01c406d975e2ec4216801d007a213c00883f90016050c0f04063976603547018ba901f204447ca803d1eba2ec45d784451e663c7472181dd1c3211340088dc703c611ec4bb80910496031c0f6859f00a6352c11286190a2e02bc30887bd01a61d7c79e807f088625546db86fc80c32ebc56d81550ab2127c07287ef072a122411c86050c2607c408f4057975e2b6c40b8b3901fe02042ef88c905221bd421f8605039a04b45ac8b49135a0b8201ccddb0a2e00e2012c40b019e03ea00ecbb1175e111478e8431007a3d74799805303ba113470c8e4303ca004456d8ee11b8e08cc00786891752352c27f8e030d6a1344112813d1d9600940938017019a07b4338861112861ef479e82570ebe034c3ce8fa31a7211c400e403d976200f44778bae807b2ec40f28adb00aa00f400881dd1762213c4dc81b503ca2b6c02b803d002207745d8884f137206d40f28adb0dc20eac1db83fb0e1a054c03083b7176226e456d800112421ecc0ec406182ea2ebc0b6840d13421a8c3d986ed12420a84405880309e1015e02d805706de07c420640579762016c4dc80d9036d00f65d8803d11de2eba01ec1e517622b6c02a81dd0fa60794119868917622ea40d68139001e071c2188e19051e380c721844d09ba11ec4bb8ee1002e0afc6a582d9018e213c35a80091e66014c56d803d1d9619c41da809d175e3c7422289430c223cf412a825700ae2ebc4d08971034a0404322405781a602e42a680fd088634e425340558802118201ec9b9109e2b6c10883ad007a2ebc4d086410bda2ecc1d3825d05aa1ee402a405380a6077410886d3040a1c64036405380222b6c0f2821103d6213c060867703ba1c6402985f900ae065c5d886170c0a061c41180f3001601e2029c1e503ba00446a58225001e13440128ee1002e0afc6e3813d1c8608cc70184b1018e147c28781ad18821f4c3f18adb042207ac42780c1060a2ae433b871917623ccc03180610e32004456d8677176203640008197060a2de40eb89b915f2113c02981870c3e2adc2f0862712fa02042ef850905c204844a0815e80c33d7427f8ecb08622ad45588ab70ce22ecc7ca8273076a0bec06586110b3e1ef405680610862250c78e40619e7a1d7c0558137025e3ecc0e88fa313da1a5c07b84570fde018421340c183ca055406081dd042208140f5871915b62ec40b98b530fde181424441eb8a4210720eec1e513962ea2036c6cb0da2213c5d8806d0c560b8c02d818706d6) (ReplayFast.packedGroup 6 0xf9c17d836903b2380c0f184cd12ee0cfc0f68d4b044a186428b83850c2200e432d87750d461d9c150803d08aa084420e85b908320b4413e84f1085d00f67ca82470b4a022c1218083026e219412a8f3d02a2110c4aa8db70df900ee30e8ba9078e223c0df803b15a61abc17687db054219ac278403b80fa088c00383c7074601d43378477003a03545da83e70a86198c2368325095600ec22386b10fb60a8431084f1016a038c16d8097061a13b201dc4ab04ee0b5c2768065036500e62268011044a186428b8ecb134223bc78e84451b8e00940c08f95048e16940458243010604dc43282551e7a054422189551b6e1bf2015c01d13962ea200dc01d000e006c0e3802b050e25fc5d4402b97622ecc55a8baf102e0074003801b0c462ce40088ba912fe0f1c42784b90f121214250812303ea1f5c16180a50d2a06840ca4025956a205c59c821111de268442c8555001a05ba00dc01b089a38645d78bb31f262ec422280031e66390c00e8007042200446e3847707d61c3420e800f1e3a34e421c828f02d2134c266897700463d7430e8015075a3b2c19f81ed0b3e2ea46a586b5109e223c019862d037e145c7d1807d070a13240548db70075008e5d98ab5102e2ce4108801111de268442c85b912d20b4432081af058601140fa86950d46028c34284b680372ebc5d98b3900062ec400e800704220704201832b08ee1c3420e8817156a002c256861d005600540098bb50c5a029c00d885d0d26099407a401397662ad440b8b3903b6100412d855d01121a4c4ac400b97662ad459c88ef02e20ba42dc8bb505a2076c05d8401033d000e5d8801d000e08440f58003175e004c38c819d02e6016c0a9800f07d20b4c311851f04b1000e00e821103d62ec40088003003a272c5d440038e322d4c06c8baf00462ecc001800b0802147c1f38477001e248a005c007003a08440f5800b0c46223c5d4400b803a08440f587190896003c427800a802700744e58ba88007007410881eb004a2c9c003844b00222de400484bd10b219945da8ba912fe06e401e801d042207ac0038025164e008c25e8bb516f219942008ba90372000c4d08bb310b2004431182af08ee003c217818b00fa1e441ad85c50ba200e4358826f0a0e108439e80130cc100f63c483a3007e0fa413e873d0cc206f453f8ab1156e258c0b1803c807f007410881eb000e0094593844b004612f45da8b790cca10045d481b900062ecc42c80110012035423b8207001e08c41118663007a09f42108451085e141c26284ab00fa0d3a01ec9a10e7a19840de806f15622adc53c85f480731bc453c867e804b001c25c8ba88047001c225807b0c3a003200fc5e3024100765d8869d175d004e53c85831129003606880f4800f001c5d88013106e213c0088dc70026113470c8091000e1f5438981e5001a2ebc5d884451e3a3ccc3678adb1dc2185c00f8f5d007210c40a3804f176a3e8c5d98f951a960bec112813d095e00740f2801115b6001c36780130faa00345d88147176a01e430b8713009e2ecc5d4801f066e0ce439283ad0096008c1cb84550049007676583e30b2a07b42cf85a5003a00446e38d4b027a004c5d48225095e1ad42268e19005e34e40d4401d819a18443de8865026e04a412180830e0e2c9c00e808713f604d43e0403980222b6c00380130faa1b3c0f2800d1762185c389833706721c945d7833b009e2ecc24f803904720de408580e50e7a046a01cc011000e1b3c0f2800d15b6004c3ea8bb10c2e1c4c0278bb3093e051c5da83f71752007c19b83390e4a2ebc0118455004a0e5c15d855907d2056408c8479027d00965d88baf050a0cdc19d8adb06a20e0440e82990666122430f866f08b61ee40c783cd07d20f74021835a80472ec45d78285066e0ce4392833b15b6084420681d30e36061c07480eb05a2001435f8185050e0fa408b401f97622ebc142833b17020b7c01a882905361d3c0ca401383ca003419b833904220c4c5d4400d909e004400386cf03ca2b6c1088bb1001a023c04a80a1106e2ea44e481f9175e004c5d9801f0e421c1c33b89f90faa04cc31380ec803f20dc3678adb132619bc2a5810d176a1004352883100461b3c56d815d05e61ed400f808080470efc0848053020d00367998bb1109e004400386cf03ca2b6c7708211001a3d745d78f1d088a00e40268e19089a1c4c3ea80910c2e00947658431028e2ed47d1804f17663e5417d803d0022001c3678bb1001a08440f2884f175e00e402687130faa2b6c30b8025009e2ecc0a38bb500f20a145d480f9007e2ebc5d8813b032208e4011403f807e071c0e48060807f07940088adb000e1b3c108884f175e01343ea8147176a01e430b828517521c4c207820d06020da4291823101b211542a18489030e0d641e08005133e204401f804106e500f602a8baf176206441e0803c80ab380c0f1847b07c616540f6859f0b4a022c1218083026e21943de8611019a00bc147861880a71e5c37c404f975e10b459c813500ad009610881e5001a00e45d484ff004a103a026c9c9175100e65d88baf109e004400386cf03ca2b6c0aa815303ee07ec38987d50c2e00e400e8147021e2ed4337836901b2115414881e1091202042f183510782037419082a10662099201ecbb116a6065c14c403980222b6c42780070d9e))) (q (ReplayFast.packedGroup 6 0x3408c833707d20ce43928bb5022e15745d88001002620dc5d78211108a12cc012826304d203ea00ac01d0006001c5d4897f050e003402886b102322ed410d833707d20ce4392811706762ec400b800100261c4c2ae81c30b660f1c41b8baf0d9e08441428187000a2044134810b017e26b44d5801509ee213c22a813f08b610cc0b2842516ee2b644a9400d803a000c5d880110002004c41b833b176a005c3898339000e2ea44bf855d066e0fa40e18725050e045c6e38d4b027a089425783c70d6a3e8c2268e1901222ebc2228f1d1e661b3c1088bb31f26008c59c8ab5102e04540068f5d096a0d8469c8397109e3b2c0d4815b07c600bc19f81ed0b3e0054341801b1d960e146db81ba803718443de886500e2022c1218083026e119407486c505ea038a00acbaf050a061c38d800504d202fa009c01d00060cdc19c821106262ea2007c2b515a6062404984e680172ebc5d983f90bb9000e5d8801100162b4c00380030c3a0e8c5d7801700021b3c00e821107b2004c00a8007000600740074015906e1cec31c86510d5e01641508ba90bc61be4002897f078e121406e80e30fc207dc02e8075016e02d413485a1023a06c443584ab0305003e30e821117520f1c4e48229111e053c00740138016001c001861d075a12b45d78001176627641388b39014e2ad440b801501ea099442e808880172ec45da801d00260f9c003821b05f63e8c001861d075a3b2c1d183b1095a3d7478e8baf000200446e384450016386441b844d0e26024400d846f10de380c0f184cd07c62ea46a586b512fe1214427822506021f8430c8f3301b2151c0178111067e07b400f85f31f2a008200fc2250c322ebc2228ecb1e3a061c4088d39094e274417e83850c221ef412b80e7156a069a00dcbb5003a004c1f38017002200040058837000e000c30e83ad0e26371c2268e1901222ebc222821b05f63e8c76584ad1eba3c740068f950036380c0f184cd07c6007c1c9862303863ccc0c08d4b044a1864017833f03da00862cf85a50116090c041813710ca1ef4308838513a213a44aa401f878e2ea200dc007000618741d6800b0022000441b800d1f2a2ed4009844d1c3202445d7844504360bec7d18ecb095a3d7478e81910d0634e40b484cd07c62ea46a586b500660f5419f8e03094e27441c280c30b3e169479980198066371c25389d1070a18443de8865026e04bc7d981d10ebe3cf40a88db70791002e00e8013000e002a009cbb1000e000c30e83ad175e2ecc55a8bb5095a000400a801b1766001c001861d075a00545d78b39095a00740e0801908de23c463684070026085c12d8189054500665d78bb31672001c001861d003a00640ed840104b6199c34980f4803720dc068800d04ca217405940199766205c55a89e105a6117407a400397622ebc4d08003002e004400086cf11de006c5d780011752000c5c0885915a600740fc87390031006e41b873b0ca218844924003975e000c4778bb080072ec45d78007003a0004001801100362ed41f3821b1b8e34e40b484cd089a38640488fa31e3a20dc0128ba91a961ad425c80331d9600bc1f1833f1c06129c4e883850013007c7ca8baf1a960024222808d1342216417d8d39089a2e0478e8f3303da184412385a50116090c041813710ca095479e8151006a05ec55b8db7079237740c0893f057a184c2298104803f2ebc0a289a110b21b3c01081910c9e1cd200dc001175e005c36780231761000e00e800700162ec400086cf003a08441bf8002801707045d482290015005e3ea8000801f00c40df400b81aa2ea44bf82111392053c14383c702ee01dc5da812b0a96011c1f38219030a14bc26282f101320c4c098825880072ebc5d980690015000600e8007001e071c000828712fe2ea2000c01d001e001c311803d000e006c00e800f0392188c01580111c06078c266844d1c320244721897704961b845d88baf088a000c7998211175225fc1e384b907d20fcc7658f1d0002096419f81ed00522b4c0bc81a316b61abc6a58f95031a089400b83850c2200dc39e881104fa094c13d814b08ce06ac7d08481004e007c0164027848e352c0088f1d1d9611346e388d7007236dc23a86fd004e255417f844304fe05442a6803a80530074003800f0c462ea478e8bb1175e11147998e430056004470181e3099a25dc2268e190122092c25c8ecb067e07b400d81c912fe0fcc1f482590f120e8c1e389a111de1b8406a800304222ed47d180df05f61a34437873d037a25946a58225002e0e14308803903261dd4134805b176a1a3439e827904b208cc1028c41063e1d8402482a1030a1da4014866f0f16040c29a846d04d605ac124403d911e2ea201dcf3d029900de5ad801d000e268447786e1002206f44af896312c2052c01b81930402073a01bc00910b2031401b8ab1156e19443e98bc2801f006c0018bb1003a001c10884770e1a081c20e87e1001e19bc01d80111762000c00d802b08ee2ebc00e8211083a1f84337800f040e03540038ba9078e088c01e8ad302f21abc328863907c20bb437c87db0542189c07180e9061a052407787e106d20c9422a84ab033215bc0b6403d8022371c015844d1c3202447218007003a084420e8baf0036000c3f0800f175212e476582eb176223bc78e866f07d611147998bb51f46) (q (ReplayFast.packedGroup 3 0x6c408b884f02fe12045528b770689002600c8f5d002200043678017003a000c5d78007175225fc143800d00a21ac400a801b109e007c76583391b8e352c09e8225095e004c2268e1901220f8c3418db70dfa238c017833f176a086c5d888370676157435a8fa31e3a34e40dd83851c06002200ccfa3176a003417d801100021b3c00b801d00062ebc0038ba912fe0a1c02886b1002a006c427801f1f2a2ec42228f331e3a3b2c6e38d4b027a08942578013089a386404883e30d0636dc37e88e3005e0cfc0f6859f0b4a086c35a8d391c06006200fc603156a205c44d82a501621bea00dc01d0006001c5d4897f050e) (ReplayFast.packedGroup 2 0x5d58ba7176200042bc869d175d00060088211000e007400086cf002e000c19d8339066e2ec45d78725002620dc389800915a61cec03986390ca21abc5ad805907c21be41508ba90bc6002c14283cd000a209c408800f078e038c3b9810b037a0fa41438269047226b44d583610232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000000a000008090005000000000000000085000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000a000008090005000000000000000085000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000000a000008090005000000000000000085000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 84, 86, 91, 156, 158, 172, 175, 183, 205, 207, 235] 0x8000000a000008090005000000000000000085000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

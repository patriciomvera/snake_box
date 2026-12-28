import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca354648c5)) (.fork (leaf 0x1c61ac33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61dc39833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43a86d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124898))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x114a27)) (.fork (leaf 0x13e2744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452895) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xda1942682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2744888d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb8569236)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d434865) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba16c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3b472865)) (.fork (leaf 0x15224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x6a054)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc157b2f4)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x20220430841) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722d454839) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x1c62ac51883) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646a859)) (.fork (leaf 0x103175) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b435865) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844f899) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3446784f)) (.fork (leaf 0xd219c32849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61dc3a873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc4d82302)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e324638c3)) (.fork (leaf 0x1c619c31823) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61ec39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4781f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1a433847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xde19c27847)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235469855)) (.fork (leaf 0x10a16d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e470881)) (.fork (leaf 0x14e29451883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xba56d236)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d432825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x110197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1422741081d)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e891) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb255d2b8)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a2544681d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2102202402803004)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1a224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc357f23c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19231c62889)) (.fork (leaf 0xda1a432845) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea39471865)) (.fork (leaf 0x14624c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2844e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd219c32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x5702e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10d18f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xbf57723a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2e45a895) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a433829) (leaf 0x12789e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x14620c11803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1a626c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc6d8623e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0x120890))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61dc39833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43a83d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da394668c5)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x2023c4778e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xea1942a845)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb956b236)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d439865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea39462865)) (.fork (leaf 0x15226444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021e434859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x72064)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x10218428821) (leaf 0x11e88c)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xca18c22825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x14622c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2e45b897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11d80a)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c1b827)) (.fork (leaf 0x10e1b1) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c718a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5563234)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b857)) (.fork (leaf 0xf61d439863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239464869)) (.fork (leaf 0x13625c49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11f88e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac31823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f81f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45a839) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3446684d)) (.fork (leaf 0xee1bc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x10e1dd)) (.fork (leaf 0xfe1dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238460881)) (.fork (leaf 0x1c629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x10f18d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbc5712e0)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac6686d)) (.fork (leaf 0x114197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b435865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2744681d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021c437831) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x10f1a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc3d802fe)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232463889)) (.fork (leaf 0xea1a432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ca38c62865)) (.fork (leaf 0x18628c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43b859) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11218f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc05792f0)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1a433847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746689d)) (.fork (leaf 0xf21dc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452895) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11b806)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021f43d85d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61d439863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12222408809)) (.fork (leaf 0x1101a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc758730c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31843) (leaf 0x120810))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a85d) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722dc54839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a23346288d)) (.fork (leaf 0xee1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4778ed)) (.fork (leaf 0x13e2744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xda19426845)) (.fork (leaf 0x1ea2d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1141d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb8d6a236)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d232462889)) (.fork (leaf 0xd219422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da39452865)) (.fork (leaf 0x19224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e43a839) (leaf 0x134838))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6d05a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0x121892))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1540e815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239471865)) (.fork (leaf 0x12622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3346284d)) (.fork (leaf 0xee19c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10f19b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xbdd742e6)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235464859)) (.fork (leaf 0x105175) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19626c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3446788f)) (.fork (leaf 0xd219c32829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a472869)) (.fork (leaf 0x1a625449883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11f80e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec39833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc5089f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3783f) (leaf 0x115623444))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45a899) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1a433827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d81b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba35469895)) (.fork (leaf 0xe21bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c470881)) (.fork (leaf 0x15629451883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ce38c53867)) (.fork (leaf 0x10e18d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbbd702de)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x111197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45282d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x112a23)) (.fork (leaf 0x1822844f89d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb2d5e2ba)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de344678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x610a212422843084)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc357f2fc)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x18624c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1422744d81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x106a0b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021f43d86d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc31833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x10d1a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3b47586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc758723e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x104139) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235469895)) (.fork (leaf 0x10616d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb9d6c236)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d234464889)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744681d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e42c839) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c43786d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x79072)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c64869)) (.fork (leaf 0x16224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc2d7e23c)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea394718c5)) (.fork (leaf 0x18622c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744d88d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1ac3382f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10914b) (leaf 0x4e01c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11d88a)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39857) (leaf 0x132834))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2444688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb5d64234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x104a07) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61d439833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x12620c09803)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239454869)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc658523e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b432863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1131e3)) (.fork (leaf 0x2022043c841) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0xde19c31847) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2444788b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646a899)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11a804)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc4581300)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a232462889)) (.fork (leaf 0xea1a432825) (leaf 0x122814))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ec35863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ca38c52865)) (.fork (leaf 0x13224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1de3ac738e3)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871)) (.fork (leaf 0x17e2dc53837) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda13425845) (leaf 0x5d03a)) (.fork (leaf 0x16a29451825) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc0d7a2f2)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1a433827) (leaf 0x124818))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc778bf)) (.fork (leaf 0x1822844e891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb7d68236)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61d439833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1131a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16a2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc7d8830e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2e79c81a31e750c2673b83691cf10c1e1ca8ae2860b392c72f43039d7e068476042f79eb60bda180c39515c50bf61fd850e85f71dbc56e42f987e214420d3c1a71ec90bde0d38f6285cb0b9457042f5952a2a3457942f18a46145a177ca950fa22b0a176c6410bf50bae1cb8ae285cb0cd45a2833685b32b6426d81d885af3c1423a8f06834f3d7c0d38f60857f22fc15f42b7856e2b8a16ac10b02fd0afe45e817e83bf077c56c4139827205040c142bd872a2b8a15dc893112a2bca15cc885171a220a15bc94907390ad62328b4b08cd0ace2898ae685632b640b884d703a90abe0b8845e855b0d9c1b1818083b3076456c42ab8f120a52150c8871716222a14ac8971122060a149c3eb0a310a2e1fd82898a8e143a13fc9171236060a13bcadd0a8e022c1134275823e04840c042738a96143a138c8b3116e05fa137c5270e8d09b61808303030109ae7c08f9083ff07fc6e2426983fe370a133c1ff1b8109960ff8dbe84c707fc6de41af835e336a130c1af19b1097e0d78cd684a306bc66a4247835e334a0e0c1c1199909160e08cca847f070466442378382331a118c1c11989071e0e38cae844b071c6564221838e32aa10fc1c7195108760e38ca68437002c64f421983a6312210bc1d3188d08560e98c448427074c621421181de309a0e5c1cb182d08360e58c14839b073460441f9839a301a0dfcbf903f206fc5f5420b83f22f9a102cad50bad080e53b860f0ea1080657183c7072907fe6dc80011b7507560ea8ad880470444011811683fb261c4c4817e839f307c61081c98c222b6a0e3cca3033632920e0ccc1198605ce0b98ad8837b32c45978cb2835f333c0cf8cd0835b192c56f40f5991e32346318b2881e303d463c400b8016322463c81ab0016070c0e98c8901e230e46248c5b0016074c0778c8901e2322c6388c7318c6315c62381fd186d06ae6268b27189d03c663c8c2f163630c2005c1ff01e2074c62581c3187a073c61681cb183a06bc0d681bd0382071c0d5800b1f1e3e345d6400b80162eea0d5c1ab1791071e0e38bd2838307045f041bd837a2fc20d6c1ad180106be0e48c0e81e3074c0e180ef0396073462f8c61189a313c6248c39187630bc6148c17181208040df81af17d22fac5f28bd901e22f5a100cbf902022fca0ffc1d3038603bc63a8c7718c607ec62d8c49187607f66138c1f162a30820fdcc63189a2c8c62741f983f22f540c28bd683f306bc5ec41d3987e067462041c381de073c61540ef83a607e40e181bf035e2fec5fe8bf517d22fac5f28bd901de2f5a0fcc1cd1815074e0e58c18839f073c0e681c91819073e0e58c1a839b300c0018c04839730440cc8c12839306b40e18bfe835b06f40d68bee837b07040de8bde8383071c0e08bd0838f071c0e48f8d1f162eaa0e4c00b1771071e0d58bc6838706b40df8bec835b06f40d68bdc837b07040de8bce838307040e18f8b1f122ea20e1c00b176d07060d58bc4837f06b40d78bda835b06f40d68bcc837b06f40df8f891f0e2e9a0dfc00b176906f60d58bc2835f06b45e581af037a3e147c18ba2837b002c5d841af83562efa0d6c1ad035e3e1c7c28ba4835f002c5d941ad978206ae5698bbc80172b3c5d7400980122d9400541a980122d8c00541a780122d8400541a380122d7c00541a180122d5c005400780122d040054005800a2c0c003419f800a2c04003419d800a2bfc0034003800a2bf4003400180022bec001419b80022be4001419980022bdc001418580022bd4001418395aa2b44577418195a62b3c576417f95a22b54575417d959e2b4c574417b80162b1c00441799582002a0bbcabf001505d655e800a82d3209c003415f904a001a0abc81b000d054640c8006829f1fbc001414d8fda000a0a5c7e9000505263f28002828f1f7400541458e1a001a0a1c70b000d05063848006827f1c1c003413d8e06001a09dc6cb000504e631d8006826318e400341298c6a001a087c633000d042e2fc8002821317cc00141078bde001a082c5ed000d040e2f5800681ff17a400340fd8bca001a07dc5e3000d03e62d9800281ef16c400140f18b5a000a077c5ab000503b600385a9000903ae00385a7000903a600385a50009039e00385a30009039600385a10009038e003859f00090386001859d00010376001859b0001036e00185990001036600185970001035600185950001034600185930001030e2c48008817f159400440b78abe0022054c3e30011029e15e8004814b0aec00240a385720012050c2b70009027e15a8004813b0ac4002409b855e001204cc2ad0009025e1558004812b09dc000408384ea0002040c271000101fe134800880fb061400240798306001203ac181000901ce0be800480df05e4002406d82ee0012035c151000101a60a7800080cb052c0004063814e0012030c0a50009017e051800480bb0284002405b813e001202cc09d0009015e04d800480ab02640024053812e0012025c095000901160378000807f01b4000403780d60002015c069000100a60328004804f0184002402580ae0012011c055000900860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x99613284431d6d09961818ec484bf097c13284351bc509962238df084bf11146ff425184a2097c21a8de084bf111c6f74251888a37f211fc23f04a210d46ef4251888e37b211fc4451bf508de11b823f086a377211fc4471bd508de2228df883ff07fc11b848b1b5108de2248db6843f09a410f848b1b4d087e2248db48427099c109848b1b49084e2248db2841b0994106848b1b4508362248db08417082c12f80b1197208fa105c43919c907e60fc8251046e087c65b41f98872338a0e7c213085a073c10681f90416112a2bec6e715b515ee4bc86dd0a49116e57183a707350f362a2845a81570f341cd4071833202ac045807087cb06641f2434f8332023c038434d93b627741a7834c83430684497896685df0664176400980120bba2bcc2170fa90a2e1458ae68aef0d645a5835a8ad30d7458c83568acf2b6c3a78b710e99061e0cf847302ce078c0ae81868a27144c57345658f4a2b7a287c50f15cd145e28b8ae68ac71db456e45618ed22b722afc74b15b515763a48ada8ab71dac56e4007800e1f8a198c33115c1156600087f28347068c52541a98352161a1cfc39f15c5155e1ce8ae28a930e6c571453d8f422b7a299c79f15bd14c64718ae084f3000413c452f81262b54313452d91ca2b820a9c19b02a50cce1998ae0866b0cd4570433986722b821f3c1a107cd0cde19b8ae08a4f0664038402d830a00b20edc1db15b113be0d184ee83af075c56c40678006019a292c19b0da508ae1158adc845b08b456e422984522b72117c22f15b914560d48ab88a232984573450594ca2b9a281c009158513fe52e8ae689fb1e8c56f44f18e8e2b6a263ca6315cd11f652f8ae688ef14445734221833217ea10ac79d15bd0736004858c835711dc23e8af0816308840588c9701ea32346478c990d5e31e463e8c69039a31340d68c4e8163131c10a8c790356131c05881cd18d63144109842d039e08340fc844b04162f8c5848be48357318c63481ab039902c662680b1189d0cbe73b832f1cf113b65738a9d076d13ae2a98171038d13a605d80b902f9139e3d8860f0ce9139656c816503c6077a26ec25500920442268c3f502f9132e50c8b8f1421112e2258bf6842b0854640443f887e3d52264c43f1ea5131e10a8c82839f073c611442d885a30ca262cadd0122095411344c395c2200c4a188e089772b6c30684b195b61ddc3a544ad9ac61dec6b244a99cee247473c44a590c6171a251c0230301125600281808917367c10b8d9c891335c46b98d631aca355c59f8d4e890f38a444c8e2a88eb1d9456e439595c60e54590839e88b70a9c234445782e2119a229ca270819114657082ad089f2b841d3833888330a5420c818283bb077456c444d842e2b64270804f03a90e4e0b68ad8870329c45358af285130e6c5a6839484bb0a24573421b89b60634255421784ba2b62108c103020e216a0fdc381123a2b820e9c71b0e3a05fa0e3c4e10725070e0c285b4838320b45128864837b2b6c3a78b7d0e9506be56d8a7502371b743a340f395ba1bcc3ba876881e3045458c811a81df0d941b08af0801706f422681af0382072c65f81c7042e084400580ef0386074c64f8c8d194231340fd80f1189e323c610865481e3309c61d80f1189a32340798c2e81e3312461b8c4718ba31c40788c848423084462b821b01ea31b210bc21b01ea085c6388c8700163282226c43919d106f667d8cf9089a06f4675444d839632ec1228261044b10e467341cb844a113410a8c870396085c639444d993a08546408c791936323c5958c8c842b072c6378c6d03f607360df8c52839706fc1088c58837f0854226844f0396073422581be889f073c612444d885a30d2225cbf300a22fd2224cdab000e36b2223cde5000a379a222cdf3106237d2221ceb307aa3ac2220cf25145a3c9a21fcf5107163d3a21dcf7103523dca10ccf7900123dea10bc21118ba086421681c31871084610b843b039e084221dc42d186d10e666e8adf0e3e337a21acdd90552375a113c22715b910ce56c84d7085e0ab4218c16703c60772217cad903ce010c0ec442d985e024c618442b991a323c36186bd0305109e7118e371c7238a47158e1d16a6385220ec183033a060220dcae714ea299220cc7fd10c9105649f893915e5104e3bb877505290a0e00082c50505103e2e9818285070a0c13c440d94322e4450944098c121d421fbc74d15b50fbe372874c87cb22ec30285fa87c71a0c33a43e19e0a11ec78343df87b21e2c15d43dd91be2b821edc74515b50f663c7879305290f5e18b831103010f3e0448180876f2b9c52e8b9514c90ece28a8ae6875f2b9c54d897b14b90e661a9809b06b10e4e153845e871f25cc4ba817e87172a2456d43898d52060a1c3c837107205fa028c05115b10e16238847303010dbe206840b02f90d5625784b715e10d464708ae0869f1afc3608af2869b27844ee89db13be060c35c86bb15e50d2e78289e31e0d0d26499893703050d1e512883314250d1614f8471068711a4599846286831b143638af280db01b40c0433f852a060c3fa886286771edc3cf432f925624940c1432b8f0a2bca194c2bf14b90c964bf897d02fd0c8e419885c863f345c695431d95b6183c570431591d22b82178c3eb05e10c4e0a4814d10b90c3e1e38ae2861b2b640ef8b3303b1)) (q (ReplayFast.packedGroup 6 0x1063818b6d0c5100be0178041005903a656d80e501d21b8c315814507ed1c1626b84aa8c532b6c3ba86288e072b6c3ba86e307ed1c0656c81711116223402884e303a91bfe14286fc828313c40a0855e8dfb0a8c13c46b3870a0ad2358c6b30d622bca37dcae3059a1be61e183948d370a5434d81828def117c233829f00f2060237ac29503061ffc43246ed8a8e1462375cef91e1507de68881f71a251ba60b38473056907e672b8e6b1d0106fe56d855d16f6157a07ac1bf01ea07e2373c03706611b7e78289f71e0d1b56570807b06ce0b92369cd1103d6344a1bcce7706f239e2368c1810bde00d42f046cf9dce3be2366c09102211b2e2aa8545098d1b2669c8d408d8f261c35f43499cee0d2473c46c19456284a098c31502620d4235fc7f70ab11aee2718ad88d730b3c165817c8d6f266c27846b5910e2e2444446ad8ba6221a355c04303ad11be6e388071b9111b6237846c8c271dcc309463b95ba1dd431d46a990060702352c2a506851a7e0a183f689df07d427746138ef22bca026c04d0c251a7614a8183101a223234dc7ff10c11a667758efd1e1d07ee0fd81808d2f3cbc2718f308d2b162c22181a70b1a089417b826088db11b457846938eee060a348c85f17062182347c60704411a2e14a81830ffe070230dc46d099e119a2adc7770c36156a329c5c110be194c0838b6d0ced1a1630182208d0726a40a189b08d03051409f85628cff289433ec803020b217408288648ca328944b486508cd712d410d466995c2200c54383508ccf1714518885c8cb725042e2860f0f7e19c232acadd0aa605c42624653820e041433946518c4618aa261cae1150e130a325c847107e26c2148c0b3016a05f2116c80505222b82115c22b166208b2320c209040e179231fc61703b918f637189f7134d18ee37985628a0728f42814639946e288450d46198a4618622f0c1b5165a06ea146cae1051a0d8c19c43e3852a1e042f042ef8c0a0f8c17746378b7a070a0c8c19102f918d61e380af074118ce38a871102fd101e4c5840715cd18c65438803135518be30586a70ce918b60c18295101e2232315c9b1135e1ffc37181828c531b8c2ae46278ff21562312c29f0bdd07b60f681f30559188e4ef89e10305100620083fb14ea11f230fc2170a7918661c5847c89a30fcc2684617849e095c5784613806202d40c5802c8c230a9413c42f185e22b9a300c15d037117f6573854b0a1e17ee104820702f917e614282788bef1f2c3d4853c8beb078c0f382ac849b093429e45f382d6054a2f8c405080605f20d8c1b1166e06ca2f7c1e303ce06022f6c717145610322f5c03903ce06da229c71708a517a65738a7312e211f22f3c64d04410eee1dd894315c1179616882d302f9178e4bb897902fd178615d877d0529177e4bb85db902215622ebce851d0e0c247358e4d1cad173e7718efa8b273b8c77a42659da63a9c13245899cfa3a422c3ce531cd916167298e668b0738bc721420d841a38622c0ce051c3111267028e1e888b1124222457f9ad235f2245cd691b05087610e8d52888f34f46a944399a7a356221accef1a1110766778d0284c708dc2458e30846f08342238e1a841b1074106823704c6373a20ec4351c0d083620e820d0b12365220ec3170b0e35fa18bc2470b0a35aa123c21d0b06355210ec21d0b0234fa10ec21d0afe34b210ec21d0872346210ec21d048e341210ec231043a33c2188c317113e22a4188841c85db22fc30181990c3e0bb2220c95f0bc110fe555862a88772ad439a41bf837e164a0fcc1bf18fa07e42208c94846306fc118843b18fd0c2e185843e8b1f0c2c2c7458b8b16163a2e6cf031e29172e7808f148b933c0c78945bf9e023c4a2ddcedb1de116e676d8eee8b6b3a7413445b39cea3a2a2d8ce731d1516be73a8e888b5b39cc74445ab9c9639822d4ce251c75169e7138e3a8b4b389c71e45a384be38420ffcd8903fd16866c581fe8b3f35846ba459d9abe35d22cdcd611aed16666998d488b2f34d46a5400b801634922cac00b1a45164e63e8230837f164c0df8c548b27314463542199ed20862130cf67043109167b48f6c844b3d9c7b640b181623432105c0b11a15002e058800b1a1d072e1058cf28163164c1128261048a02c40e58cbc8b27082c67b4591841633d210ccf6b0431069e7ae81a6887f3d3421f458f9e9610fa264cf49099116367a384c886173c8c185458b9e420c2a225cf1f0895110e78e844a885b3c6421642699d5e09a2133cead04cd0c0e755830308863ae2181c3031d8d122e70b8447886a380a12fcdd504bd09466e98250847f374411f44459b9a08da21ac263088a111c6e584351bb5111e2238de8888b11146fb41ff9b3607fa10fcd99043d084e6cb82128893364c10642638b12098c2248d9109163682224c4491b5d16266bd85879ace16166a885839a761606694857f9a2a10e66808247843a33b2118cc9303f108762208439048e08c465a8c91043910e621c8ce0888331ec21dcc5118cd073e5f281ce84d72f8c0e7421984d6086421d8f76843308647bf426b84d6110421d8f74888308647be430b86163cdc2208f2c86170c2c7a0444b88963cd42208f2a88970c2c79f442d885a3ccc2208f28885b0c2c79e426984d2110c75e426986063b2a133c26708863aea133c3031d91) (q (ReplayFast.packedGroup 6 0x170e14a84190b861a42435c483090a06023a6c74d15b521a671488a91c55216e6b78d37088d1e8624284830f41135626a846a90b31f1c278453195c2245c298485782e21f2a42ac6bb14760aba429c4e1055d21461c585230a09213604883c706a521166c787c71b1902c60588cff1a0d210e56d8a7509e120fe324863689e72b6c53b860f0afa1ec4278409b871613cc2824097812e026c19b40a1814e028419b483d853209e2157c547055d193e4d58b85135d1936326864f02fd20ee0f481e515e11de64b88a668c0b1814110446395e61de453f855e82df004c00785f10a8e05bc2314839878e008a0e3c1c709c20a9c5ac8460903b2b6c53b87bf103920a667584351a3634743698cfd083920060a081828edb3a0474184a91cc61612298c8010a6116ee785844a83df07bc0fa82ac8b3f1f3410a459b8b3e166c6b18d651ab6353c59f8d4c8b7329d44d441298ce604a433844a3835a14ca237c3c70732128a134c26908dd08fe13485b88427084c11f420b8416347a058c0b11a4111be3b685ba84bf1db4776425184a211bc12f8e12903f094470747f384a23832133ce9b04cd1f1e56d87c68fd303743f940db81b61fa2314c0e1130e18a237fc2cb0dfd1f864a0881e8d7f20ac35f4745832a1d12020c04115b51b1e41986c6850f0a041438a2510c917de2fb8ade8bbf22f42ef45e78c0e179a2fcc3ed054a17e222bc54708ad1c2602487088583100c16043d7913e0f5c454871e8c2b3c1478383e10fc114b62968ae085070fb415282828bff18542ff85e6886b164421a4827810a045a412c803144a2172411c27902f9207e307881e90431704431481f90062a1c475481d8db613c240dce9904cd202e45a880a90331b742924815950a1452405c1fd14ee1ee21d0c3c90741199e40186669013045c58681188b6b16d42dc4709815a062c38445cf9dba173c788858f034e1c6417b858d08963c2c786834b1de6164a3b7ce8106071dbc74a8302900b27b4783422b84562b723facc8f025a323239acedd1dce3bfc2e6858b034e1c6417b858d0e6a110a3f9c38f0ff615622c4ce2916a638aa132c58904c91fc638d897f14211fbe0dd8b0b03711fb656f821516ee13f23f5c6210d091fa6138868e8fcf2b746a684ad0fcb355c6b646998eda1a62218c43115b1119e22f809d08cd11361c9844c85830a0416086fc8357048c09281ab04e912266b984891a9a355a3f1c3fd0c211f862408af08fbf358c3a68d648fbb023429347db8eda3baa3ebc2a70ad11f5626d81d48fa71ecc51785148f97135c22f47c38392056a3e0c4d708cd1ef60888b1f02251ee654f8a668f6b0aa42b447ad86b22d1c1ab463381b203443198ade8f5702441ac47a58f622b6a3d1c7b10c1e19c23d0c71300060602319c7af0c6614ca3cfca7714cd1e163c28ad88f3b000c1b981808f2f05b422f479394ee13c23c7c8150ab11e3653a8a668f172b640ed8b0d03b91e263d88ada845b08b43fd83308f0f28ac50e478580861e0e12a81d482b72b6c0ad84f114e91df62be81b688e70244089443782ba11cc21b42d58efa008c1cc818081f303e40a682d48f03121c719415f90ca04140af81828efb047c04381168d4f02441a943898d4e0e223b9c123024a2bc23b8c0a703010be6573852305f11c8656c816703c6076a38fc19f03051a5e571839d16a20e6a34ac93d128e2bca314c8070e461562298cae10c5214c20e5c69719fe2b6467586d30396341c68d426b84d61a522dac71f0b690996390871f04c910b6135842c86071c7c18145918d2e1642222c46f088908fe237823e84a311bc12845a388de168a105c697041508de34b81ca81631a5c05841cf8d2e11bc0e78236841b073c34b846f0419087634b81cf0439091e34b81cf048d098e0e7869708de098c7214317839e1a5c18b8d7c84631a5c0e7823081eb1a5c0e780f48b33002c2cc45978016165a2c5c26b0b150c2e135830a8b1f09ac2c7444b84d6112a221c26b088516ee39085ba8b731c842dc42678e3e099a134c71f1d3e09a23b7c7211dad1db63908ed88a9f191c324817e89a7251c28a42598a9e134c1e582590ae607323b5c6470c9207f23b4c16f02a51d9e0be8765854a0d4a3b1cae1051e0e9c198475d82e208ba3adcae102fe1d1c3fb83508e9f122469b8d408e9b1e543c881828e972b6c3a4c77703791afe40986be8a5b14c45c1852c8e8f22e445d817e8e8b135c0b681d48e8702bc08b474195c20ab417243119c520c447154375941a14ca1b6c36d06ea2bc2162c2c5059205f239ecae7153e13fa1cdcae307560e6a39dcae107560b92144c28915c51ce664786af191907e65708e4f061207e239bcadd0aa605c411447359e1e3c441a58ef31df11cb60b881dc873b2b8c1d5839c8e57069c2c682f70e311ca605985e48e4f074c5084723905620bc0bf439795c60b1c1d683968b2b289450d400b8d2e165400586d319f9002e105800a8e433b342038ece8d2f32c42be8cb284d71a5c56c41cf839e171c135471f9d463a844a447199ede086238acae70a8a0bc2389c9f713ea060a300c1e30c011c4636a828d03011c3e54e897b14cd138e27184d714350d8e14f83630ad11c3637187f913511c2e15383c306b9156e2ad8adc8e1300c401647078392183c19b462b96da19ca314cb6f0629) (ReplayFast.packedGroup 6 0x25c42ca493b87a224ea4d5c3bd15e126160da877d130912fe048891300a212fa37cc6b90df1147e09b81d30b3d12fe1a982d50552067c14a8888835312fc28f83b1049606a24d0c7b10a9e14ca2cfc64d0b3d187609081e700cd04de30e85e6826b323409a813688c7118c56d4995895a353a4c5c98b0889125e6b18d65047b08f424b499383120f62460c3c711811ef604882550f7909066b18d650fbe090411e8494827704ec27848a5878e229248bc1e5122d263e12f8efc931b06b41e38288840b0144102498b89da15fa4c2c7c709e123c67148e2b10d223c249fcceb15b233fc369893e8f031e0447749819c3a250a4bcc4070b2925de35d8971105a16524b7c5ef10760ef402b4967871e286a4b2c3c712750dde1bb8af092c703bc2bb496181de0d724afcae309d2098a4adcd85043d2566782886b1e0d25463d8853c929f0f1c2ab47658a8a1d940be494d9a3623a24a5ca1517362842308c2c50c21251676e8e631cde16cc2da8e570bae39ac40d8edd09521f6c7828f070dbe1cd424283490edd250e71988ee927f107418f46f98df22b8a42ec03d0076217249dc08d06a523ee4a088fa91b720b446d493982d6131249bc4e90fb924d618f8d4289db0c7c22343cf855a0f3a1b9ce771cf20de41b944c989da2b9a17bc4c905ed0dce49b837286a329cc1a8493185ea299a497c8031141249e7318e5d124d0f3e1ae835905360f3a495ca7314cd24a66c082128ee30d7402b8770924f39bc2d985d70b6a206c2df87db1dfa3c3c492c4430e5504de09b8af09247024426e492192d2165248fc0b9011a044247dc29511f524762e0885e91b725a451d85948e273c143898f068edb3964735876d11b63a0248cc27902f9245e12481b4922b021c40448cd8c9a05fc2ea81c28f0f25ec378c7170f0d1b5e36b86f10e3d0f6610388cc85570f64155470f94ee1c3a489c0910f7924463d78ada921f034c06781b48f3f200c5128a871351160e4bd8a9b0f3d055e2c0858282a3055c0a88314921b2b9c53b847c9217358c1088d64920f2b7c38b85328c6b0eb431a4787905a1e1a481c77301e1240656d860f035d1fee307811b950e046a2edc3870bb5181631086048bb71fec4b985da8c5b1fec2ed45bb8b7e1f6c2dd449d8c1e18b224bc2110301123624b848d0936127424c870515b123fe512882d14391e764a082950d5116ee77e8ee71e1e3be42dd872a869339dc73c83790f3a0d221a8c80306a115663fd88130ab123ee34885c1083123de4a0875a87bf0f7c0c1420d841a160a47ac88916d6223231bc5d50c6d23c644f81828a372b9c28d85350a2d236e1848e4c8b1b163417b48ab8a36147c578426384c62b8a254c8db0951173e46d85ce8e6b236c39a426b91b609aa2c1ce3f0b0516ae71f85aa860b38fc182420d9156349c106421d9156349c10e42479156349c12343179156349c18b40f5915603d218fcd27063d166669385988017349c0058d331a95069e46d81a685ef236c17b48ef9c7e391a476cd271a6123a66938d2e901f38fc7244669810a08a2316c9410cd10f7e407862d16d62222155c3df05560aea473cae70a2e2cf423b43898c8a0e2433d439f85d62c941cf46938eea1a4a472c0850225238e0ac815291c306b429e4033806600b2131c3c70601073e6938e3f1156073c2c1858904c51cae46d858f0e551c4e435819d0e2519b6336885c8b73154c42b454d8dba16e229dc53b0a9a20ea245c48b042513b64bd84ec91bf2b9c53a847c91bb28944b88a1282c7058c0aa81528b13162470a48db9eae15547ac45979a4e34c42cb44899aba122246ccadb1122225c14a88d78c12235609c86748cf3085c29e41ef95ce25ec28241ed83da07bc07746758cea2d9c33c48d395c606b41e483068d3f051434f42118ef6090456e41078422041c5c7886291a32b8c41881ad078e0af2467c18f15b104e627881390abd23360ac85f28ffb2b843fe83dc8e9f2b746a78d5b0e9d232e573854b0e710be6573857505f11ce657387390a1d064e3ed8efc8323064c0c848c98afe11121adc35b163a0d72463cd63047a3592462cae30aae2d442a448c395c60f24460c0af0aad22c62a584c4915f25241cf4231846222ae62681ad189d216e6a18d5710b522a63f98e2087bb2b844a0860f07b9229e57183ab114b02bc2a44833906620d40bf48a382fa023c1a948a1944a26c239ccb5b076508c611880f50e7231e23cbc5f1054e1e5a38fc71b0a490dce1b989330e3d1a9e2a986a6913b0d9c04385769137084c6b68d8087af38a41eb8e2a80eb01d40c0488f855a0d8c1ac808703012006258880080bb0cc402e8338908b2b84307888e8f6b1ed41b488ea842721141094445908a111210fc845043d168642285a083ff21140ff41cf908a073a106c8450419098e422826280470f1c048857700460ab2447cae114ee0d4238fc71f030109e614b8278910b25ec51d8a1a91070d641ab83d50552223240ecadb0c1e2072016c0bb009200b243cc51d0a4220ea037c2a7079a01bc22f48778a4206a2235c17108d5015e1ae805706a521c62a285550a0914465738a77116a1442437c6450f621e9a38cc975103112a672b8e710b6616d42df858b034e1c6417b858d08863c3c77e87db10363a142eb84a91cc51b266b88489095a1b22436c97508a5)))) (q (q (ReplayFast.packedGroup 6 0x1f9a3fdc91f02f91fa641688fa8dfb267476e42cb85961bf23e2c3c7015e231210cc9411089069e0d382188233021c08c47a18f422b6a3d6c38b14ee239a3cbc6e3134d04d609a8c8e817b02f41f343158f6206f20afc3c70f2d04c6098815f06291eae16889370bc91e8e40f8e2080e3082403847a18c1e1ec40a04799849621da17dcb7305f50e8627483a08683323c1a08c8c8c17182c48d88ea8f2f152c3d5479195ba152c10389388acf1a4c2b3432788720c9a145c209051509863498750844b089413047878fce24a23b6c9410b7a1e8a23bcb5d08ed1bbe56d87b10ff514b64b9852c8db303d420e45939c42160671b867889330e9c1cf442d92ea1b64377871e8617151428740bf928602fc43485810fbe2322053c499014d0bde7748ef91e22110c18581a704320bdc2168f0b1e1a0b5c76e85928e8b38040a747359ce23a1237fc0911011053e22484871285029e56f80a7029d19a656e803302fa09de1048276842308443348adc8a072a94281414f9006289435d894115b61ec43078a870fc2053c4b386470d0a2b640a088f311f2138413f82b90b8203fc4168866829f28942658a15029e25d44d045db8e36176c0e9427795ba095413b46f98236268236bc7530ea1181632386048d8f3c143d08f068d4b097c39a8efd05ae3c3c2e6892486032b8c1e183008c87004c00787968c6f25fc36b45a1905e190c31b42518b4209420ffc1ff04a1168e2d085a2848b07fc2d141a7834e0912112c1a7044916ae40785aa8d1f203c72e4679901e396a105c20b11d902c605888ec843f361c10f462d9a3a23a2314c9cb15b9167e2cf8ade8c2f1eb444145ff929e2b8a2fec8a515c5179e4a88ade86a30d44570459792a22b7a2bfca3b0f0d15664b685588a5b22cc316452791622b7228fc0d90fd1036e06880da8987037431444bf87d2063425a8704893b273456f43f987f2264a0d4c56b0351122e24e8ae0873f0e7c5714107835a19e2081c103020d0fb61f686fe888f1d1456c444591721b1a214c76d03f1048601a80678242079c0218066884f0724293434d869a188c305867480670b24019411b82362b6a212c20704120b1220fc6210d1d105e0c5818902f90c5e18b84448067062c019440f825a23921eccd79125108be1138055045d0dde4528ae286db35b42454357938e2b8a193c99510b5084e4a08a2904250c7e13f87e0849f0c7c21c42138f8a2052093c12701e1029e0538ae712ed072e4b3894a838b105c20f81b783722c140db4185839623a2061c82911d102fe71a88ee814f2b7c4da8ae30a8a2b6c35d8977144a02fc1098a2512ee27442a28adb0d7620b44908a1b133e061435d8a25105a286c4cf897312ea248456d8a8713a21514061856b1296147c46781d315b22b741ec81990c0e179c2ff84cf09c22ccc1a284f10aba024c3e380a7052a067c3c886d10452071412785e106da00c42138356830b145c2148421084a061435d8a25143625cc4ba864d15b604dc3e68967119a00f456c853d0f8e06c20c2cadd064e181c1c781850bfa1a9456c43278a8a27444bb850f15ba082410385170d7620b456d8a8709e215743e386f9064e2a1c35d85e70a5a024c3c8894b119e2b640dc81c50e6d0c9e4b3894a842720b450d899f04261aec5128adb105a286c4b98a871296074c303837709e1084e17884470c0e259c4a540bf944a2b7c4bb89b515c627442a28adb0d763b741098adf12ee2b8c4e88545064e20b420786bb144a286c4b9892110062b6c5438545018615ac4a588cf03a62b6430385e70bfe133c2708093014e02fc14a440f91ce1aec5128a1b12e6200c56d8a871296074c56c86070bce17fc2708093017e103a193cadb0d762b7409b8967105a252a109c0af078e20b450d82130a2e143c25f8091040e08242bb8765064e06141c78607137512fe35d8add1371111e26188a4884f0a940be42138d76289456d80af078e20b450d897312423bcc67582370162165c4768d371a8a166c63c80f5105223a46a084890b4225dc7a28a870a8a252c6bc81d31b0a2b6449f8607043e1384599837704a238542788487132216a4783821304aa272c3a584be842735e469b8adb1e2e2b746a687e7095a111c6c0857f1d1a084c222881f1c16109c70e880f1c6616ac47789268a5b179c2ff8093081f0a5447a888305520c9c1a9852d07aa24cc2078886817f1b8c4d381450ab9029e56c88f511060aa41a18353017e029c1ea83bd12de221c30b805106190dde35d8a25015e0f1c4e98a1b12e62a1c061856b1296074c3cc8ad90d1e133c04985771012048c07783770a59274e4188557073a130a4b3ca250e361c7441989669373200c5128adb150e151430787b1128226e402084b10e1620b414a88831436219c04985bd0cc61a3c1c749d18d76101c512882d143526d656f8ae31369273632287cd12a126d64a08adb0f62183c35d8977150e26e45128ae70a8a1c2c4168a1b12ea25cc2a786710b7a0e3c0a088d9136a1a3a121c21709f908e630f81bd0452090c11c8af09397151442682a5078e02444588207041213a426e8766932b26546b6437781520dda0e7cad919fe1b4c0e749c995c6271e1d38556938b28a43e284d293870a7c2b449c1853e06024ddc4c30a9126e624e8b550fc126de6478133191926d60498882935f) (ReplayFast.packedGroup 6 0x13340dc8077064203042f28697005e0cf4411428587561cec19c807701820a142f28411805e05f20dcc3ab0ec60cc4403842309de2264432886116cd00c625a81b9036a10440ac80310bca2462474cae70e8e2432399cae7057e0eba357c18d0e0918c6299853d15b2085c027818f03a90f6e56d8a870dc60f6c0a28630847308e456e420b84163444058823719d62cec689414395b207ac3994105820a050a099c6af026506ce0e981b29187271c56f40e781ca039a41fc99115bd20a64148ade8eff246c573426181da0982068c0d1107d1bae4618ae287eb2a6c1fa417b82f61dfa340c6eb15b1047e08f8ad88ccf25b4333413f827e1a023ccc8e915bd0e961d28ae287730ee43cc441f916e107a145c28b15cd0c2e1858ae690df1264571421984322b823b4c7cd10dd160e45a858288fb1014103876885f72b9c2828b9708f90b3e56e82fb0ac50136167804c91cb239456f46bf91721afa4b0ca7113890b2e20182ca8c0b22dc30240ab929202aa0fdc1fb1ced24c64d5896088bf2b6c0e9860304dd0ca65718575058e12620f8c0d901c22b9c54d83288033007400c81f0812b2b7c3d888e48107020c04a845e91bf095446f48ff947623fa2a8c553068914fe2a8853f10750d6e156835a924b0e0449848df812220e2425c97111bd211e1408ae08cd7249456f407583ba009403a43f187e219aa1bcc0510561012e02d804b045104a64258295108e04a20fdce7906f207ea50fca750a090a061408330942f2b6c53a8040896312c456d4a1595b61ec42bdcadb14ea15ec36e875307ed282e1c583f6808f011c0ec4a0595be074c3f68217085d20f614a882d123a1a2a13ec27d107927fe5b3886089631824258483f906a074c41f488391062b7a4fecadf0f6223924b7cae3079225ba012c1dd004a075211dc27504761dca4a8c95113f32cdc0eb4557835a155a4fbc3670669230e1d588c293df01dc03849ed89322b8a14ec5f1053a214a360c7170d8127a673885b30b6a16fc2c581a70b1a110c4f3cf0f1dfa1f6c40d89e386123a124eec38b14ea239a4edc2170fd9112e779825f1dfa112a092c1250782045a4ebc57515c51e4e15881dd004a1bda13dc27b107901b63c98ada805300a403649d395b2063426b8363085e274656c85ef0302059c3c5416582e20954119411f83c605940ee4119823e04621a9c2a910220d4a1a1c1e303ce17bc14f83428867085c219494b95be1ea43e4853c85670acc57348cd80c2014c1ac47a58b222b6467f8d0712951dc66a0874f1aba1b22392c01f0032021c1568358857b06b415e44a78c1e250447544a38aa60d7a03cc97100f222e445d81d3144a10320d9c3871199015e153805680f32b8c1e38078807b15f43e3803d0e4a06ca03ccb9515c615d4434849f094e22e445d81d30fda1f3403c8b4b053e128c00d801f02ce1dc203cc49f094e22d45ca80790f4a0074232846910e225c23d2c8b91176074c3f68217094e22d45ca89d100a2010c0c0805710e2282c41f81fc8ee31bdc3c544a3917222ec0e987ed042e22d44e880430302021c2bb8061022e1e9425144658ee225c4438407982ce1e2c03c846493a30c342f789cd810e15dc030811286871dc41a143fd87fe0ff414845b9854a0ff42dc46a7854a1a9a2e7cae3015e0eb42e749cb9e1e1cae221872a938f074c29949bb95b2077423385ee93732b6c34f87968c1725043054143935226c40a18418936b0f1c2f2838d011a20224d7cae30b9e0e7c16884e88713225c41040e781ce17041c44915823e245218bcd4f062d1dfe3bf83e282af38040ab497987f625e2333c8130c4d07de1fd87ca83e334446898ad903ee07c2236cadd02ca13121faca9d0aaa2b74048839887e712841fa83f3093e0bae571829107560baa097c66715c504561c2846d0086094c0978114932b2b8c16688d28b9f2b8c1e388c488973bcc7748ef90b9e3c4422546a59de61a9228fc8330a3e05fa159c54705651bc60fe86f0932725241cf4951842e2542370c25b039907862f781e08d03051417d86808ccf0a4417545679282199a263c6e10acd103e5738a77098d04ce207813293231edc4bf47c182e21f024bfc54f0a6507c60f8818088f7120423d8af092df13a42ab424384860442136c18104da011c17f46eb84aa0ac2225c72b08963bcc16b86ea832b065c0ca495182e607524a7cadd04aa249a4a5c6d3129901be2a2806e92731f2427e4937824a0f9a402c8051e0924ce2a18af0924f2b742a38171044d1d7656e85470eb924963d785328fcb35043f289289237152c15946438a8a190a0cac19502f923be02783c911320bfa476c9710f7123a63d788e4864f34dc6a0832715b51afe4c186be898f131c5d0847c85ab02bc12a8091078e0b52472c53316f213f238ccd6d043d1b5e54386dd0dae1c62336c9410cd91846308817c916303d463c849c8b271fcc2c9426181ca1b8c13048a5944a20b450d476d8c921db2099c1330301220e322859690ef1f242b143a5874a0ef446246738b8219ca434cae7153a07ba433c01b10cd0f765c983dc90cf006400e86d08b5738dc2d5485b905a26ba422c8c9095a2b6a417cae707d61514159421d95b6087425688c88efb17843be885882af385424381568c6b0b1c31a48298a9e165a40acae3074a0efc2a4480f9a82)) (q (ReplayFast.packedGroup 6 0xe221bfca7502b905ee56e817b10ee0aea1bdc37f06f620ea16cc2c70aea12aa010c04f05b1006e0c68021003e006c26b89d0838716dc0e145f985a217e22d3c62b0ced169651a8a21143915a61e3811686bb0ab40c0829f06b914a6076874c87df2b6c3df83ee87c7209c0428618875b00cc0be43a593f20752174c2e9073d0c9e3ed86ac80c7018c02d8336864728943fc8322855f2b6c5418702853309543f34297831a1f5212ec5fb04b9027656c8457055e027402a42798b4a169c2c48e2083af151444740c39a6e1dc204fc29704f2027c2b4400d801a0eb41f180c315ba2b6c56c818503162cdc0b88255064e1f941ec81d7127e231c485804301ea060463c829910aa0e9220ec2310839030e56d80c301ea31e439388828187030c49f832687c70f8c63c80f5018624fc19343e38d762b6c1d2cadf0c8a0f8c3d8886b07490f8e0c28d7912520eb42948ad9009e13840b8825513f10eb656d83e301ea31e43368add15be19143d883ad0a7a085c56c804f02e21e4a1d6c3e30cda2b7c3d880f518f219141d683a58a7a20b435186a1030a0e9444387e511221f7a336c3e301ea31e43368adf0c8a21aa336c7b115bd118e3d8860f150e09821f1c0c3127e0c9a06bc0d701e10cae4008463125a1ff20bdc895112605ec19583e280231dd42098010876b20b434e43ad875a2b7456d85470d76003456c818502e209543f2890b147626ea1d6cadf030a0c9c49f80f518f219143e6859715b50df6570807b06fa0ed419b406b852a004648e86f4801b01ac283891b15b206141938adf127e08c4631800d002102b656c81710f05004607a823118c61c244188c790c8a0124283801101ae0dda008c507015a2b8c1e3839b15c22894401866d0a7a21ac10b8add01220472006c011001a0eb2293c7ff13be1cea252c52709491f966a78d371af21f92498c389112e1704293492b8ff21cea48dc403030a0f6248ccae30bca0e521ecc3d90bf614a2488cd0712990eb657182c5075a04ba471cd7912b51f9e3f383d8864f0c9c6bc8928913f1ae437546f7804a1bdc0ee488d835620223e2c7c515c509ce57385750bf609ca435cadf0f9a14f2321c4e10c85218e6ad8d7090b327ac4f88af290a33854243898090732b6c3d886030dc613c20b0c16103bd19ee307867a862b0c5456d42fd85fa2b9a3aecae70a8a143a2e9c57d03610fce1398ae680eb174c1f9405595ba05c4012875d124e015403a41b58072079c0da422795ba05c449382270aaa13fa3c9c79315b1208e0bf87f90131203e3d884228f772b640278ad902da1e4e27081d48ee72b9c2a3850e8ec7014435d81d48e7726c45be89ac8dcb1b94397432f865e2b9a1e7c3c3079d026e2aa809a8e5b148c14945a18e3a1682394c5230a961462352c5bd104911fe740847990360c0c13486a4835706ac23c847f0ee51c9e3e68ade8e2328144e8433b95be1c5c19d46f395c2148c38846b795c201ec4fb4527970a217a0b5cadd02d6149a05fce1d128602fc71544399a6e2b6c6ab84391a9e1ace458893e8d2f242c34b46ad9dfa17244e5408995b205c426b85b9011206543c9419795b2065c024868088d306041a2829f08d229cc4b8886b125d0a4e2a282928ac72b7c3d8853285fb151417e410f8ac6043c23a4567905a159a34bc4ad0fbe2b7400188c70301188e56f891111c9014e029861980be08a2294cadb1a6e203a197c9710a5107ee197800303f5184e57183c7139118064bf8ade8ba32b6c53b860f0abd01d603a8167030115ce4cb86b68a6f15141b1431f84e20c7a296cadb037a0aac5418a2f09a514ae04688388a5329d417d4515946e28f430944d1830600142f744cd970a218a23bc3bf07462312211cadb0c121d2a1f9c89705410c0657182cd06010ece0be84d111c50e9644b86ac867b0fa4359432195ce148c1f582b2838717440e1426b9cae39c42d985b50b7e279c13542ef92f628ec50842e592f628ec39340bf928602fc44f8e28850b0a5431186f313b10936181824b86123a02124cae712e2106a0a5ca9f0295071641b852c82bb2b9c23b83b2829722d44b8892a82130a9c1e8835e818325045408a2f0f76145205ec7b10c3d002651f8008816b22ec17740318ae600c2004c95d001102ce56c84d70e5902664ff886480ef06b41e388c480630f140e6402f82121c5c56c88cf096a00d45708ae302962b8c1d586d5005e1c5c25a8a0d119e2b641c585230a522d142958ae710a20bec2aa80310aaa2b8c38b84b5119e2b642b984d9078a0e5446281cd05a212840d6821704ae0a441268add02da18043688a9d08cd00c60e28b4515c60eac36a84b5016602d4268815d15c60eac0f185f503ca1d040608ae115c61cec03b852b168a14a41d586d50da200c40f4883b12620e941de8099017905760db815902ba17941488279030107161d2883b036e15f40ae87410302072403b8859006106e629b893282970eac3884109805e2b8201ac15d03c606da017cae307561c5c25a8a01141e233c56c81e710ce06dc1f98159005e1c5c46784b515b2079c0db815915c60eac4338249049600d45068a07141e0e2c0e286190efa072408482e503a600040a582910d2e0f541e183c5111a03bc44c84cd09dd00be142802f0ae613641e284ab0e522312017c1590492092c57184b501de) (q (ReplayFast.packedGroup 6 0x4408a803f008a0f1c1a984c3118a0afc18c8358822b000456c819513ae135c2a283fb01b2038425f85e502da07dc15484c3057e0f1c3c5889d068500463fc814907f62b645708001029a20ac00884d70dd20ab456d8adf0f620d841b38ad909ae12d40c68433110614f43f6845500ee06b450083c7039a094c1d48099022a03bc44c84ee806f1fdc2a2882b07f6275c00084b5006e12ac4a0809f007e082456f8adb15ba1ec453b82190c1e129c25d85d102820da420c841304fe27ec30b4037832a1c1422285e5055205b43e5401193ae0a4c1998339039200dc4a484b5032a0fec4eb8705013a2b6c56e8adf062a2894008402f8daa00bc26c86d085b3179425f419795b22b740cb87f2850b036406e80e10716148c18e87d2829b12cc1fd848d05b2063456c414995c62b640008149029a052456e8ae315b2275c00080dd01c21c8c297815f0a960f1c3c884e9103a231432083fb063614620a6c14d0f2213a20a6cae10ab220c44eb82628293204c31a8149029a211451d8a25050a225c4294285908a289451d8635029a05245298a9d1306204c04c884b0509214e44480fb10c1212e56d84b10f622b7a422c635013e0ca457048278b0a207e10e8156903b00044af47ff8c82257a2acc09f0ab104be5718575025d0dfe1c5837e88d7135c235452f8ff2177a1a8c94106a1043e087852f08e91cf678289f31e0d19e625c82d880af151402b44db95ce22f439e444989b62b8a0a7c449029e19e472b87fd9de627a425447fb8b0219e42c4c5891c391f1e35d8ad904aa05c402183a48d8321ec43a88648c5b20c43604231846218b467f841c895339345708ef309510e961d28ad88d5b34dc56d889b0d5a12b46a784ec8efb13043be44618142025c230437b86f617ba2e9c7c70ba50d6e1d183e683f70c0c0fd8e8085371b4c4a6401d8786007414d835a89b70f0c16189c885eb0e0417a8504823b095404880af023911ce12a8472879f1aec26d8a1886e3079c0f183ce86d717bc4e185ef06d60dc441d47f395ba17ec4a747eb95b207b43c547e78a8a0a9c49d47df886a1d3a3a0c41d09d9076656c81dd03b2059c02182ac851b1c8c31340598e820a3402c81808fab355c38c47d391ee2b8207ac0f50c5a33fc36c43dd95c2200c54383dd09151efe3a687bd98f2096a3c1c00b086a166c37a8782827704ec56f40118eee004233cce390cf11a3e71c868e8f5738dc3474279903e09e23d2c81f1c451e663f98278843f35bc10f46ad9ade24a2105c20b1a8d02c60588d44886b02c46a3400b8162002a118c23108691646118859081eb03d421a44558d5a2b6204ecb5108a9023e04e8adc80ab015456c4089811e022212ec25d15cd11b644f8ae28817102c56f43d392fa11b20e6c3d303990a5e14b8ad88043008456c4765943e2b9a393ca830fa51b264b488fe8d3b212c57344c5898a2b7a333c69d15bd006e00d8ad881a3036406846359056199a09fc13f15b914a6072852883ff18d43228c7901ea16440588d790f4a1b246a381ff0186256a31ac33b0d6518ce2ba86348817192431942019af233fc1058add1a9a080445881ff0f4a102a359ccff041606143648d7903fe256c3b286b30e4d1e3e1e387bc8f1322fc3f5478392b607fa205c40b12b51d966a3874e8e9b03d42c847279a8e350c244470987f61aba37acadd1a9a12b443146c98016351c2cd4543857e1cf2237c8e915c1102e6a38d5b0d910e3656f825b8f9a220a100cd4d15ba002c2ce859b095a34e46a240bb9dba268a04fcad9013e2e5452d8870813f2b7c45d88b9013e066c2a787891185027e571825b0e12275c4d78543116a027c1e3838d0bca0dbc046801b08dd027e100895f0176102c04f86f50e1222ec45c818d09ae1c42384cadf14b622e445d81d3081a289237ac3c706de021c05c87648d5b0f1c21780430312062c3fd4583810e2334089454395be085c45d88b903a61fb226cc7c711c904ee56d80950c1e1ec409d425b95b622ec56f88b903a627f2036cadb0c1e01b2123c24704b5133670a8e1d0f0113163d7890688db20dc3c744558c821bb21abcad9042e05cc4a8431795c60b0c1ab425b908a0c5a0e6c25b0a8615c40e643b395c615ac1d4854887131fd44db84950855016e02d88da867f25242a4405b80b606b44eb832d15c6098c03b883112920e242a789d7035a098c571805b065a20c403b89490cce294c19f438996ee06bc2118a170cba0a54266806a867f1fe41c48b770082108c1d9865d067d0ece3fc838916ee1d2c020868a87372b8c1e3839a865b2634571422b89b20f4c0e6405b80b62b620c8c191076505ae1d585fc80b71ab44eb8add0a9606b45718263078e190446284c502d61eac02d832d08aa146202dcadd0a9602443568ae313ae06b41318641045605ac3d5805b08da09545708adb15ba152c0d686450b0611ba356cad914762b740d68ae3078e195428588d10fe219142a78923000217ea355c9d7081d1a8e42a8ad88d3b1c5c3cc461995b213840b8861904aa013c4fc467795b20954355424b9c9e2b842c3824a8cdf085c167466d8b82040c337460b84e2182a315cae70aea145a1b7c087119a2022139cadb15ce2074474401395b220ec0c6878a801f005c007801315ce0dbc139461995b2013c27080ac8b6f0a8c42944ab9282) (ReplayFast.packedGroup 6 0x60211ccae71536144210fc00d1c11076e028817303b5084e12786ac83fb0f1c0fe40ff84262e1407f41f195ce0ebc41688bf03e1086e4b48a250c6e2784495854e83e32b9c4bd81f105c903fe07f8820842703fc48e41fd84aa1b320a7c693029d07d638d84fc81fb03f4256871881fb24d407e41f3859a15d41f841d5914a267404c40c5818a2b820d1c533142605e63248647071d03161d380c482ef26844be84ca82eb1c6c399416f8dde1e8418f41679e0a3c1c40289f30d2903de26b8ae701ee07a40f283fb0e120e7c25b83a3063221e428b408b8116109c0de4161859a086a093c7b10556049c1fb86090dc60a5201fc3c90d7202e401f4017905a237200ac017002a0b144f6414f8812060a088c93d1126217a01fc03f0221052e0d68532828f28941c78a1282871d4c292413983fa150a096cd370ee1044e1e483168143114c436833b12e6153a04bc1c90142025c0b740fd9a9e355c219821e81ef15041e586e081e319a40e48846819b382420740c595c20a3c291836100ba0dea013c18f11c900163508a2515c60f1c0288005065e085c34e8ae712e229d428285550b06009c570836313a617bc1af840c804f1ec430788b91176074c0a18add0dae1802002c0f7025a063c3cd802715c615d40288217078e247c1868a25105a001430181d312ce00043fc88730ec602640b683ac800b01442b5857103d22b842fa800515c20314057890301e214740668334800b0f1c09c87b10cea03f408985ef000a1a4c0de40f78f622b8c013812d0f36183c02882170ad615c407b818f078e15141868147026627341b5414783d22b7409c809108e605c4054823882671c6c30282710bb504b60138ae30aea1ec429986490c8e0e3c512840c825718dc0c140fb82ee1322013c6a102662b8c07d8ae1078e014410b891f0f6204b43cd80270256236a013c0fb1c9e04b438b86b3004e38046bc8cff18f21d34683829b04161b4c67586d9126a12244ad8799060a1e6c0c78051042e2b8409987151dba20b47a28a2515c60f1c453891f1d1a1ec4186812b0bea079c78b8139095a1f243e7814702961ec4056814f0d76180c0e5414f8eb206f20a5cd4d0f0e38243d2814f119234dc276412b831a085c028812b061904b60288a250f6204b429941479e0a3c1c402871313e61a54329412b95c6085c0288447025617941cf413381f601444168971144a085c09684e3074a059c0b88add0266063c0c6840c826729d44b8887115c60f1c5708217085e04cc447414381220c3c299413995ba024423981710aa6128c029862480d3063c0c682ee804f2b8c0288217078e247c07d8ae108aa0b1c162839302862b9c57180fb15c2115416382c900a21ec410b898d078e247c162839302860b7417083a7114e17c42a285170a1e0e2c290851d00d20c340ea84df03da04e401381f303ea0d6c57841398e0e19d4089813902c212520a1c977074904ce3d88a750f1223b445e88c281f71a8407d41278f6214b207dc147042e1ec4028894102ea03ec4b48a87100604cc3e7848d0eda08142ec843b0346085c571812708c61f240a1860f0f622a1c24688d502f21ec443481770f9e1f24109814a83472284109834c82f322b45108a3513ca068a0bbc09f0e1d04ce028821715c605d44a080fb078e183c3d88add062a11cc33a8533031e13940998a87000a23520bac1470f361b220a5c60f0e2a0caa0a3c6a11282183c57182170f6201445438a25025a03ec0a5814702962a1c30787b112e20c740ba89410a5a1aa20a3cae7091a19d43b6820508821f640a3846309621a2a0a3c147078e2b742bc817108e618643d0817902ee0af431442e99082286a15ec6bd0769052e028821715c62894096894101f62a1c1e3891f0c1e1ec4019882d057a2b8c01983c7042e01444b884e3074a05c40a58adc857b2b9c24685f10cea044c46a80050bde0c340c482c505d21842096cae3042e0f1c48f86490c8e1e6c1c7840d088e179415e4113810e04b4089414b8f9a2a1c10b8051029625c429989cd10e2063c07b871b061a23a42f88342881f1e943fd414d95ce1d1c20741278b8a250432d814d015e049a246c0c506ed05860f1816084c72b8c2ba826288bb2d44320872888ab126457144399176103a219cd3709d909ae5708e4f04d50f062a289d286d328ec3f840fb81fa03ec0a6412b95ce2cdc4a4821700a20ac41158add07161f342118703018a04ac1b484d081af078c0f3853b111d031606280d686d303f4339422b95ce15141fd851683732b9c4b58764825714840f281e9025621e40dc856f045504ae043812b0782044a1b0cae1051e148c19c413981fa04e21afc18f06190d66570828f0a460cc21a9c45908ba0e92187c1ad061e090a030c08502be01842b441bf95b62a1c0de81bf0ba61572199c82b0a5d0c9e203848f145a103218ec3b7013e299a0fdc1fb1dcd0c6e77987ab095239bc18485af1d0a16d440d83268633150429a8af0862b0f1c48943019af22b643698185126a10e435642b5855a0d7a01ac4b500690a4e0be85f102a607460e882b4850b0fac1a2421992ca00cc2f841f78e36284a0cac6f51a721dc20a6c7b10cf5050629188e6822b203c56d40e195c615d41804037868a0602008c28502922b640a689d7052600dc4eb81490526151406c80e115c2))))) (q (q (q (ReplayFast.packedGroup 6 0x12b469b81bd09da1dec46481fd128a395c2eb8187069239ac23f41d19c2a1e8c1a1409b9c2a22a47278e63068638247378e1d1d0a11e40fc8487128500761d5837103ce078c04d86b70039071e4608ae2836b2b8c05785fe821b043444740398072024412a81b502e22b8c1e385770bea20b446e8977031e07720dacae1007206d40e38ae115c629dc4b8831d0d3a02540b886290ec21fb20e3c7b1117214cc480854e836b2b8438d871d0e8e122a0aac83b0c7d047612a80910e6e0f1c0d481b102aa012408e41b18122154c3f982a5109905562a981710c36154413a823b09be1ba2046c0c9018e06c40dd832703a100e64b88ae3011a00e427087b114ea21c4385814f0c8e06b42248a25081a1c6c0e9896710661fe443a8098829f17d429e8533042e063c0ec40f987da0f0c44e82a709c225941b181c7082e27440b686b90821023657087b115ba122c45c808d1176230a046c8b90c1e1ec432486470e8e074c36b84fc8073236c01c8717011a26244c3883e811b17b401cc03912e101fe3d8882911860f943aa85d080732b7401c87cd110500e607c8ae10612398c7278e150072121c56e84ad1a9a33ac11b800b0b3a38040c284350dea168c2d483050b5a33fc3698c790db224d46ab8719115216047378e8500fe3d0c70a8f171cc635e43c38e091c3a250c0fc8e8d08f101fe03f818f002d01fe07c8ae10a6e03e457083091cc6393c70a8039090e2b742568d4d19d608dc005859d1c02061421a86f50b4616a418285ad0da633fc63c86d9126a355c38c88a90b0239bc7428d790f0e382470e894303f2099c1348ae3078e227441687b11de63c5c53a801712ee3a3438d89d10606010c4db842f04be085c0838efd0b2e20a42e682db05ee318c413826480732b7401c87cd110500e601c818f002d00e607c8ae10612398c7278ceb046e31e407a84350dea35e44ad87830da62b7467f86d9126a1e1c13c83050b5a38543d183431cde3a1401c8edd047e3a3440d87db1de63bf42e68ae3078e227453a887106c617bc3d88f17029e03e457083091cc6393c675823718f203d421a86f51af2256c3c186d315ba33fc36c89350f0e09e418285ad1c2a1e8c1a18e6f1d0a00e476e823f1d1a206c3ed8ef31dfa17345718a7510e20d8c3d8815500fe2b841e3889d06c617bc3d88107061a010c102407f80fe1c6c50a81f480ff29d457083c7113a0ecc30982890a12142c2b881b503ae27440b184cf058a0234404807f12c5053e7a1872b1e1e3c1478386df12b227d40018043029e0c3436e8107036b2b844168e8d0bde35e46758c7901ea1b4c56e8cff0db224d43c383091c9e38542568d4d1e2e398c2438043136e0c3410b859710520b6c631821d1c1613340fc830305ee09942c28d370419055657083c7113a0d8c2f780330fde06d41e3889d06c617bc05c8107061a010c08081d702aa1d9a0dac7ef0afa0f1c57083b30c260a2427c850b0ae20a6457081b5008612f416f830d089e094c077429983ae055442182c503921f7201ccadd01f22b841848e631c9e33ac11b8c7901ea10d437a8d7912b61e0c3698cff0db224d43c38279060a16b470a87a3068639bc7428ae3095a35342608283051e34dc27688c91c1613340fc829907d6148c01c843706b6062420b8451042e13a429542999e2e3d0c746847880732b8414784c1078e22741d383590a6e0fac29181c90bde10dc22880390efa29d2128c8c903f903e656e8a77063a1ec407c80d104a21c6c3a385d10eae0c5a128c7b114ee0c7427e87570ba1081653a897112ee21c4218835c83fb382c70e878083b71ea449c40f981f200143d886450a79043e1e3888e803b00740c040f981f2014400287b115c623840fe8add153a25ec1b0876481f303e438b80050fd903e607c80050fd9042e14183ac81f32b8c1e3835f0e36063c38e874715c2227453a897110e20d8c1b58e8d0e3a0d7c38d874715c20c247318e4f18f21d3467580f5086a1b4c67f86d9126a12240288ae30f62001447081fd1a9a355c56e84ad0e32002c2cd8251031e0f1c44e8a7512e221c41b185ef061a0a6413c83050b5a0c3c70a87a3068639bc7428597105203e416d8c63021635e400189b7040a08742ee8e0b087e0d7c78b8e63099a07e423c8f4314b2043c4bb81da86d725dc4e8430f944a0c3a16dc5ef073a198c3328661064600ec16d898486c3016c2cb435f800a1fb4002871b12e220a441b835e862f29dc365860f0b2e20a432389410fa61fdc3da844485b728b416d84e3062d0d7e2ca887f0c4d0d6e0c787ec869b35942948d628687121c2c0433b89720b1c1cb83fd0e090cd65738a9d03710cae570883b10f217bc03d83830669030e21a80c311c50c4653a82bf11d9007e54380410622007c71483d705b618343bb81be86331b7438f42e5944e0b9218bc61d13a10c5626b82bd87f60af2187c87d1102286a177c5390a310b963d787170dc90b8620389710a1d0af60c686788437014435d83a483c308bc0f040ff857a03fc30787b104362894231874b0fd1086e196821a85930b0c46942bd843619140d68ae300a207f456e421b800a1ec429e40ff92d22b8c02882bd059206b4322832d11a207f41e38add0436289419f852701fe04540c142c9800a1ec429e42bd95c2151400287b105e2016c29e429b86de) (ReplayFast.packedGroup 6 0x5240eb870915c20b4403f80a281530f1c0a68ae1111e155420d400395c6007c5738575078e0bf40018ae3003e0c54573400380062b743c886a70ffd000e00f8ae315ce15d43d8822b071612c426b83c7031a2894381882d00d623ec5b38ae10d3622740018ae715c214dc4e840a395ba02440cb409b913a0f02037ce6300dd01f61e1804d114501c64b9834680df175c73780678f561624347405781aa036438e859e8073323c3618c8c803f007c4168a3b1241007e00f803915ce190c27082a70a8a1f9c3d887d700ae0a9c27083d1029e06b43248647089220b457186b9056e23bc0e08067028d015e5708ae30d72015c4a088ef0d51019e3fc81d280af15143eb804f07a2138415387e70c861ae417f80a300ae0864037826c803f007c41687170f5e14cc3248647028d01865738ae30f1e095404883c706ee01243a186a70196097403885f0803f236c67582371af2385401c8f4515ce3c5c731806715c2393c184801f1c02121c0c286b30b520c142d6806104b61f7c054895b1d1a026a030c06715c20c247318e4f1c2a007c24386b30b520c142d68ceb046e061421a8cff1c021b4c6bc80391e8a3c5c63c86d901da24d4746848912b6026a00fc03915ce018412d801f01762b8a030c06715c20c24727801f02e23bcc01c8ae715c6018476e8ceb046e1b4c6bc854b1e8a3c5c7318c7900fa0f1c426815f01ea318c44e85f501da10d467f86b3083a24d4244895b04f207441828e6f0b5a3a1411f8e8d10361f6c77e85cd0e563c3c7828959087a19da033c7b115c6018400f803915ce183c54380670182183c00f87b115c600e457380bf04b602ea060c82d144a2504401867d10ca224406086450c5e01ac37189a7028a1d42060c171100218a205fc1710a9618a404883c700661a9c2fd81650ef606f2033c0610c1e1ec45718ceb046e35e400f8e1500722b9c03e825b030a1acc3ef895b00ce00e4573801f15c601f412d80ba80cf3804243882d144a250440180e70f3222a42d5886510ba22647468e151c022b9c0548e091c3a33ac11b87df12b622a473184871dba3d1478b89430636019c38940bb806606c2046c40502c501f60b8854b0f1e0b5412a8091078e01240f186a70e8617ec0b2807d00e60a4c03880c7019202340c781ba8153003432a406191b62b8c3d8803915ce018418480e5090e380467582371af2007c70a8f451e2e398c05483210c8a003429e8d37030a1acc70487d101621dc42d48e1d12b6250c454868f0b5639bc2d68e851d1a20b4731847903f22a1c4018a250182049c04c4061817e00e45738ae3003e018412d80ba80c320b405f836914762b8c030801e8177152c12a884d017606c2076cceb19fe1b64180406180722b9c2a58091078e0e64426825507f21a9c22c84e911be01844e8818f02ed02fe01c801f15c602a412d8d4f15c2183c07289410f62039c3228e4d1c2a121c6bc8e0119d608dc0058d370162166c12285a9060a20b43698f451e2e398c67f8185025a256c45485811cde16c405f8039003e2b8c57380a904b60fac08e40bf98c6139c317841d09da0c0470480bf01da055c464834d04820a543e3868d0d12221a076ce630bae10a4746847881532b9c2a583eb02e2186c14283f904aa02441e3815f0d4e13a446f8061101213740c080a904ba17ec0c385710a2608d445540e580722b9c1f5801f02e20fe42a5825501222b8c141810b0cd213a4104834f0efe08cc0e4838b0ef6157c3d8401f803e236a05dc04906a502863d780e501da131a00fc0a101760c2400f8a251c2a35e46a68add095a33ac11b800b0b3a380412284870b5220b43d880390da63d1478b8e63093a33fc0c28c790db210d449a86f50f0e256c3d18e090b5638742d689430d1e39bc7428e8d08f207e42318a87096223ea05dc01f144a20b43d88add15c2118c54384b111f5007e0d183091af233ac11b801f18c608c421a86f512b61e0c3698add095a353470a80391e8a3c5c731849d19fe31e436c89350f0e09e405d8e4f03a20c1473785ad1d0a3a3423c81f903fa232469b84ec817735e46758237003e318c11884350dea256c3c186d315ba127463c8cff0db224d43c382791c2a1e8c0d1860f150e3a3457183c700722b9c2a287250f621b4c56e84ad1a9a38547a28f171cc634dc08a81bd09e213b41eb86c70ef615f446485ab03fa0c6c76e80bb0982267c0c3840d021e063c2f541a395ba007c57084631d1a183c7268d7919d608dc6318231086a1bd44ad87830f6200e43698d4d1c2a3d1478b849d19fe31e436c89350f0e09e40e8830503b1007e10283091af233ac11b8add0072061421a86f512b607fc369849d18f233fc36c89350f0e09e42568d4d1c2a3d1478b8e6304761ec456e8ae3015e00e4573849d078e245410285370bde20b46bc8ceb046e061421a86f512b607fc3698c7919fe1b6449a878704f238543d1803b0c1e2a1c7468613003e00ec3be84f1031e268c0d1401f9dba1b4c56e84ad1a9a385401c8f451e2e398c69b8115003e13b436385ab04a20c6a11dce4f03a20c1473785ad1d0a3a3423c81f903fa232469b84ec840b2b843078e4d03fe1ec456e8d7919d608dc3698d4d1c2a00e47a28f1708c6127467f818518f21b6421a89350dea1e1c4ad827903a20c1474681d99cc639bc2d886d31de6)) (q (ReplayFast.packedGroup 6 0x4942b4857700c2048c1b2873706aa01cc0db403590060024007896b14ea0c744de8a250e75002600f818d0046154c0018075006a002401782d481432b8c2fc83ab07d211743968207025d00be570818d006a0eac017407587d2154c14f847108d5002600f8003031a00d425a83e9004605c40078a7700ea003c53b801f0006063401a83e9004605c42a989d70d5610e445c8ae30142074c26c886700120a9c1e1846509a901d625f897b10620c744e7807515c6058416882d3001217ec0c8805b013e1ca40cc80a280eb008c2a9800305aa2b8a004c4390d7e002453b882d147625ec0f781d3151a23942d287a90f66105417a82bb12a60a8403a85d5029a18dc1ef86b10341028e53b897b063a2a342fb86bf0012074c47282150b4a1ecc49284150576254c15088f500ea1754343815102fe068409540a184aa024457180af024a15a40c680350f8a0b541d880d3019e14fc2f0409b9c023854243859280f3000c2e7801e804701e400f80030046063404d402395c6008c570800300f201ba011cadd093a003c53b80790046007c26b8add00060f1c057891512e20c74438801b15222a6405183fb128211a405086a8814717a42fe88bb11720eec0e987270d52076c15d40a19132048203cc003003e003c4eb84d715ba2b8c5a883c7015e0e7457080790d39026e19d8ae280c3275c19a402380c2008c570806f000501860118ae10006007c5718b510756071a011c00f01f62b72007c023001e1c5c31140238046000c0308ae7003e15d457140238136008c001801f15c602bc1cb409b8046026c570806f0005026e00f80230456003c1c587af15ba12ec0508941105a28ac2e14023803e2b9c2ba8ae280233824428400f95ce007c00784d7057a2b8a007cae315ce007c04d8011004628940b883fb0a8a135c001800f07e618ac4ee828b0c821c2425b84af0df624641ea83c5077a028c4b480ff147602a44b480ff147624bc4df82b881530ae457089bf05d61cec40387e2814706343e080b702a9008e00f84bf15c62b9c32088ca8023007c0018ae3015200445738545003e0fec571862b07162b740118a25105a028a054cae107561f12051c80315c6000c00f8941015e219442e82630826124c0df80570c1a181c1c781048047026c001802315c201be57180af0735008e05184871af2380467582370016353456e84ad0b3a091470a85a918f203d421a86f512b622a42d58ae7003e026c0088a251dba20b41fd8f450006398c40189410cfa219444c81210e260dcc2d68ae31d1a0ddc18585b5075600347268e0910a201bc72b881b1cd63a0418180231de616ea008cadd04b6026c00f8ae707f6000c571851b0021028e04d801f0df6000a04dc01f15ce15d4571407f80a20ac203bc4b70771014e24e8d4e806f35344c54023803e000c3198969144a149c2ba882d078e25044018a870cfe217432886930c1a06fc2498394802306a425a83c7015e15d40c687c5072a205424d81cd107606dc0ac890f1369000e001802315c2004432287b1128200dc05a853c806f000c0118ae114ee183c008876d02761f4a011c01f00462b740b88553031a004426b825508620e94012810c8047096c008c05315c6000c00880230c8e19242f1801f00ee25241d383a9006d014e0018ae109161db43778746806f29d44388363078e227400f818d09ae1ec4512882d126200dc4e88add140a1c34211868a80472b8c1e3889d003e1ec429e82170136274c2aa82488023004400f8ae30006102c03f81ad00460b1c309826315c21dac13940238022171403f86470006102c3d88a2b0de225844168a3d01460044515801f15c61714416811100fe191c001840b0de228f451b871713b61dac0d684d707d2014c37483c7113a008c56e81db070221c44e940a395c2183c53b89410d221d6c15586db040501fe262801080a7000c2bf8010806f0f1c26b817104b202443f585768023007c1f48ae3078e135c001818d096a004418a82c7006e2b8c00f8011058e0c5400184b5031a0f1c26b897b014606b43098ae114ee13cc1db887106de17ac1fa89d0806f1ba401b81ad0ed6184c5708a7709e621c42f58345053500de571801f031a135c3d8807f15ba05c401b401195c6007c0c683e9078e135c3d880530dd202a400f84d707d2014c3748ef31af2318c2c8800b19d608c421a859b1c0209140018ae3031a1b4c16b83c71d1a398c2568cff083a24d4244895b0f3201fc0d686470ed600447a180bb003e00440c683e9078e135c53b890d10e222e41a2836f0e2102ee5708e4f06120c1403b85ad07520e8c06b878b02e235343c38e09019a39bc742881b04d216fc05d80f90aaa106a05dc85103f20c0c22582650b0a055c4648d3709d902a656e855302e209543148037035a237c1f1833c806f154c29983750f0a1c7438d810f08dd004626b83e90dd206341e381f3002215141b78a05006d01fe571801f031a135c3d885330a7a0dd438e871b042e10bc054801f031a135c0018ae30f6214f410b842f0a661c6c1e381f30022075c03f8ae0815323a4570810f0aaa106a029cae3003e000c0c683e9078e135c05181ad00b60cd456e855302e2095437f88df00a60e14235829f13a1028e0018ae312f6007c25a818d078e135c3d885330a7a006c38e871b042e10bc05489d703e6) (q (ReplayFast.packedGroup 6 0x289441688a5081a21d44678099100e1fe416581d303321ae40be896f005a252405b40c186121cd205fc3090b5d02ee4c9806a816f171c252403b95c2027c01d40b5928225cc4ba817f10661a92059c8bf09fd00ae0f3802a815f1c740ba40ab8f6e1c5c29940a9816201d2051c3c909d20c1a050c9b7048d0216787834b010901de03b85cb06963bca04ec3c708b50256105874e81131e8c044404783da011c156406f8d320bf40378f17088501ee76e86ce80df01bc03d408f8d76023a044c4870b5502167798f0f1e223c1478386df1df212140fd40838f9e140a040c21709f901fe369891080fb01840d3407b80c2089203cce15090e16a203bc7db0b91002e005859c80eb002c2cd40739e8a162a037cf450b1d01867a2858c80af03dc571404d83ea2b7a021c0dd0519005600a8ae280770d445704031800a1ad2017c0930451008e25a85e50d5d007602188db105a010c017801d0c3209540b88003038a183c3d88031116e191c011853d0fc223cc00288f90572222c51e852c8063074c0e581470436034200ec02f0006007456e402f95c602bc570803109c200bc4ba89730f62153c4d0863103a605b40cc846c8063000c01780310f6225d44b9864d105a16841c785630c0614f450186a10fa214b435a4031805e010c4b88ae1006234dc2cc8d791a9e38547a2897512e62e6c7468e4f1de61b4c78b8c790e9a02c42cd803b15c62b840188add00060cbc1d58056807738044168487048a16a467f83051a0e25343a78d4112b6026c2a7803b19d61b6410984ed1c12214472b8e7113c616cc23c824b02ae23246b18d65069a242c3ca86c7052a27a437e809880771c5c3354031800620b4017897512e61ec44d088291406074c3e780050c0614b435a402f80761384571804d1d1a000c021832f15c2393c36980af009e1bac0898031106218b47008ceb030a33fc3598619144a35e43df843500c235340fb8a130dea24d40c7871d12b61e1c39083110f3203347048f45060a010c001832f15c6013401880611af212b402780af15c20eac3698f1705e6048412d8e4f0de600bc3a288c91a6e13b202bc655084a17fa01dc03b0006010c1978ae300ae15c42b58ae10756289441688a51426138c0c7806f02e2151c570825513de02b43c58049003e17c4041827d0d4626ec195808106f901be571800300860cbc02b882d144a284c0c784e3007615c42b5817100060cbc2a38ae315c20eac057825513de02b43c580490be2115c23389bb06560efc042825b111900ee001804300ae35e42298ceb046e2b740c284350dea256c3c184ad1a9a38547468ae11c9e1b4c78b8a25090e20b450985a903ee063c38e8cff060a0c440308f45126a1e1c0e8806f15c6000c1978ceb15ba33fc03085710ad63a3457083ab00e600ec57083ab06b203142f080de80e706d476e8ae30076000c021832f1af233ac11b8add030a10d437a895b1c9e1b4c49a878703a21e0c70a84870b520c142568d4d0ae215ac57083ab1de63c5c1c882dd05c6245c69b84ed1192382c2668e5713d20f8430a80ef126d01be7008e0910a2395c73889e30b6611e41258157119234dc276405795c62b841d58057078e1522030c6d90f79015e0578ae280ab23b438d871d057d0046700801080872b8c00180430aea0cba021c00300de0f7201ecf4515ce3bcc135875d043e2142018c04f15ba0954018803595ba05c413b4031853a2b7401881710a8e13840c4820703c100c62f885b702f900be76e8e570ffa25641e881188057010c0ef402595ba353425687d48047191c06d401f95ba151c0b885fb124e023c02a85f10056118200ec7b10c1e18140e281d30a661fb436b854e80371ad444582a90d45003e0a08ae68013196432b832280072b8c0128ae1000605ac00f849f003e15b4001802309ae154c00d800f00121f043338255012202bc00e402580f2003c2b3401d878e06ac08b401b84ae00c2007c01f0006008c00485b9003a0ffc017800f003e0074200800307d2006c0c68803117622e4012402f95c2127c25082ea804b101c512848f0f3e074c2a6803511c9007601182550046154c004801f10ae0aa40b884d708ce1f040018ae3003a006c0078a75031a009403f843101121bdc0ce882d005e007c0c6802302e2135c0048553011202cc37b819d007a1a7400788b91176006c0e98094805f2b8401783ab055a01ec2bb833707aa201c15c888b13f618f414a403d803e0634011800300122b8c00e807f09ae154c0188857055205c423387c1001e29d44eb803d15c2027c00f800315c6008c0078a75001200742a987c102e2135c2338857055200c40c6801b00fe275c01e8ae1100620b415e8a250b72015c25a81a50c7a11f414a8131052202ac44540578e1225c4320809d044e108409b80570a9a147a01ec82d15c628940f481e50756028403b896307aa0ef4445832b08f60a5440187968037000c57180230036007a01ac03d036500762dc8553054e13ac1ff807c8037154c00d82d4801300242bf800e80132b8c01a8ae1001205ac0014009803e003c4eb81b9139e27544de8a95151a1244030803515c200240c6896b14ea008c00188a10c9e1fe42be86dd0c9a06dc2fb801d105a23d432587270575018601a8ae1003e0634011855300060b5412a809104b202bc1e3816b03c6) (ReplayFast.packedGroup 6 0x1ec039c073088601f203dcf0f1e220b5c03d40a18da61d0203ac4e105960a8c4038074812b1c5c038883e81172b8c41686b909c20f2405188af05960a8c477828680132b6c56f80090115024e040861915b9022e0018ad88013002456d832e81032b6457387b10792013c04a8ae715b2022c54f87b105f602cc26d81d30102052c12184cb01261aec1d281730446158423a873f000a03440a18542812b1dac4c489870f1205fc0e980d1000a1e9a045cae70ed20bb438d871d027101d6477809880df02442a98164803331e400c80a080c3038c07588d680ab289441e40258dc6193c0a2869f16da1572010ca25150e250440188250cfa1e7c49780990b7a05a406a400980122b8a009c0030c8e22fc3c486850126253a004c05507f62b64030817109ae063400489d715b6008401286ed0a42004c56d800900ba2b7a009c68104b2253c009810108ed01860048adb15be2b7402ecad900061ec453a833311da22fc46181d30a9e15ec3f6405595b22b6c56f8009105a000c46e833312e200ec38e871b03a6153c15f8685017a024c1134031825200c201dca7500aa2372010cae10c1e00ea004cae301ba2b8400483210012008470a848700de35e47008c630b222b6467f807f086a01d412285a901ba393c1828ae115be15d402e834d15b63a344168f171dba236c51286df1de6018437187b10eea025456c8407080a100c50984e309d2233c0568049011605f204aca0b056501866a7809512b6026c05f85b50b7e01cc0d3806108863c3c0c9881b0182395c008889b1aae34dc6a0400981ba2b8456d802115be036c037805d01be148c417400795ba1dd441687b1144a10b407089a5133229f454180990c72286c4498a3d15e605ec4a587c9027a153c004800681c32b7421686e3144a20b43d8826109a6180c0e5838f02fe28f43fc80991366224c09f87c910b1037e56e849d18f215d456c80d9105a35e42b585710f6202142168973071e153c41489a10c06252c00287cf1406098435a8a7d15060aea06ec05d15b62b7c06d80df01ba032a06fcadf00ba2b6c56e846281bb0fac159838b0f41032e54380ca80bb037456d8adf15b2036402e832101b62b6c1ee40dd81ba2b8456c8adb15be036402e8523105d03760378adb15ba2b7c2ba80db019103663d886490e3a0344002856480bb01bc56c8adb15be036c2ba882d144a033402e876d150e200c305879c80bb03641ee80dd0aea20b451280cd15b205c42b58571080e13d450984e3119e017405680490be2045401a405d95b21ec414a806b0132252440387f9067201742a7861f06f6077206ec2b301ba045432a40dd8aea28943d8838b09a620b406688db052a01ac04c893d0ff226842a7817f119e117c30f86031336157c50d8515011d036656c8adb15be01bc2ba802101b635e4416856b0ae22b7424e8c79010a25d44b989a11052280c00286b5022a0a52066c97503ed02161ee84871c2a3804631859115b233fc03f843500ea09142d486f512b622a42d58add0192393c04d80bf1a9a1b4c46d8ef31dba3c5c2f68ceb083a3a3449a85b50f0e004472b80c11036064c03b8073034e01842218f0f010a3c1478383e10b0e120409a881e81931db4064406f85fa01ba065ca25105a1ec44a0876d100619fc377860b13721062037c06f0a8a1ce2037cadf004220b478b80db15b61ec42438e151c02318c2c88edd07ba236c512830915b233fc77986d300fe0c2c2a2837f086a101c4bc8d3709a601d406c85ed0c72031451e8d410b4633ac2d4841d1d1a093c07e88a90b5635e41808e090022019c05f85b500de250433f80cc80df393c72b80c100de206c7828f070e7a032c24189f50682161c34b81571192091c276805318f1036e56f8adb00062b6206ccd370ee103564018a870dba1b8c30581828043186401040cd8f62183c17083db0dde0c7a010c02115b6033456f876d15ba0354302880a81ab000c56c40cd95ba008456d8ae301aa036406d83dd083e0be406640db95b22b6c0018ade819b200c54389410c1e289406680b513521a0c36e827f106623ac41285bd04e103660d680e081ab2b7456d802110062a1c4a0860f15be1ec406a876d08c62b64336827f009e23ac067871b04e100860108ae2819b170408185a6804b14741774021804a2b6c010857515b22b7c4ca80030f6214cc0664021804a0b34570857507922b6c56c8adf0f620634183810700ae0082012c02515bd035e2f88772804b2b6c06b802515b1035e0018ad881ab000c56c402595b6035456d80250199035602780ce819b1c7438d82bf12e229d43dc861915b9009656c861915b6033446d8024819b013c067406f8182206c779815d0b7e148c76e806e804b2b847278e0118c6164469b80a915b602c437a85a30e2e06146a080250f320c143698cff19d610741278add095a3534276836d019a02fc704871b1e2e3bcc24e8c7901aa153c7468d79001223246478745039e395c2c380c1103609a418480ca81ab2b6c06a871d022a28943d88a09071e180c2b981bd01321dd414a40d58f62034e57184e10c6205b401640cf944a1ec429984fd0c92191c0a3838f10660f3c1ab881881971dbc4c785cb00e6069c03084431e1e021416b8edc819320b40e2860503a6051a063c6c11149031638e8835142502de2c3824c805b)))) (q (q (ReplayFast.packedGroup 6 0x7c441686370e6601a412a837901a1006603a8adb065d002e03a8adb07ba006400588da80332b8c56c818d09ae001c0b8878b00322b9c04380090c82015a00ccad90032006c00480190a16001c56f8ae30c82002c1cf894915b6016c3d88a7500c2015200dc00b15be016c03a8adb0f6200a44168a3b0a7a00c4442401980ea0cbc56d400b80ea2b6c1ee802915be01d4004800700162b6400d80271d1a0fac0108f1704aa121c70a8d791c02318c2c88d37015209142d48cff00fe02c43b888e3115216ac4168ef3144a00fc0668e4f012a026c675800d017e004472b80c1103609a403d80b702ae154400c402780362b6436980211e2e00a42438e150012002c6bc8e0118c6164469b80a9048a16a467f807f01621dc447188a90b5620b4779807515be2b6c76e8a25007e393c04d80bf019a02547468ceb001a16d40088e570182206c0c9807b00ee02dc03981571e1e3c1478389f5090610ac34b8247119231e4029802c8037002c010800715b205c456f80090a1a142c56d87b1000e0954014882d00ea28944ee89710666216c06680c50a9e05fc10d82bf11b2180c11087791212006a00cccff15b235e4014882d000e01d456d8adf0f62318c00c8ad90da633fc6bc800715b60024631820f071a061c01d40199a9e00b446484970d2e0064448880d12ae009c380403b98f20e2412340218012001c0058ad904aa05c459e882d15c6190456c84d707f6021c0c68709145a26ec0ce80ba80172b6c03a832e800f01d456d83dd15ba01d456f802915b601744168ad901b200840038817154e28ec31d80f30c6e001401e40079de6002456e807d15be2b6c0058ad900ba0084369802900ea2b8c28580df090e385410085a91c02318c2c88cff00fe030c45485ab01b23a341c68c79105a3c5c6a68007019210b40708aa51526393c04a89991506026c675800d0c720d0405f80110076395c0ab80c1016e206c134807a80432b6c0048add00fa2b7c0058ad90042001401484871c2a08042d48e0118c6164467f807f018622a42d5807500ba3a341c68c7909ee142c4168f171a9a1ec446d8a2501921b4c77980cd1c9e025404d8ceb001a02fc0088e570182206c134807b016e055c01d8c8f191a10ac35e889100d61ad2010c07d0012002c56d8adf0f6201740268add1052012403a881109ee00844b98043120a156a024cadb00ba2b7403e800900160e3463c8d7915be01d4571856b0ae2142c0148973010900f635a82b90c4223f40bf832505d20f4a01dcd790439002e0058adb15ba01744168adf00ea00ec38a4021944a20b43d882950fd201ac0ea400b95b200a42438e0115b62b742568c630b2235340058cff00fe10d40ca85a3001201f406187991c2a22a42d5805d105a3c5c03a8adf0f623b7446d8a251de600ec0108e4f013602fc01e840301161dd436f86e31d1a16d42df80731e1e064c40d80c11cae004400683d90b8a1c5c0c580490e5e07ac09e866f0619022e56f805d007a101c452807d001213ec56d8add00ea20b401087b1022a01ae512882d052a01ac04c8949128e24f44038515066207240de403d8052121c7008adb15ba12b463185911a9a002c56c8cff00fe10d40ca85a3001201f406187991c2a22a42d58adf00ea017441680211c9e026c05f803b11b63bcc5128edd1e2e00f43ba86df1d1a16d42df80731e1e064c40d80c11cae004400685c505ca1cc409e82cf0f9e00140688080807b00a42438e0115b62b742568c630b2235340058ad919fe01fc21a81950b46030c3cc8e15115216ac56f807500ba20b40108e4f013600ec46d8a251dba3c5c04987c90f9e0014746808b052a01ac35a8947127a059c51b851515e629f41f7803c81272b7c56d8a2515ba20b4571811500d625241e38597035a1522045cadf15ba0452010c605016a008202ec07d00ba021e2ba8ae280bb017438a807d15b62b7c56e800900ea022c56d8adf0052021c03a408b8c92191c3d8882d144a0e3c010804701161dd421681bd0a9e197432f88110626010a045cae30f620a5403580bb0132252432f88070ff2153c0cd86dd0bca09bc373408795b21ec44168a2515ba165c3e487cf000a03440238081052a1ad4503853281031ec43ba8703055e10b40de8a7d0c060aec411405d95be2b7456d805c80fb2b6c197807595b62b7c0018ad880cb2a1c3d0404f92d20fec4ee864e808f18243a4402d95b233fc050402980522b7c016803f95b61db43d8860f1282200c3368a8702dd00b656d8adf00062b62014c61915be019456d8ad9009e00a40c780ce8053019446d802d15b201d40048adf00ca2b6c0018ae315ba0e341e4804f010215ac2b885010a0e2b8427084310f7600fc56c804f061a1e4c27083cd008e0a9c08482ff010e0294014402d805a019446d402d95b22b6c56f806515ba000c57180810f62085c29e864701b2190c1c7802c80eb18640048adb00ca2b7c56c807d15ba28941c68ae30792013c3d880cf0e361c7403a81ad0c8e153c19f838f0ff2031a03ac8cf144a013c571853d01a6085c2268a09007e01d4051407d95b6019456f8ad90006024c571406595b62b7c3d8807d15c200245718575132a14f410b8ad90116013c032829681172b640048ae30aea0f241668307008a2b8c2ba808a80fb2b6456d8adf065e000a03dc98f0b96) (ReplayFast.packedGroup 5 0x12b469b8023017e233c3d880471e2e001c2b8856b071a31e47798e151d1a121c416854506120f1c004825502e2024400d802f1dba00c456c825502e2006c04883c70a8a00cc1d38f051e0e2564242848106ce0ad4152843d0bf61e2c037883b00be018c17383e6806316d42df80731e1e064c40d87351cae07f412387f5007200c40cf811f09ca060c14a86bb00a22034444403193820ad2017c523051e0fac260843708a1002670a8d7918c6164456c8cff00fe10d43698ceb083a24d4244895b1c9e008c0038011074e003c7798d4d005a232470584cd1cae030440d826900f602dc0048c8d0fea26dc36385bf00e63c3c0c98edd0a460a3c1f584c1086e0162015c00f15b62b7c57185750f6214cc3248647071e289420640298e3a04ca013cadf015605e4229401195b60044012cadf00062b62008cadb15c2004445988b715be074c3d8860f0236153c299402395b21b4c0e8840f0c3200dc705401180462b7c570860515b61ec4307811b00ca0714543874b0a62176c2a78387002205fa011cadf15b6008c0018ad880472b6c56e800f0046081c570860f0f622b6412a8171006a151c0038ae3058a07140de811b0a9e00cc33485f104f600840c7871d03a6006c1388685047a00ba011c65515b1008630787b1038a1be2007c00f15b5006e0158ad8801f0cbc0074019813a2b8a00bc2c9000d00460e18182801f2b7c56c800315b5002e70a808880132b746a684ad0419001e007800700122b8c2ba88da800f2b7c56d80750012002c00d8006801300a42438e1515be00240078d791c02318c2c880171a6e02a412285a900160d3456c8cff00fe030c45485ab00ea2b8c2ba8adb01b23a344168f170a163bcc1ee803f144a393c066809b012a02fc675800d0022395c060881b04d201ec05b8157119200940168c8f191a353c362808112aa020a00bcadb00ea0cba007c00f002e236a007c017000e002400c800b15b62b7c01083fb0046003c57087ad0f41008e37189e1009d005e7798009000e00646318591167a002c03a8adf15b62b6467f807f004600240038019001601d456d8adf0042005a011c023004e0bc41ee402780122b6c0148adf00ea3a3478b84871c2a35e47008c630b2234dc05482450b52002c1a680c3115216ac76e80cb07ba1b7c727809b017e16d42df80731e1e064c40d80c11cae004400687e5085a0252011c20704120fec013802315c5009e1fd87b1144a277441c80e9071e19241ba402595b21b4c67f8d371af2002c1a68adb18c62324123802d18f20e346a74017866629d400b883903a500865718ad9040e082416c897114ea009200dcad915ce)) (q (ReplayFast.packedGroup 4 0x2e56c8adb00062b7a004cae3058a21ba002cae3001e004456c8adf15b61ec40028007074e005400482c1002e1384161863102da0e82004cd7918c6164456c8cff00fe10d4369800f000e0c540138ceb083a24d4244895b15b61acc03c8023001a002c0088e15095a0014019801f074e34dc1cf84251a9a00b446481fd0f46382c03380bf15be045474680190be23c5c1c68c790f62151419685170a660e2c014804111e2002200acad915ba003c01a80070022001401980d7002a17ea00cc0070046004400280450031008e0078ad9000e00cc00280230022001400380b90031008e2f8830a803f009456d4005800a003c00880070652009a002cae30056233c56c8023001e2b6c56e861902e209542a3803500222b7c0038575074e00cc2f88005001e2b6401a8007006617c438e871b119e2b740b882550a8e000c3d8860f04e206f410889bb014d001641680050d76023c4dd801f09ee012c140400595be000c3d8800712ce191c301853d000a1ad442788490ce100ae571800f15b62b7c2ba8a25105a01c406689a08047001c008800f15b62b8c1d3802b119e008c16083c90586155c2f3844d12dd008e6bc8c630b222b6467f807f086a1b4c675841d126a12244ad800f15b61acc56f800315c615d41808279005600a472783050022) (q (ReplayFast.packedGroup 3 0x2b640b88255001e00d40038011000a2b8c1d3854700022b7c01985f115b61ec44378009084a06240468153045e006c2be815b030201b404b400b95b6001456f87b100162a7c4b8878d117e22f40e986010af61fb2005c02515b5000656c800f15b60014285800d15c62b7c009800b02e21ec40038011074e142427c800114ea25c456f88ed117a074c3f689a10ebe0c62000c03500022b7c010809f0bb5000600084f9033603c40d74001870e005400085df0cd2105c11687c30be5005656f81d30c01003656d8ad900062b7a005cadb001e00140058ad915ba2b7c3d8850b00262a7c4b8878d117a074c4d0857b0fd9) (ReplayFast.packedGroup 2 0x15b62b64000801d15bd00060018ae1001200040d68005000e2b8c163826280070004003800515c60b1c0d6861280032b7c3d8800b0002000c057853280172b640038005062a2b8a004cae7000600044bd823880072b6c56f800315b10016000896914762292000c00b15ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008200400a000000440002000000000000080008400000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008200400a000000440002000000000000080008400000410200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008200400a000000440002000000000000080008400000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 82, 87, 103, 157, 174, 178, 205, 207, 218, 229, 235, 250] 0x40008200400a000000440002000000000000080008400000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j10.mp hpred)

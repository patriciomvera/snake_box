import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e25c4781f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea35462895)) (.fork (leaf 0x19a2744688b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1d439855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1131a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2ec5583b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e334658c3)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a228448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f43685d) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d44e83d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x108139) (leaf 0x1de39c71867)) (.fork (leaf 0x14227c4e821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x107151) (leaf 0x87)) (.fork (leaf 0x1722dc4b837) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1141dd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61cc29833) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1722d44c839) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1aa34c62855)) (.fork (leaf 0x19224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ba354668c5)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10f1c5)) (.fork (leaf 0xfa1b435865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746689d)) (.fork (leaf 0x1722644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xda19426845)) (.fork (leaf 0x1f62ec5983b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1cc31833) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622b454831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce39471863)) (.fork (leaf 0x1ba2744d895) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c22844f821) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12223c46889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x6a054)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e234467851)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1762744d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x121892))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ae2644b893) (leaf 0x130830))) (.fork (.fork (leaf 0x10915f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x13623c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e62d459893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1ea3a472865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1b235c6a8d3)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca35462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d432855) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x114197) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62ec598ab) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b63346588b)) (.fork (leaf 0xee1d439863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1141a1) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a625449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14620c11803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043f841) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1da1b42682d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x11018f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c64851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x109147) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b4558a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd219422825) (leaf 0x2023e440879)) (.fork (leaf 0x1822f45d89d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61cc31853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6589b)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x11e23445883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ee39c6b8c7)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4e899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x11718d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10c177) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b22644a889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1aa2744a893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822e45a839) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622b448831) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x118a2f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(conC h 11 (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10e1d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b62744d81b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45689d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778b1)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xda19416825)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba35462895)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da39462865)) (.fork (leaf 0x14227c4781f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1f63cc6d8d3)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa3144a855)) (.fork (leaf 0x15a2744888d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c434831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d86f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x17e2dc59897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e434839) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10f1ab) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf61cc35863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61ec39833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16a2744a815) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a2540e815)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19226444809) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea394718c5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1ea3946a8c5)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x10f18d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644a889) (leaf 0x107607262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61d439833) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c64869)) (.fork (leaf 0x1662ac51883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1101d9)) (.fork (leaf 0x1aa2644a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c456831) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844e899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1422741081d)) (.fork (leaf 0x17e2ec598ab) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b23544a855)) (.fork (leaf 0x19623c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239462865)) (.fork (leaf 0x17e2844f897) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1be36c6b8d3)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21b43584d) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15a2744680d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13225c4a889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619431843) (leaf 0x20230440841)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61d439833) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23a473869)) (.fork (leaf 0x15629451883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235464859)) (.fork (leaf 0x16625c49883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0x20220438841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c48821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11318f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12589a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c4568ab) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1762744d893) (leaf 0x133836))) (.fork (.fork (leaf 0xda19422825) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b452825) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13e2644b893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15623445883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a472865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0x1ba36c668cb)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1822844f89d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x19e2444788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x85)) (.fork (leaf 0x1722dc53897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43a869) (leaf 0x124818))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762b45588b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x10f1dd)) (.fork (leaf 0x1b22844c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16a2744c895) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722d454839) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d236464889)) (.fork (leaf 0x1021c437869) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227448821) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b44682d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4d893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2d45683d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d439855) (leaf 0x122814))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1101a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746a855)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ea2d459895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17e27c4d88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ea3cc728e3)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44688b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1722d452895) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc32855) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1161a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c436831) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c64859)) (.fork (leaf 0x1a22c448889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822e45b8b5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x134838))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844f899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x17e2dc598a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e434859) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1e634c59873)) (.fork (leaf 0x10d1ab) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1181dd)) (.fork (leaf 0x13e2744d893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea19431845) (leaf 0xde1ac33863)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61ec39853) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45a839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15226444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2744681d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1da394668c5)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1131c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644b889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1942a845)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61d439863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a473869)) (.fork (leaf 0x16629c51883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x10e1d9)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b635c69893)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c456891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ba2844e895) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x72064)) (.fork (leaf 0x16e29c4b837) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62744d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16e27c4c897) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4d897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x1ba36c6a8d3)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe21b435865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x115197) (leaf 0x105603262))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762cc5583b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1d439853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14e29451883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13625c49883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x1722dc5a839) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x2022043c841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1c22844f891) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x11218f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x103153) (leaf 0x5a034)) (.fork (leaf 0x17e2dc53837) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12581a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b45588d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1131ed)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6589b)) (.fork (leaf 0x111195) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x13623445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1a233c668cb)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4e891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x13e2444788b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5)) (.fork (leaf 0x17e2e45b837) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b869) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1722844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0xee1cc31853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xda1341680d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x18628c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c456831) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1ea3cc5a8b3)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d234464889)) (.fork (leaf 0x108a0f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1101d1)) (.fork (leaf 0x102a03) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d45689d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d439865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x10d1a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x15a29416825)) (.fork (leaf 0x17e2ec5983b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba35462855)) (.fork (leaf 0x13a2444688b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea39462865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1d239c728e3)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17e27c4781f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ea1b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10d197) (leaf 0x131832))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762cc5589b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61dc3a873) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1101a1) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b859)) (.fork (leaf 0x12e25449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a899) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4c821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x10d18f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x5602c)) (.fork (leaf 0x17e2dc53897) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e42c839) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x107147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1161ab) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d8b5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346288d)) (.fork (leaf 0xe618c29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1141b9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1922a444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1de39c678c7)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c69897)) (.fork (leaf 0x11318d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b897) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1722644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61dc39853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x1c62ac51883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1141d9)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e639471863)) (.fork (leaf 0x1422744681d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1161bf) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744c821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x79072)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2c45682d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1762744d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822f45a89d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x15626c45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc59893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x17e2844f88f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x10e1c5)) (.fork (leaf 0xe21b43582d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2744680d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f4768dd)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39837) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1422644b889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba15426845)) (.fork (leaf 0x1762cc4d83b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c629451883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b23544c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1322240c809)) (.fork (leaf 0x1822e45b899) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x20220430841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c4568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1822844f821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11518f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215429815) (leaf 0x5d03a)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62744d893) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10815f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235462855)) (.fork (leaf 0x19623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x104169) (leaf 0x1be36c678cb)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1da1b43584d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c22844f89d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4888f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x104151) (leaf 0x7)) (.fork (leaf 0x1722dc53837) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43a859) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1121dd)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xda1ac32863)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61ec39863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x15224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13a2544681d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1f63cc5d8b3)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c437851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b859)) (.fork (leaf 0x16228448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43d875) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0x17627c4d88b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be35c4f897)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d439865) (leaf 0x122894))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748d1)) (.fork (leaf 0x1111a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xde19c17827)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba3544a855)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17a2e45a895) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1ee3cc738e3)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa82151c28d121a0a8649b817885370b0c0b1408f811e1c2214bcb2d09260a5604f8204823f0e7c5998acd0529047608e811f02ed0a564018a4514010a4645f88c302d90a3e4eb8b32851b2cc4484813512190a262438708850f0c941918162850722f44b94281860e0c340bb427d9f923f620ecc1d91c4d09ee0ec8e2484f30764711427783b2388213ac1d91c3d06560ca8d3a84e7065469c4271832a34da137c1951a69099e0ca8d32833f067c696425d833e34aa12bc19f1a5109560cf8d26849f067c69241a5834a343a125c1a51a1909260d28d0a848f06946844245834a341a121c00b19fd08a60d88ca6844706c4652421d8362328a10cc1b1194108560d08c84835306a463a4213835231ca0d5c1ab18cd06ce0d58c64833b315c0d9819d189108460d98c44808f2c6c023420790122cca100c96f17de25ca0ffc98f135625ca0fecadb104e28ca0fdc8d1135625b20fcc5c316021e920fbc6290c562d0a0f9c1a30d7d07c65998801148a280a0f7c801148a20fa0ecce1b000238720eac1b9165105ce58f817102e507460468086838b1b24363887105c21432016c2e3005a0baa0ddc6c7175e1b120d6cc7d18fe069e2b28b2a834b340c0bf8d04833f34846918171965205c433b8b2c833334445bd8d12832b34bc0c18d3081a716dc0698b2e831b33bc6768cc116e9040666b81008017002c6748cd70326002c0d781b119d2063464b8ca71972002c0d881a119d206346758ccf19a2330465a8ca5037632520c9ccab16e632b20c6ccd7191a2da4647400b838a06540d88ca9035e326c0d68c8b035231ec0d381930332067c0d2818d00163f5c7ea8c0a8017002c60c418d831a309a0d2c1a51861067e0cf8c3e8333066462741938326317a0d3c1a718d906560d881af034206a40d58cbd197e32b46538c971932323c6438c7518ce07440ce8195188e31246218c37015e30d20e8cc5718a617ea0e2c1b1035e06846698cd5198206d465c8ca7193206ee6428c7d16ca31fa0daccc119562dbc65641b3836630cc0bd8c348367065461b41b1993a060464f41af834206b464441a1835e06c40d0819d032a316462d8c53188e31246218c37015a30d20d8c1ab18d106be0d48c76835b06b40d581a718d506b60d48c78835731840018c62835331bc0be8c70834f064c0d08c5c832706640c98c4c8333067c0cc8c3c833f06940cf8c2e834b06940d38fd51fa630220d3c00b182d06960c68c248343064c0ce8c4a832706640c98c3a8333067c0cc8c2c833f067c0d08fd31fa2301a0d0c00b1829067e0c68c22833b064c0ca8c38832706640c98c2a833306640ce8fd11f9e30120cec00b182506660c68c20832b064c614819503323f347e58c008333002c6074195831a30720c9c193032a3f3c7e68c02832b002c6084193983e063658f8c1a80172c6c606400980122eb4005418b80122eac005418980122ea4005418780122e9c005418580122e74005400780122e340054005800a2d4c0034183800a2d440034181800a2d3c0034003800a2d34003400180022d2c001417f80022d24001417d80022d1c001417b80022d14001417996422c7459f4177963e2c6c59e416d963a2c8459d416396362c7c59c416180162c64004415f9626002a0aecb0d0015056e585800a82b32bd4005415795e2002a0aacaef0015054e541800a82a32a04005414f94fa002a0a6ca790015052e53b800a829329d400541479392002a0a1c9c7001505064e1800a827f2704005413d907a001a09dc83b000d04e641c8006826f20dc0034135906a001a099c833000d04c64188006825f20bc003412d905a001a095c82b000d04a63f58002824f1fa400141258fca002a091c7df001504863ee800a82371a5c00341198d2a001a08bc693000d0456348800682271a3c00341118d1a001a087c689000d0436343800682171a1400341058caa000a081c653000503fe328800281fb192c00140f98b3e001a07bc59d000d03d62cd800681e7166400340f18b2e001a077c595000d03b62c9800681d3164400340e58b1e001a071c58d000d03862a6800281bf151c00140dd8a86001a06dc541000d036629f800681af14f400340d58a76001a066c539000d02fe29b8006817b14d400340bb8a66001a05cc531000d02de27a8002816b13cc00140b389de000a058c4ed000502be2758002815b13a400140ab800e139c00240a9800e139400240a7800e138c00240a5800e138400240a3800e137c00240a1800e1374002409b8006136c00040978006136400040958006135c00040938006135400040918006134c000408980061344000408589820022041c49f00110206221800880ff0dec004407d86f2002203dc2b5000901e6159800480ef0ac4002407584f20022039c275001101c6139800880df061c002406d82fa0012035c17b000901a60a0800080cf02f40024065816e0012031c0b500090186057800480bf020c000405181020002024c07d000100fe03b8000807301c4002402d80da0012015c06b000900a60338004804f00b4000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c5a252caa5166d128e3d08b2e89431c24595449f93fa2cca24ecaaf166d126e5558b3689332a9c59b446f88de2cda11ac235165d08de11b8b2e892f05f42a744798f462cba124c79d165d08763cc8b2e8357002426340c78492031c67b8ced19de18820c9ccab0b8e32b2063c479043a335c0c9821d19ae11e406381ab199232bc10c8417035a084c0d98445042231045ac8c428327330466381930355031e65580c719591236130823889173b741d08ede891326142da820085930b241658162890f1b641504485965205a40ea448392da2fb44b9444f966a10142018b05089d11fe5948165038e070a222c44518a9087610e8ce0885b10b47ce447b885a3e6a23cc21d19c506b60d68c80882f105c648447396561d1c386430f9d160c3c74644719b861d2c6e2446596561d14332871088c73b7449c8ede80ef0b8c03b82e488c300140bb445f9c0208546ff44599ba2374c6e18dc51b6e2e246d744579d16228c74644558e6a2cb2227c84f12d9112e1758b5705cd0ff659a8395055310bc13141c183822ca2131c405172a0ff2121c93512622d0a111c2a9166d08563e78b2f04c62cb43e941b5965e08fc11841b183d607a40b141af8afe182a0d2c35112722cc20d0c17b09f1067e595871117a21c320ccc6630e11065659686730e8a1ce2080c97117e625b2005c199089606540cf81a91a3e06941118215001606840d781b119fe33b46808cab036a04046568cef18fe173a080cc85193204046568cef191e17ca080cca7192a329465d8ccf0202339210ac215196a090c0c68cca8447090c0c68223199e339c0058d00889734f46a341999ab635642258d490331112e0d48d1b04ba09cc125cd3d1a8906a6125844b043a339c0d4822319a1112e67e821d19c2335c67d8cef16ee33b210ec1a9199a332c0da81ab833a32c20d4c19d042a32da0cec21d0896113c0d481ab088a0672227c1ad1905112e20b8c92888b31442918c52888738340038e0e8883391c0028e48887f39544278e56887b3c344d88f0a886b2ccc7b68a631edd10b65998f9907a63e5a214cfb903163eea114cfc100123f0a111c215197608a420b81af192d08561118429035a0852214c4171929109671c88291c7508161028b2c88470bc40b6884b12d910865958abd083719ac38440539652072c02982b6882f32342c08c8e837b3a1474c8e9b1d163a3473f8b991ced06e627f85e680d72ca40dc806b037910560bc818102ed104e426831288231414364440f87ae2a1c23b440b915e2d0a203c88d112e147c1fd8179114e2d0a1fdc8a507dd0fde2ae871287eb1c3c59543f38cd61c3a1f7c8ab02f10fb6599813b026628021f5c5a509fe13e21f4c1710b021ccc10243e78b4616940b643e59666280c5f28a0487c70f743ab830a87c3241c59843df8e0e2caa1eec75b0ebe0aaa1edc31b062205da01ec03d06360b921eccdc31b8a1d8c595420f841e2cb21ebc3d316650f562398b3687a72b3c59543d18c1e0eec1e2c61b02f10f0e206841916810476413892c81f704740bb803b01f50f0606480cb02c50efe1ce839b02c50ef6598890d17ca243a1ddc60f01ca182a1dcc90916610ede4ff8b32827b24b409e8922876b18e431d8b428767291c5218a41148a05e4319863516850ec67a88a491ea50ebe4ba8bcb12ed0eb659a8405172e0ffa147c28f06f50eae36b86d316850ea636a86db16850bc646e82f0874f211c0b643a58ea21d345a143a38f661e6a1d0c949128605e21cfcb29057210d41cccb7d037d0e3e3a98b42871b35dc6c6438b966a0e44216837a871324445984387966a0e44217837a86cf262c1b3423184622cba1c2c61d0d9a1f9a1c1cb2903862dfc15b4381946e2f9c51d431d81fe0c721bfc6610cb10df62e885d30c1d0dee1fe8b3486f33e040c38f8286d3262c1b4413d81da04f21bbcb2f04be0c7a1bac84312e90dce7a88f5314aa295c0bc4371935e0aea1b7ceaf1d890db678b81851e310d967d1836486972e6c23a433186960cc451c43698b52210c4ba8bf906250d9e2da8b01108625c2199c3331f590d961998faa86c7290c5208b4286c316a42f44359946a2ffc51c433995b60ce21a7c5a30a9d0d2e08c81150d7d0d263338178868f16d4580897285f703cc17d433b965210cc15b4339904e248a19ac94516850cce7d381891f510cc6085810d0d7d0cbe37d86f902d90cb63ce8bdf0f450cae08781788653182c5e1860c864f16bc2f34321935624aa18fcb2f03c208ba18ec0fd0d81070e0e18b28862716a44da8970822703d408981788617227444f8b428613179c5e185e4860703dc0bc42ff9042223217dc13502f104f609e817885ef223c5f5888c85db1ecc176423384662cba151c2a3166108be1178b2e85eb23444d5897685e3236c0b642ef88e22cda176c98b0b6a179a16dc2c1057a058a16ccb2902de10bc0ea429b858a0a6a097c923025e24a2169cabf154d0b465968165041d07b60f581e103d207b4596816315ca1cd4000867502d90b3e0bf81e103da2cb433a8658859b20944914237846e2e1c11942bb92562fa449442b994e20ade0de8b28856b1d5c36a87e685671d5415542b191222f9c44a42af966e2ab45fc8aa8855b27644ed816c8557228444d81788553124c23642a7934a26b45a142a5892a2bac59642a19266) (ReplayFast.packedGroup 6 0x1d743b0862887df1d643b087630eba0fbc5a14629915e05e2313ca7108662232312c7ff09d9188e59984b30b2e033406c86be8c13107402082e2841308245be820a8c0b19cc272460394e210022b5c2ab0ea215aa2ffc21d17aa1342280c501034117f61d985970a0a13a22fdcb3316860d8c52d84bc8beb1fdc40a84d48be71f143e683628bcb0eec30780db0b2d17661c38b288ba31a7434d816c8b9f170c3d686190aba262c2f545cd805a298a2dbc69b06fd168e2af86190bd516862e189850abe18643d985ea8b3f05e4155881d112d16763348178826f12cc09b83b689bf19a426f459b939a273c0b645998ff61352135c9cd04d5165e5228595948e05e22c9c4ef07222ccc55e84988b23085412f84d087332ca41cc82b684d71ff4276425b84b609ac5a0458f899e1e940f087c91659163623681e583ce07940b1458b838e072c0bb458984be08fc11c43d387a62cca2c3c9cb1665161601a802e8b0716ec24b456b86161d34155456993a6208426a4567930e0d7c59842779e4e3c0c13b45659dc23bca28dceb91da5145e75c8ecc8a273a447534511842639ea27ece671cf5110e7338e80887f110c21f44f99b92377a27bcdc91bc913d66ce8db289e736746dc4415882a3632122c2451ad1117e6a78d68888309146b144259a9e358a13ac25508be3a4a12ac213088239f2109c4250426095413a8e30884b109473442138976084c2898df6897711142888de0888b10ec27e8dca887710d427c8db4886b10d427b8d9e886b105427a8d8e882b099c2798d7884cf09141338d6483a305f4009828703a1091612782451aa10e163dc80070709021e0be80c9011a077c04342b58f6a001c15a431b863622a4459831108290d3e46c855702fa1bc42bd834e88532c1c45c404b8876012a128c4bb04a106760ce851a8367067466e81b3086a33d2127c19d049e10a466f442d888a10b21bcc3790a2d155622285168a9f3d3c7af454d9e9e3d722a5cf4d1eb915267968f3e8a8f3cb479e45459df609ea2a1cedb1ddd150676c8eee8a7f3b6c776453d9db23bb229dceaf1d8d14e67588ec48a6f3a1c74e45359d123a72299ce891d3d14c61388e7283b337ac0ec452f9bda0762296cdc11ba914ae6df8dd48a5337046eb45279b2a36a2005c00b1b0914960058d828a373374127419d8a360674659451b995e3322114cfb1045109ce7d7822884bb3ec47da424b9f5e3ed2063c0c71ad908460638d6a8017031c0058d6e835308446a940c78a36092c139825d018e06a468e451b8422355a28cc2111aa908a67d9822886673e94199442d9f2a10b228bcf93085911ee7c8847a8a2b3e3c23d43799ed60de2222cf6906f110f67b28444882f3d8c20b427b9e1209ea13ccf0704f10db6782836d087a3c421b6c36d1e39117e73c8441884a3992138ce3704e109be71a826e84af38cc12b443f9c5e0952212c275087e110471684251c7911062208e4a887f10fc72c41d99bfa0762123cdfb048d08666fc8218888737d410942758a2609d42218df308be380a221c4431c21144e6ee85119b8e13f66d884f99b3613de6c584f59aea13ce6b08267848a3532127ccf30365091621a84f304ce093c68a8cf1048913ce69e8d3e886b336c214ccaf198906b662181ac84fb31040d6422984fa08a42148fbe845308a47e3427d84fa10d42148fbc886b08a47e2437986f23dfc21a8f7486f30de47c44445888a3df421a8f72888b0de47c34417882e3dec21a8f70882f0de47c2427b84f610f478a427b86da3c8213cc279087a3c4a13cc36d1e3d09de13b843d1e1d09de1b68f1a84e309c413b84251c8909de2208e5284e310fc730426f84de09c42128e4284e31104728426f887e397a12bc25704de1094720426f8882393a12bc43f1cb9095612a8257084a38fa12bc4411c99095621f8e5a83b3076412a845f1c1509562218e18848f09ec123845f1c11091e2218e16843309e410c845f1c0d08662218e14842709dc109845f1c09084e2218e128423084413880c71a32095a108cd3d1a8506ce0d9826f04aa091c68b41b39a7a35020d6c219082e06b410981b304221112278c66f165513be4e88b32892b3ddc5388f7888173c0477f840b1dfe0d7c780440b930e2cc2203c7430e8e1d243a28407103a05e428f889107f6102a08ec495023913b6000884b10461fca1f5c17d0182027c04343b582f60faa1bfc17f06fd0ece5208a43076a0eca275c17d069d0b1e16381fa83df00140f7426384c62cd2274c5e9177217ba273cb2b0e222eec387432d865a2cba23ac475166d11b62368b3688ef11dc59b44e58e7a2cb2271c739165913863868b2a89bf1c2c59544dd8e222caa26dc73b1659136639b8b2c89af001c3f3433d867a2cc226ac0010fe5061e0c38a8489a72804599418983122bda261c005107d062e0c584c289a31e7c59744cf8f362cba266c90b1661132e0b88b210cf109fe000827e8993243459844c7800615120a2c17f02890cfe19f8b3086830d045984345868a2cc21a1c343166113160c18698898305f4043402f82f600ba0dfc1bf165110162028b3487ff0ffc59a440388062cd2200c401166912fe0bf865884130824596420b84162cb2106c20d165912f65018b328967281459944af940e2cca255c18b162112a65548b36894f2ab459b40098012))) (q (ReplayFast.packedGroup 6 0xccc38283650a2a1c7421e480f91aa26bc4b6480d84922f7426743199d160c64746480b8b361fdc26a48099d1a0c5474545659d162e6474642778aca09da403c8d512d90e9e42483a68fff017459447af8f5e2ca233ec9ab0cf912de25b8b05165d1fe64da860a8feb16e4656818d19ae18840628cc1049d16be2d785570dc20af23f9cbd707bd01ee03d81768fe32cb46d684710fdf36dc6e647198a161c6233cc7510cf10bd60fd8bc505e91fb64bb8bc512d90c361868b308fd7233c469816c857b234c2be8496853f0c8c14282bd053d1fa65998abd0e491f9e00682c5006a1f8a241c5c3090511666e984591b5a36da3f2c23516da08ba241c8d1135e120a3efc7bb0fbd1f8e0b183c1005d1f8627f81a08fbf262c28585e88fbb159c4c5866e8fb7370c3a18dc48fb30b9c5c782e48183030406181628faf3ba47ac8ef71e9209e43eac7511e711ebe21981d489571ebc52e84aa86832e3c1a047d38abe05e23e7c5cb0b9205b23dfcb2f0b961e723dec7ab09411ede4d589228f6b15643d8c7fd02d91ea6425854487472cbc2e883a28f4f06145a1479d812602243ce8b2e8f471f2422a479b8f362cca3d0c7ad0ac6179a3cfc00302ed1e763d585d1099d1e6e2698bcf095d1e6641284d48f2f07ec4d5884d08451e4e59481bf16ba07023c7c35d0c111df610387fd06791dde423859888431084595477184d20752372c4b5165e2c1459786e50ee22caa176c50b05d91dc65998abd11a21dbe4e58adb15611b963758b2a88431bac210463f9cee3a5474b84571cc613f22dec5bd0c7d078e37281e316590f1630c83c48ed7183c5de86128ed3210c4c589708ecf2ccc3358a630d811d9653182bf080119be1708b9505d115164da85c312d901c60398071056d14660c1817889e3128c5e5847887132cc41c484cc892b2ccc24a8f4b0a9e1c74337443f892a19ba216c4950859102e205854484ef13c42058276882f125420b436d88160db213ec27d0a31084e343843e835b09f434381ad04263a0212bc68704ad111613e81ad088a3792137c68704dd14c63438530842309f410841a984fa06a2122c1ad04fa0912063c27d018d095613e8687035a0952288c1ad04fa1a1c288443b84fa06b421d4275835a09f434382751d4d11060d6827d088112ee13e81ad09751d760d6827d088a377a20ac27d035a1052133c27d035a099a127c27d035a093a0c6c27d035a063221ac27d035a10d46dc45278016149a2aac4950aa90de624a8378887b125421e454989e215222a3c4f10a8d09e6205827884f7102c77e827a8ea713c4794475189e23caa2d6c5ad0b6205b23a6c16f04191d2622c8d971b411d0e3b0875d02f11cfe59586dd0e7b1d1c0cf473b82f2165c40e8a388e7329c41bd4737899a2f84264407980f205da361c6c9179e1b0a359ce8b06363a32186c9850d6500ee186803b05d11cd659b86f515be1292397cb2b0ac21d7c1ef462199de188467647298b2e272c1c047259396165c2594721965e1c7e12f82348e3b0ec47ac471b89fe1c663dd86c08e2f06b413e8d5f08291c5659a841d08051c460b781c08e1f35c436a470d866614541b287048e1713645eb84548e070e04413836314de28ca372c6e5165515ce3a3857309c514963d58b2a801709f4292870b1aba1c1c381800a8e17084400547078d2a3522278cf2309de3c9213ecd11166613c468941ad835a143413e47059f6e08a2381c1a9018d1c062de85c102d904b609c812d1249193e3278b2c825704d4095892c8dff04e4096892c8df702f406c860c815f02bc056860a8df3184405d860a8c8f186c28386470def2edc2f446bb8c3a187c5a146b38ac60ee21c4cbb90711137e3598bb709bd1ae60bc851f07a115e630c85730c21013e018804f005d1026217840889d715e427543098f76142c18444df96561d1426f46b396561d1433483f48d631edc2f746af8a1e00ba355c7c10465194659587bb0ca10a7e14f827e86bf0d7c4cb8b308d5300dc01746a78afe1d02352cb2f04be08ba340c9230d0224b407681788d4715fc49141b39ae2076c6b9419d9abe10920c6c19d031a06ca350ce6b1cfd1a7e6b886d11ae51a6629083b48d2f3d4452c8f528d2b35c40e78d728d27199436886c683bf36646d040f181f203c426441dd83ba077c0b14359821e046c1ac4691925a03b4491468f9b861d746e2465b8cb612fa345c7430d15181659687450c091a3608a83f48d171d245a146899daa3ba2343ce29040e38aa342cb2f04ca08ba341c0cd01721832340c81b125a04e444b464d8c9a0a84494431f84c20c7a33fc2ab02f219f640d88968c9b2f042bb864c81ab1b0406a86c68cf33ce433bcf491eb106960d281768cdf155421e83330a2a092c1b282728cdb19ac35f46598e8e05e232bcda11b6d195636c86be8ca72cd4217837a860715fc494812f06061842328c6650941193e3a3857709b519361508179103624b2325c557092d192630a8bbf0c1d191e283861b0bd9191630c85750c21190e5988805159a0ee2320c637166918fe2bd84968c77264c28586398ac61eec2f3463788660dea31ac179027604cc24f463381b6035c2f44631894203c41fa462f916222b45a1462d8c3215742f5462b966619ac53184b2852729c42004207840e0a4c598462992fe26341b143ef87de) (q (ReplayFast.packedGroup 6 0x153a24ac97b0929064e4b481930e2d10fe4bd843e8a2725e428941ad92d2064c46281ac888b064c4b484448a7725e429d436f92f20dba122c193048914460c989690a2110ee0c98969087511060c984408977064c4b484ba8ebb064c4b4875c882b064c4b48414831b064c0c6438d92d20e3221ac969032610d2293c9690a4d002e4b4800b1b2a36aa199c97b06650d964bd8364934325e4755499f92d2364a4c9c9691b21143e4bc8eac808b143c02282ea8a1f264c28785e68c87264c321499d9372266e290888c87c7209c51e42b387c60acc185404d809a00ba4cbcb3708ee2e14237435f8b4e0f142f8404586be01122acc9190ab119663a28658932b0d7c171411582360f7c08a810b121509d62d389b90c8a1ae208dc10f023628e212ac96912f2064c12a851312fa09d2386c97b06f21c324c7c0071681261e4b4819308820e34383841489ef13dc10c49818a4607524bec5651ced25ee7cf8ae71f4125e675088d51d4525ae6de84588227044c3a5432b814602ac0858b2b0f5a12841fa855d06551d2e2f58bb10bdd1a3608d868c89c31d2c10d8b2c8227128408984e092d3361c0f18d8892cb2cd420e83fe8e932cb46d78dbb0e91258e30785d5034125863ea8f4892af212c426816c92ab02a405285971665254e5998a45095d254627c8212929f2cbc1308753045d011602285e6929b370c10b8dc49297098411f80c5096a08e249ec1e317be2cbc25c88e8924f249c5fa89249227107c20048e38b6a244a26ac16d0fd61352133c19319ae1884133424f849e064a2dfcda31b6e238a0f1c1e30b7e2cba49cc80b1d050f8659889930ac60f82499cddb0f223762495c6e70dd205b2490cb35096a1ed2127c24f0c41244e3d98248922315fc497490f92ca25ac30547b5883a10021c4cb3107121ed41de490d806e1434361490b94722fa451d49098b661402483ce8b07b63a32482c2191b9a378a443ce8b0a323a32123c06f02ed019619e806506890866462821883b323142948dbd03b237442988de70a6e091c1b7880b0a7a3a0c2058e990a963ab4443843e842723141094903918a091a297c8c50a5d240646281d884ab231412a4511918a144213ac8c504e923fe55986ba91fb19a41e248fb8d0e1fa20c5c481031523e659784b511d123de59a8391080523d64688ab080a30124028820486d326d41b44679966e2afc46084a88a7339ac74281bd0a663ab429c8ec10a7a3b542058ee90a9620cc33c843e85a72cdc46482d291e72cdc58088d1094923c62d387ad0f49077e6e8845908e2077a477c2a5092628d2476c743165523ae59a841d07fd23a6597872116da1a92473cd710db235ca347c68f1655239674588b31d19238e6e78d9709e9238620f849e8e3b035438e86c691bf28cc5fd8a3491bb260442183ae8c13159c4c0860891b72c0404880890b961e5a3e9c7d316612366002817880db2cb4130820b00da081246bc57b0c152336580832f0edd1f4e3e982a290ef2cc4499887689072c04241437593560dd2465c6ef0de205b2436cb2904be0b622d1c86d175e168a462cdf10f8237ba063c0c71abe359a45fcb2b157a128245dc49f11732fec1db48af948e2cc42cb855f0545228e2bf86f8818303040e846ed9666134c5f184b28b7f1bb459545bb8b7616fc0b64891839a07245a045598ab2125a444c92317e22492443cec11eb23b547a48ee910661f52264cb31130e132218fc31f165d21ce2828872866b24f419a487790060e22439c0bd0d8521c628285e890df237c1db486d8abe18642f6486b91a226bc4b6486989fe17ba430cb2f04622dc411a452d958e0622294c52d0a52370c6e28dbb1b5e2e246d6475196662af41db468796562af431840ef8bd203bc2f345f3865a092425b8b368bcb036c05f86128a9317cc2f2454796660d8c5a18ac709a509ee13d854884af09ec2a342198432095a108c2111afd031e0638d808a931d442a442718ea23cea137c26f0d0e09c473a481984de39c2405c26f1cdd09e677c82788f832cac3e0463596562ccc3358a630c621b1c1fa80dd022e18d23b3c81910151c963928b3289e313c459746ab883a1d9a2b9c5731659137e26f8b2a8c4b1eb4355461d8b4e1f1430e860e8b0b2734312456991ae15a22c1c6e90ab6160a1cbc2c50b09074600681d0853f0e5c14f45bd91a616f228cc8a907b622cc28c47e58fca2cba39bc737166115be37085530ade125a2ffc5ff165d2176373865f0d3612fa2b6c6e90ada154c2c1426b918e09aa1ebc4b707ae2a2c1ea485983c61e2c117470f8e1e35ca22fc27d08bd215e10a87c9046d20fe4c285a912e5126e24d883d89722cd215ec6e1057920ee10a82610e171c2c596449d95b6127241ccadf09350e561c9839502c520de32f84a08eb71d6c5a1483595b60aba2dcc975075e08cc2dc48339dee09e2418c8c30af60aea417c05b005d034e0698282905b142c28682e29057198c25f4829965a097c0b4820e9037291440f8a36902b085411747f396561fcc25042bd8ab60af2141c98505051d4e06780d102c5102e20585468633202418c8b408e0b1c142318b3086db1d4c77a836c901b1ecc40648139ae20ea46b9420984122cb2408c5eb175e17b2243cd711ae61a7c243471d823205e2382cedd06aa3b7a2a7cb331e5e3cd47a5854f0aaa) (ReplayFast.packedGroup 6 0xc3659581990cd62b3438d87b1061903d63608b2b16662b341f283b7026e1ff438e85750c6215843bc878d12560f7c05680f50c292bde2bf8b2c89cf2cac33286c7022e139a57ac67510b92bce2b1841a95e32ccc2cb84b312a60d22577c71b02d90b4e59b86eb16020b4a41cc60f077607da306c613178e183237acb370dea20e2470c16300b60b6245cc1d302ed0a561348294860b2ccc3cd8a430bf50a0645c88e080ab05dc1408055060927e613482d8857b172415e48378dce20da148c29113f12bb636e87c908f12bae0b881d489e31eac2784ae9833a2b8e3838a3295b33d8421e45fd83a6070a274c50509d20364361455f8bfa0ecc2af881089b313642718bdd16592b5e24783c295932ccc3338a47097917ee59985fb14be2ccc2fd8ac9076d2b4e2bd892295a31d941db41f79482290c0fb4acf8a4601743054ac3965a124c0b782048e9b2cb4249874c95831eac49584ce8fdf1fbc5024abb8b361d720cec45f033a264a0d7c7c9035d196e338865a957310cc1bd40839b2e36840418b2a956b1eb42da84ce956337344814aaf8e8e0fda556ca3d17a628e2539cb2d15ca29ca53ac80b14e902be3e480ae89cb1f0c2724aab8d76184251dc9cf0cea28ea554c5070bd10f865f883e0954f3a642874aa592a211c4595445788ae398a550c4b511922cda54fcb2f03d6033c11747f1966a0a6c475425d9b421fc2114c25d04512a6e2918626952b26142d489789523078c375846c93c726e44f14a8f8cd2127a526c4f7149a08622cfc2ab0b3e147c1584a8d8d160fd2544cee504f12a1e40c8e82950b3b9c13c4a839b420762540c1e707d5299629f8a6494bb102c52e49d38b52274a466c5c7136a25d232ec8db1199020e2798a5280ff01fc04143e38cba12fa139cadb07c5092e125827294ff19d44ab448d8ea61232528c75314a129f64d789e294f71fc450240af8afe26e405785ba83332cac37387ad033129e60c6842494ef15d430b4a759d06295e74c899e92033b2428b48dd813e130238fc71f165d211636e88f08fcf28c44d088e509fa1f6c4a847d3935623723b3cae5104e237a2d2ced71dd10a5e0f38b2d04d20a5a297c0a701421f4a060c6690989004e00980150181140642285a50a01004604980970ecd003e008800f0fcd09be297826e8a77240413745318a5e14c2199c9010a610976199825c84970ccc125450f8a1e14ea4cfc50f1d810846108899e818f031c4cf49039bd2240a4c9cd7d1325233646888cc8b1f078c2c74a35946a2cba4a5c1e1129524263da8b34849b1f04126463f939e18fa275c55709d5190e3218b309093212448446f38de6273c33a85b68427295c1094a738cea1e8e596857f0f4529ae57286750d4d0a665238671121509fe14c827e8ebb242c51e8ae707d1132e3ae821281fb03f433484ca93470814030820c85cf268c2224045808a0b9a534cdcd09ed294e52985be89873b2476844458542165c26181788433111410c4a678b2e28f2512cee91449278e2bf8ae50af2184437c8597121628f4339881f0789271605a816c87a30f144e283d087b3370c6e283d913c529962058ee914bb20cc33bcf4116663cbc1d8867694b30e3427949f1814e27c252bcd970eb9130e40f8803098529565148a230e15268674b89a094a729346e6408381062d02528c2650471293e35d874a949b11c46d744f989f2084a4fecb2f0fca08dc06581b0826320740988a3c87df370c1f78dc48e77291440e8a3c8dbf02ac05280a90e75086e73b8e7e842f370c6e287db0436085c230427184e23d2211dc23b047113e623d84f88c7f1b7c4fe45e79d163a3447289a28acb147c3b540cd819a179a09dc9a10aca18fa098c13b0261292e6f38902947f3d445248f52946b1b743d684d080f700e403d4a339af6264a518ce95134107de0fb8596945f373473f8de3043239aa516c745098928964198676940f3a6429e850f08163b042a58ed5140d28760b881c294370e346d1447b871a13d21b2c47b06c9144e27e88870a25284e7368e7e94173a544d08ebc9413165c51c4a078fae10fa501c7d51f1a280a502cde30431280e7a48f59087a1c32500c2eb16b60ba225dc4bb042519de2a587d50cee10fa4ffc8a90cf927f633a882a93f7015c06183968b7716ec0b6852103410f761e9863085670f7415949f982da160e2bd858293eb13f428949f181420a842ba837088372cac566841a89c3370c2708dc493db141430d84e893cf147c319888e93cb2074454888e93c71d645a149e195aa2d0a4eeca470cce242c08681ba93b708543f249d796562b343f9c66b0fe527560f181e1099d274e4da8974819b03342f541998ac62b340cc49d181b602ec44746438ac6190a4dec9bd00111ae605286b893932ccc05180a70cd21c924a9cb331006254a4e3c8770fa504c609886e0938b2efc30a49c38b2e28f41c0881d138319cc0bc49bf8b2e0e024ddc7fd125526de3398380936306040bc49958e9626542f5404d851a03c40bc403180620132288c5110a2526a656b8b428dc3224c5da88968a03148428044eb8dc213aa4d3c7fd0619268e454817892f70c6c44b4979917a26ac4ba4969904e26e42bf8ae51111145628a8364918b261445e883f8b5226bc4ba4717917a26bc41f453992f225ec29c41d992f225ec0ec454f92f6)))) (q (q (ReplayFast.packedGroup 6 0x7f2408c8110aea03dc3094b5993962cca5abc243127e0d024d9c5b515fe26cc3b44b558ba21b025a9cb35085e0e442024b17966a03d2388cb29085e1c42589c50d0bdd2c1e2688b29042a01740ea44c98992081c1714ad185560ac2076c0f701da183207cc0f90b2d0ce62c0833891c32af44e582ae842308446b880c7035235245c08d72808f1434023476188a21d82437c86f165510d64708b288433086420ac41508692ae620a8ad08a4b2ae459a44218a4a10823a7cb13166505860b0874e93f327e45944a5394a62ca22ccc9cd0b312ad64e68b0689cf139c5944845956a2cba3dac7b5166914be3e48844894f02a4297434b966e0d2c2364499966e129c5fb8498843b087459748c3864a2c5a38ac7151669160e4618582834b069476e449d893a2cda5a8c92b0aae0a2200dc01b002e06ca5a7c021003a06ca057c0af02d91f4e10a87c90409154659781dd0d49103e2a887d2854b0a94207427984f23b9477384631d6a145a5a6c9cb09390f0e1a683c2952f078c1528a9708d922fe595866b11961eec45f4ac195822cba351cae50d452ade0c1848a91ff2adc47f4b4b804a0efa5a4c5970979091e0e08029048d21c620f8b330aba1eec315866b0c4621c42cb4b47909e2c225a2c84f12c92cfe59785d11581246e1e2891a967b02a459c49c581fe271259dc2070679069676f87050349199e33387249237246c48e861296730f140bc85750c252c9e3d9882d0d8111ce2398b2a8cbf197c38c4b258c8e05e2591c20700c9075e0e481d70375076e0bb858b03b606ea239c55d08e52c8620e87d88053070401481d4843b09245ec821c8a0f1eb42f485eb0a0e2c7e2ae85968e6b05c40ea434580ca01ec1a246f5966619ac55e813687fb2cdc58088d10dea2ff439a4393966a0ff41c98162963b1bac254cabd09512b5e2488ad68ec32cac1e9844907be1d841054b1b965e06c43a9868496332cd41ce8262962f02345404b1593562b6c41388d10d2110860d38420962719ac55e84b296232c1459749d3909e274a587ced70a86102c2a585550452145421e8b0d9eb23d243ea88331617130c7754a6394c62cca584cb35083e0ffa4a3c3d3157a265a49fc93f128e2d0a583c7fb0f312bae4c58646855f078c0f082ae95d32cdc3718add055d2b4621a8a04867326ac19c42ff93560bfa225c9570a890f0e1a983c2859b26bc166404588960112548c52311192a3e335875089db0ab40b682f109d925de031897694a7071c529471588660afc38a4a5382ca0702526c1a7117d28e655e876f91a21dba4ebc1bf02e20e644e0cb2d0f921c2a346c6310d1a05e24d6cb29086601744eb49a5966a12d44754981965e0f044c042db82c60b6c41742bd857a2ca21a0cb3106820cfa4bbcb3100ce0d044bb498384fa2ca46af8d6715d1077e6d087491b7a077a4c0cb2f047e08da3f9cb2b0f761fca4bbc06700c60cfa21ac24f04fa359c5198da3086a294c595470d887a1c32365c50b14c21b2a24bc6e9092d23ce5998b2b0d1a2a3a45cc59703ee147c307489188561002437c43b1499132e6d784ca902326e42ba892e900727043a0474f8e9e15aa386c3790e1a1454582824a8fa715c424b4599904616620d9cd711ae62ca40d988b88f632cdc56d88f28e5f209c4dc888c8bfb260444645cb931616d446a83748ac308044bb884b0f9d03d615f80f48ab705c451c44b18db2131a24fc6dd165a12c42488a90876f22f43e942d38d260ada0a8c581124d040610a8aea8187030c01740f59656040416984ef086603d420f840281eb2ccc5958101166e1bac3d58421159a19ac07a89cb10de1262080cb3316562b34335843302021a740a886e912561ff42cd87b1076d05460808b3316562b3433587ab0866106c2ad85d10ffa05442778ba515a10546599810116561eac20d855b0ba21ff434e8acd0cd610cc201841f0b360eda080cb33086604045d28765174a13bc5998b2b159a19ac1db87fd02a224ac38d84330f6905465998b2b0f56106c2b141018ac205445998b2b0cd61eac07a849f0dd20404219871482031b042cd85cb016626ac08044e782ca17f224fcb3316562b3433587ab0c62127c2198714893f0354273817910062fec24f41518866054420f84028ac310cc20f840282a322f45998b2b159a19ac3d580f508660edc1f281370ffa2244373892b0f9e1c5459586c10d8e1c7405981510e5e1584080896f07be26b44d28983102122465998b2b159a19ac09b83e50f5610cc31887150e3920463ab8b428f63107c3b28ba508051e861e288108abf0dbc29e430d95c226f2181c6f906050af644881c081eb0afc3d88b3309de2f2c57f8afb16561eac56680f5130a158c3d0855f083613fc4dd879a81eb0af42198b0516022cdc3d88b330f6a2cb427780f513f60efc0be81e7013e004c3b288bd16562ccc566866b076e1ff42e8830c81eb22f42198b050f622cac59987b509de160c3b280f4958b1a7c473817881eb2ccc5958acd0cd60edc58380f48bf71eac33586c6860b2ccc2fd8ac5060918562b08712857b0afc5998b0508661d943d88b3309de2c1421987b516561eac3358acd057a18541db8b078ffa17424ebc26909091ec615f8b0508660dea3c6c985138d18565998b2b13ae19ac566856107ca04dc38e40f596662cac3d5866b01e9) (q (ReplayFast.packedGroup 6 0xcf4248848f00fa02145a045019652209c45c8275147a1d740028ae715aa18441948205041a1aec2918061038601bc52d81da89ef365c437408389662b1c5a1402796662b344a988fd07c9004659a801107222cdc58088d10b25004659a802709de004406783bf0f61004659a83f9004e213c2778b330456089c2e288c50f6226bc1df82bf0b9e2cd401384ef0f620efc0648cd7109e1714113822b07f205f402f8501057e261c4138e63031a260c01f8049118a3ad44d78ef11e5e2ccc1168b010f2a1e1457d8aff0c8a22e4008817103aa148c0d7861d0c1e1cbc0a58051041e28ac35d84490ec62d5c29640118c8a22e47c68cd7031a09f4063800b1b4e14a46d1896b0a620ec47a08f61070220ac4858ae515aa29b46d786bb1b2e020c307861109ea240c28f8521123e2464405816d1dbe3b2429c801109ed173e4b689710ace25fc4c6807902e2173c28f85210fd620ac3c086450b2e28b41c0890b15aa247c5368aaa8b9f209c30e872f02961c0c53789e080f300fc024805f0b8a07540e080290a4606bc028820f089201bc4bb834100f20cf227bc7db09ed14064d7884f1666262c2e78aeb107e25c42cb87950f0a2bec57f88490a461cd428087ea909326bc59988490c1e0ca43f58917123a20ac33186710dda0f4456381ef116a1aea39ac73510552dbe49f8ede88c3253423087da96d7177426e4b698aba1d2a5b0ca7108092d7e2ae8178961b174438cca610cd61c624cacb131329197e34d865e8b7b155c2de4b038a161b0210ccae715be11d20cec1931b2e13d4127819d01062cac27b821909c21f6c00281b2906f20dc5954a8f8ce60c0a52ec2bf165210cc1bd4a2d904e2b845378a3c930f357c5948cc10c42261a4edc089012227064ab89ab111916365738adb0b1a2cda088c111022e1c4a4d8c5810ff10eee1dd860f01b605e2497c66b16a923a61038b330b2e272c26948e59cfe1f9e51887e71d19000e270800285d30a2c17448e197aa1afa45bc18d049e228666b89fb1981052e446814b112915862b3856090f72ca402b89f88bff12d425b8b2f0b8617fa17fc84b05fd20464dc81ae808b158c02246a9858a1aa23dcc5c3136a0eea140ca630501000e23887db165a000c4a681768f3f27044ed870a8d5b2cd416486408ccb199451645bf966e2b9c572847503c22cb22a8cb3505920dea01ac0cb006a20ba278cb2903822d840e142cd8afe2b9416644c78dba13c2260c57f135e1f242e18610893b1a7c4d881b288b3234424e425d83c22cac6cb825c885705b441084d4874b122c00181a482cf091c0b381768727107c5388404871b2b9c56f834a81331fac55a408b81160264260428f885610c45a041f39656157439f41bd91420ac2084cf6116a619da071c84f108610740208076816323444d5884d0b6625d405889cb166502c645b8ef116022cbc59a8b0315f22bf42d98b5f1cc6213441389ab15b623440bd8b69016202d40de80e30282042442685b3116e2bf457c8b0116062da405880b5166a2cbc0de80e313560afc43d8b35104e2ca4313826500ba0a3c0ea41099cee22345388263165209945998b6b0fea033c1df8393130a07cc14d806903aa04220f9cd5f13062b6c59a8a711ec20a4c484841f1a9210941d28ddb1abe08440058da70a520ccc75a8f8b1666209c5238a4310260e346d18dbd08b2292c4058e830a660dbc0f988e5027907ce74c899f03e63af45188e7f1cd6020c50243a58e9e2caa1a4cb4f0d6507ce7978ed70a862c2c52e40e3965e209c4d58adb11a222641588a7104c62ca4132805d1666075415b8b6b02e20f2c062881b0702291c52183b30c5225fc1d487b9098e17bc0718178837b2dc466b818d11a22b6c4d588270b662da405a8811116e2cd45808b2f01623bc45818af915fa2d7c731884d02f62ca46af89830c4e2bdc2028401057e0b0c73b888d112a29b40a08b3303e62f3c35686b51ae635240de857f0ed62a3c49785e503ee04e41d2817883e72bf456d8b3303e615fc3b585e5069107ce5998b3516022cbc5818567165a238439081f316550e961d284c4837b376c0c6827d018e002c6d38529066610941c68da31b7a1164525880b1d0614cc7978b33165e3d8459a8567165a36bc47088e90aa216fc6608a05130a18847358eb5042606f473f836f09fa267c4d08ebd1dae150c2058b0b10662dbc5988b2d166619dc7c583bf08d2114c22e803f00920814105833d068205c40b2806705161e7c394443f9d7a3b5c2a1840b0a962c3421f4a8f95b623442bf876b0ce624bc47fc13907890d2647f834883e71f045998abd151e19ac1a48207116603740f9866e96e3234456d89ab104e16cc5b480b5102202c445b8b01165e2cd45818af915fa107c20e8b3316522cac3a7866b0b2e07dc3b58b2d11c21c843e086bf0da618a2333c66702f12dbe0b78393079201421a4cb330b2e1e6c392813306912bde10a825f15ee182a358c55d0d612dae34281e308d612a45954b698b66213429081a109fd22de2d9809101121e5a214c429116d2a3e5478b32893b2b6c24e8bdb09491f9e51887e711523a2a5afc8d116bd2d9e33286d10d912d960b887ae96c715dc19a892e96bf262c2d9837481c703cc071892e96bb0db45adc9011dcd23864708b2a91d32cbc0ee88e8851f05c41bd828f0796) (ReplayFast.packedGroup 6 0x8ac1168011071a0e4c11385c5166a1f242bf87a3165207cc5b289af159d07ce0f9839303f608ac1168011071a1e8c50f81bb16650d9e3ff8b6483e708b400881f314e2098a0f9c22b045a00441c681f3104e28f20f9c22d00222ccc522807716522cd41318a71104e1d9c33a8b2b086626ac53887ad0b5e255c3138897017e07cc0bc4203817e225a0fdc22b045a00441c6820308722ccc1c98011045a17144688b01104e26ac0fd89230f6611d439583670ecd11d6425857d0ba21e9221cc203002208b42e28b0103f6213c3298b288827272c39d412f8afe26bc0974303935e1a8a101c22b045a004415e8413103e0d2c101838d1666089c18180cf08720e9c5944439935610e44e784af11be1ccc097812d11a6130221cc81f148a206c51e87330e7202040968474860708ac1168011057a104c5998a450696080c1c68077044e17143e4857f135e06bc21c83028983255c44b44af94e2098a23ac84f112910e629087eb010228ea209c22b045a00441c680770b8a104c115822d00220af41c680771666033c21c83a7165110e621c8a7104c510e641389ab11be1ccc33a89230fd6276c28e8b2b07c605e2209c4c10f9215fc4d786f902f203dc413892687c71eb40f943a7966a26b435643938dba2caa1c4c7f702f101de03b8b2d045a00445998b3504c629c4594842f0ce61d9a1b3ca7104c50c1e53884330377273c1b3407796660044116822b00ee0f4c1838a47104e2cd413181bb14e20cfc59b84750b7e23bc51e867106cf26ac41382e90b36255c4ce433f97fa09ca03bc307002208b40708076860f00441168b29166a10bc13142eb8a161afa085c9ab06cd03865998a47014e028c56d89cb0e5209cc0858b3507261c9203bcb35135603844138b33148e0044116822b0b8a01dc3348b2a80ef0c1c338810f12ae2a54598834b15ce2cac19582eb0f5a1e443c589cd07be01dc2ee85ba860f2cdc4138307109e2a54598834b11de29c41314307966e209c5998b090e7212cc47789cf0696255c54a8b3081c32ccc04b865d13560c1c41388d31356248c06f80e10ca10c1e4698089012a0044599822d04561714573834b1662261414183890f221562175c4b3072628f2174c8d315a50b4e3e486a6857b2cdc249834a83af081c56441bb84c610cc59441ab8ce20f8a0a6c92b0b7900460088b2a813305b41d380988257148c0b887ae816710e40d54085860e0ba2008c011166902062918a7103a901f62578bd1097901e64b88bf512dd004600886eb166e1ba4373878b0ef61e442e2839d07361d4c4d7807712ae25b43f5852112c501de4ab897080bf10cc3b24027877e01f2008c4ef0b7a004401388cf0ba1009e2de8b33004e03fc2db40278f2a112a008cb3500fa0e741cd87530b7a26bc1c880110f5a13bc599822d044e17140428171166a00442778b33045a08ac11385c507220e741cd8753135e009c2b3898b130a25fc4c680b314e618fc33186711652017c5988b35073a13bc5998a7101021cd4012828680bf04ac3e287cd00be0d8c1f88827147a2b9c56a820500a208345a183bf00c2009401181c300ee296c03c412b935e23c43228aff0a0102ce013898b131a26142b38b35073a0e6c3a985bd135e0e440b880110f5a2ccc116822b044e1714059839d07361d4c4d7822b044e1e14594805f14e210cc4ab8545104e26743f540b391e22bfc4ae895f016613bc53883f1025610cc594412b94fa2cb44d786450e5e209c45c8521147a1d74370816d15aa18442c286bb11620baa059c4010d561754307852303a9021641580b30f0a2bec57f8645010a29c445c890a810b26bc3228b351666100420f808502da242435585050cd6165c31586c7097a242c563814d0fee1aec0bc860f0a460b4a059cb33105616f43d688f10f8a1f3422587eb010a29c448586290825021659a84010d5613fa03ec4ef0f6101e603781da80bf05c403c8b4b0201009e59a839d07361d4c2de89af02e200443d684ef045a089c2e28027166a0e741cd83c10f5a17143a9862d135e0e440b8801109de2ccc116822b044e29cc31f86630ce2017c46a88bd11a22cc4040807d0c5a2cd41c884ef0a4600941df805115ce075c51e8a450b2e0f142f4850480fb1ebc0e1873507e2209c4f3859702f228f40028ae7040a014410683d5077e018403783d3004605dc376852c80bf2cd41c886711666198c31f839d07361d4c53983c10f5a171431689af02e20044277822d0456089c4b9878515f62bfc2808a711456283c2008735083e148c25e812b07a1009e27d8a71141e10040ea8523004a06bc1df8b2d00be00fc02884490922123c013878512e625c405987ea804f107c5388b3311e2183c57d8aff004e18ac5e88ac7097a1aec103814d067e0cf40dd808500fa0af2059c0b30d5513ee59a839d07360f043d685c50ea618b44d7839102e213bc59982270a72148c01281af077e014457384fb104e28f229cc39d07360f043d685c50c5a26bc5998227104e14e42cb87af13cd14e64d7839109de08b41138225155a28f45738051077e05ec3f5816d109616e227dc9af148e29142cb83c507a217a43c284fb0fd625ca296c0390fb1075e40f891a81032ccc59a8b290cc618fc0b884ef14e2283c20087350382107c040802503ae12cc25e83bf07a6081c01f8051067e))) (q (ReplayFast.packedGroup 6 0x37444a684e108c228cc6b381a91a9208fc59a80e31bb6170c21c40fb831a260a071c0e301f610845994423831a09f20fcc6dd0f5616a43e481f9136a1a6c34e82f109d6108a204c3910811132e2658dd08e4b2cb46d68471067d1c7e5948265166a0afc25a80f50c822cc41df88c3165a1b741b38ae50f451186270801b11ce1182265cdaf1b7510ee21d84ca8e2b262c2da80788df3022c0bb468190a6219c1d7436b84061a02136cb0116662cac3758a38816709b41b580b289972a9426546f78eaa05e2370c0e90b2d1b1642789748d73010c02086c0857b0af459b44a389462f2c23c46a79d6a146c5ad420384062232345c4ef04c519b634a8b28827704ec51845018b8e16d411744fd946226844be84fc886f2ca402e84370a0118de31b8b348cc32b94488454f95b62c72272c8e10d890586596816109ca0c2a24acf2f1e6a153c58284948cbb2ca40e18a9b03811946317830b0fb119362ae82ec8c5b017419d4611965e16d440645ed8dee17b2307c8c3077d17a621980f516320a1c59845cf81260224530850316a917165738adb069516ee12584b9045116e620f841d16661eec3364447815623b21f9cb2900ba1eba186cb2b0f760fca0eec1dd11b90af61c882bc841729bc3e68aff0619019e0328063088e082a031c06700c60d0a019c3c102c60b24019882e8b43077c5254593896e25ca177c3d5174a0bba2bccb3503e62e9438a42598b020c82111c1e5044508ee12c823a8ad705c457388de8ab3244c59a4539956e069229ac4ff0d8512b65b78edc884f209c3db4241848212b4213818a8a6714cc29a897d1d0514b64da882312ae2232212c24f08490e3e2bf89b90c2d058644f889d02c20e3c2b545078b6a26ac3b44501965205bc3b844fb901614dc741836f140d13a65998801148a01f2260c3b30a0d09765978ddb04ba28120aecd671465055e525890304ba376203ec07d166504fe0ae813f02ae2d0a252ca7106f512764e587b088eb1f2c34543c783c21c7a08cc10d02320e021b0c3c506c10eae45d8b32874f1e0c3c2896c872b1a2c26e439393562084491438d902e1fdc26a4347930a25e219fcdbb1ba10cbe59b81e105790c761df8640858f239c24e427387e20ada113c0a1044d08b62b185f0804b0e5401282d884570d745988567119225ca113c0a30d7107ce0f98b34844b0f1411241f388660afc3da41bd857e2422083c4ef14e20f1c51e410389de05c41e58a3681bf15e4069c597155902fe30786130b021f4a03bc7b3165624ac33585570941004641389ab045a00445948b3504c610bc115822d002207cc59481030b8a2ccc0628b2d019e0e9c08381bd166a01dc53880d311aa234c237846d07a62b9c05f8b2b0f5a2cd4599884f109a2d144ad895707fe166c4388836817f189c44b80bf02f21cec18340d3845608b400881f31652040c2e28b33018a2cb406783a7020e06f459a80770f6609cc42582270f2a171408180c5045608b400881f3165a2ca406783a7166a1ecc5388b33020e06f403b896d01a62d1c4268b4516620d2c57388df1246037c0bc873b060d089e59a8b33168e21345a282c715ce089c1a584e916610b1e5388b3311be248c06f81790e760c1a139ca710c4e225c05f82270d01037e282831d02da037c4e885ee837b2cd458088d111b60d1c4b682c70f6626344bf8263168e212c5a2865314e20cbc3b78adb15660cfc4f784130b2e1c7428287810d7e00241d54107845a004459486190aea2cd459985c504c629c421981bd045a00442e28103018a098c5948b3511a22cdc59581070f5a18b44ad8626837b09cc08389db0c2e1dec3c2840f162a112c0bf81bc84e72cdc1398521166e2c044688b5915b61ea425242739396185c3bd87b0844f2b9c2df834b08da0f4c59888d50f19041e2908227045607cc5968b29020615d40838b15037a05fc0b487eb040a2b9c49141bd820603140688011166608b4115875300021ecc2d08b31050e11bc59583d3125619ac31841678a3e06f2081c38d109a212c27d85c5166601dc4d7822d0022098c5388b35165210cc0b38827071a2d14260810311a22d6456d813d04e5040e2e28b3300ee26bc116801104c629c459a8b290866089c11581f3165a059c413838d168a1304425884d168e0e4c41389af06962b9c46f81bb05d21cec51e816d0ba2040c330850101aa1db423a450186962b9c4d78179027a15d41a688d5124a1db42378b2b01e60a221c9cb31117a0a841c944fb966e2c044688b5915b6129619784a48983147c23a888f0f021db406b84af81ba1b0a23ac0a50a3e0eec447438d8b8a10e459a8b29045a00441318433135e089c11581f3165a059c41386270a3e29c44ce8077166617141c6834b08da2cc446a82a1072510e6580886a872726bc4f8883106e2165c55d438d904e26744d78ae703761a0439d8a3d11aa1fac0bc846f16561b9c331834d07a61db4346434d8aea184407b892482cf2cd4217826280c32cb40b780290e9a2b0c0308166844b1eb45b442199dba3b7c1a6898f127d07ce4d581f316620e340628985117a01dc0088b33045a08ac11385c5044a034c2dc87950ee6213c47584e9138e0f4c10c864c871b07cc59888bd00ee17143e4857f135e1be4150837083f7262c1ba41f383e600441168b3504c610bc59441f383f6) (q (ReplayFast.packedGroup 6 0x1d623c3c093012e0b8c59982070b361e6214ac295165916fe73585be845b1eb411643e387c62caa3bbc16d0fd620943bb46a3896e25b2347c7890f0e25b2276c9b90d4511ce4a884610425110e736844286b308543e4822e85e311cc4e1426d96562af434383f506b205e2070cb290dca025c04d87b704da0ddc2e387970136024c1788b33165209b43db884b10461b945458a9d152613b41318a71085e038434744ed8dca2cbc1bb809b01260bc421381e10e421f0412f809709da2764411845d08d20e443de83e9034e28dc4f984a08f7b212c04d809305e2114c3be856711991ede04d809305e22cb416643fd82de05ac596828707f91ece582896c8f63159c4ba47af966a100c5d284008f4726bc2e187c9114515a63fd85688f1b0b1c23d471f94ae1c7c4be8e7e8f0700d40b142318f821eac1184665966619ac5658a5f0755136e2cb81790da2199226cc4db020213623c0c66b16651dee5308b028ee713bc4d2424f849e264c6af84248ee328bc51847599b2e2cac482859908e236bc23d474d87a62af41ea40f995ce17f407c89248dc31b842fe46a78e861d643b188a516851a3e4d5836a8bfb2b9c2498a3c8bcb2ca402e826500d5140e66b86210881138e51987070319131e23d870708bd11de563830a87e72cd42178b1887072ca413283f285d31dc459741dd944e288c0ee82e90b35077651389cf1442138c23b89cb070627344e781dd098d138e4da8494898f2cd459b84b702f6022459787010b02174459480f516620a7c2bf8b2d092607940b787d3043a2caa1c1c1dd177e28844e78a27092a2cd41c184ef166a0afc1bd44958112255c4cd4477939613bc59a8383166e12d413143cd94c2140a1c1c42f16510db623b8b2b07a619ac3de41b98b5a1ecc0dc432f89ea1d2217ccb37096a0cba106c423018e3cbc75a8daf031a105422f87491b6e16645258a871cd6295c73f8ed51462150c75e840b16163b4441987d5092a0db43538ee513ea122c3478950831306244a2894102f1077659a89cb166e289c5148a23139e28844e68bfb079a077425a8b2f136a1c045948427124e1db40dd87eb12ae14843058899035e03b410a812d0bca2cb40bc849302de2cac334820d165612dc25a81e30f3908361068743098a1b4427841dd944e288c2638b31139a273c1e68701136a1d344e58b37144e288c51084ef084e249c3b681bb11aa1fac4ab817b0a42184c305889901b603dc09c817903ba085451489cb17f613bc1978b2d16561964334837b098a0be41c141dd965e06bc596829f03b90e0e3688382898f26e4444446d965619ac4e6871b00ee166a1e6c9cb166e2cd42638b2f096a289c5148a23139e288427784270eda26ac45e87eb12ae2cac598817b065e2cb41e681e303d607a40d884e308da147459486590d5a1dca236c29f13b50f362638b2f13962cdc59a84b509de288c2138a29165620ec4e7876d12ae23544d58a270e9a288423683cd07e617f23b9c12d0cf91dc62e88610898f2ca45118427117a2cc4263821504d2295459544c7966a28844e78a23144e131c59689f9086e109c29189db0fd5131e3b889cd139e1d3459a89cb144e288c51084ef0f922ca43e784270eda26ac3f585d1098e0f340ea8523159e276a263cb37069612d42638b2a8ee32cac0f189cf0ee2166c4e687cf166a272c59b8773096a12dc3ce47738e9a13bc13145038a0608aa3b8ca230edb234c21347559356234c4b6474d966a10bc59447359656158c56687f28e5f213c15f89ab040519b66db8ab08c87398c52b871f0d6639fc5a7894d1cd6286c3f7418d831a264c6af8a7887c30f845984527882a286c3368d4887c3201456683e10c85039e29380e681f713cc27a85290e9203ea394c9cf0e69091621182448e3f3a6c4cf450f9d36143a299c8190a651a6640c8e848c5b202c29945bf90163a122d0cdcf120516666e78a04842308446d244f78422369a005c2110015031e0638da489eb031c6d344f3818e002a0c9c19309e5117e0c984f4882b064c6d1424f849e117a13ec24f04f906360c6845e871b0e340b6406180c22ca2140c41509ed088e1408b3283bb088c59b400d801a0772296c09b0a5901de0448076898f131c5974561960a1582215c957085514ee20a886e8a5f2bcc59544eb8c5a2ca2255cb4d166d0e4e4678392837b06f459a449d893a2cda1e3c3c7165d116656584aa888f2b6c2df42c184ca2bda01ac2c100690d6e22c8b3680630344162803085df0bbc59b424186b609020d5c9cf03550ba64d782e8887321042cc44218146111a203c847119e2ad2115c7ab125d07e64e58ae881cf14a407340fb949614ea073c5a10a75038e0718d5f0421038e0058d971b4a14a4199853103be376c6ec8b2b01c603ec59a8b050f2a1c9459b81e11652357c4c1825f116e06343fa823919ae16240738d490352359c38f8a3308c237446dd8daf03f2213434c41f9936a376c59a8dd915f62bfc58287850f222cdc0fc88d512ce2a041df826314e21fac2038a6a83f3209c18140fb8e4a2cdc6af8983031a335c07d869b0d3a2cd44a58d490352359c51984611ba236ec6d787eb104e0c0a07dc18d19ae1c942978daf1b7637442308a331ace06a46a4894b1669038e07d8ddb16562c043928dd919ae170c4da80c50456357c0fc8daf1b76) (ReplayFast.packedGroup 6 0x398c6af800b1082108c6b384e309ee14a405e87851bb20ccc5808f8d0efe2bec57f8b3301d23ad440b8ef11ec22cd476482150a46098c53884331cee0fd4596832f149618b449c836f02ae21d45a38e8d1e5e17ec52b812309ce3b542a1840b0cee20cc77484290749055e599881704c629c41fa8b350866357c42080bd16021e146ec80e9104e26ac44b8d4914f2398c00584231ace138c27b852906663e3475a83b11e823d845968daf065e292c316836f1e5e055a0a1c7c315ca1c9c5568363028624922b5c8271356225c7978f8d1d6a0ec47a08e63165a36bc1978a4b0c5a0dbc0ab44c59abe002c42084231ace138c27b852906663e3477888791d1a14dc1b7843f1496365c0ef43358db60cd225ecf8d1d6a3d847318b2d1b5e0cbc5258f2f0c5a0dbc0ab44758c96255a21fcf2f1d9208542918a7114da21e444582b9020201ac7468e771272295c76a8543081619dc4198ee9074a12b452386d102421312214c6cf09590fd64138ae50e4e109a0abce771d6a3bc47318d971b4236dc21f8e6b106239fc2088a310fce3a2c23d89ff06220b1a08bc69114cd03f63358947030d02f659985b5042a148c05e84ef022e234c07e83f5016e055a1fac81701fa07cc413811711a62fd446788d5017a13bc5998a391f1a03a475a85b51de225c41528b2d060e225c10182150f5a148c33585d1074627540088239030e065c3a6856b03850c1e6af800b1082108c6b384e309ee14a4731832f0a6208542918b2d08fe36bc0f98e77166a10747978ec910f20ae474681cb0a6e06941b7853d08161ef47748ed514ae24e428f8d97042e368433640fd822e234c6af88411a9229e4599881701d23d84764800b0846359c27184f70a5203f4599811717ea02f42da897112fe263441388cf11a617443358b350b6a085429187cd0f8a17dc29086290fd61ca41fc8154859f233c46985d10cd610cc02f87290e361faa152c97f131a1f0c3e586290e6105562778b350f5a055413941ff801a069c250819f0e9a03e637080f8822f045c2da89ab12da02f40ff80b7109e2cd420e84ef0b6a2ccc10a85230cd6055c0be80270d52147c20780370022165c1718845040e1ad425e41578cd6212c4ab8b3f0ba21fbc1678011047205c40cb81c2822f2ccc40b85b5135625b46af88411a9229e40748f611d92002c2118d6709c613dc29480fd0b79044656a83a8817702ec3fd40fd910639dc43a8e8d109619ac7978a391f1a3ad47788e630f5a17441fa89570c7e06ac197848b0a6214dc1b7853d081619dc4198ee91daa295c49c88211b2e368205ecb33102e03a40a485b5166a0854291826314e210cc73b89ab104e02f446a88cf11a604445a2896512e2080c44b82c5058625fc2c68171138a070c42281c7036217141838827054a0a8c33480fd0e7628f418d867b148210a2088c8d3119e235441389ab166628e47c68eb507623d042da8ef11ec2398c6af800b1082108c6b384e309ee14a43d68d490cd6174453c83f51b2e36840ef85311e5e0a944e7859b12ae14d438d8971029e297c4ef897f09420c3431885e10ba611d408b8cc119de36bc41085e7033a208a05ec817166a098c21989ab1cee29c45998a3901d205242da8ef11ec2398c6af800b1082108c6b384e309ee14a43d6897312da26344bf80b710ea212c5a38b451d1a35243358a79017202f42cd85bc817b19ac79788271f1a3ad41d88f41017a2e6c0888a470b2e04f42078447074504465568a3d145a36bc1978ad50b8a111c409853102ae376450d853702211636413876711be163459648238c5a24e452b8e6b06de208a152c7ad05462cb44a389d50c62171453342a387c6034a0c3c30d0c620fb408d81788223365c6db8836817b02f44a382a5165a1a4406940bd896604dc34640b9817a02e435f40e9902e22f4244877f022213bc2da8985045a22f456685630f5a19ac3898827068e21fc43a811b01d104462da8985045a22f456685630f5a209c1a38875168e2d142fd866b02221c4c074c445054203a419041498b6a1eb45988563130a2b3445e822d054622bc1de8669022224d449887130242043c4248aff15f62d0c0c384ef07ca05244854187966216d41318a7114b60d1c43a8186909322f424448418c0e335a41dcb0105e920de1b7847b1d6a1d64735883111ca1042418c6990e3d20ae6cb8657087d1dc63b88410904739fc5188410904336bc6db8b2d15621684230881f9b2e11ea21fc75908c22412208ceb5087d0fd605e85d1082109ce2778b330f5a1b042fd84b300fa17742f18ac7040e26541d4827282ab2ccc52d854714b615644fb8b43020e05541fa4819928e18ac1ff473190322ab2396c7310e56237a393c72d0e4e237a40cc52314e222145368101135228da40bcb3507220aa23bdc66b0ef508b605d80b90459203621788f68f33152c52b8798901719ac36548059d1a39dc53a480181762aa23ffc4ef12c91fee05c85ee882f0a6c4b2436586ca3d8420b47f585262e9420147ef939e16da3ebcb3302f2165c56486b709891ef63de81088c2b376c0088dd880db078403640f1966203c430a4569908215a23e9c45f12a2398c4fa834904a906e6048809303711f3e1c88a09166513864fa894d09c2241a12cc2a104b11ef677888328f6f0c3c52b47999daa1f5c38647979b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c408681c300e61b540c284ef139a166c4a38076830b2ccc0f084b5104e26ac1ee873b022e28f40bc896714860d8c2ae8897030a0a243288ad707a904c6599827502620fb4573874c85f72ccc41389ab0f5a045c5738a1505de1d341f484d306560a2417d832088ef12d40aa43dd96662b9c50a874d0965055646f8ae70b8a1d3427786310f9d044612f8b35096a26ac59885b50f5a148c1cc848500d60754131817109de21745998155109e0b1414d828707ba1e4403c896d131a25fc3f585350daa044438143dd909e1eb443987810b6a0f74290817d109e209c4d587eb09aa0e3436289f70c6212840bc85dd16cd0f760be89ab0b6a1eb438d86c10d2604843f5838d0a1a16143d881790cde0f741a24155896a098c59981d502e213bc42e87810022209c4d585b50f5a10042ac86ab0bf61c6c28686d50fd600bc1df817d12ae1fb44ba879115fe2bec4bf85d50c520552088cae1022104ae41389ab0b6a148c445888308660afc09581bd06760dec2ac8b3311be13bc2fd871b15c2217448586d50fd618a44ba443f8b2e18aa208ca1b087d0fde167841087573a3448386b310f2268c523855a817b02f43bc86e90dce255c4d587ed0fd614820afc15f13c10ade6db83f482170fdc0bc40bd817a26cc4d585b50ed22bec085877f0f5a0adc53888271356210c44b886310b62ccc405866b024611dc1d542b7817a26ac2da8769097a2ccc3bf82150f5a148c15b81cf1015042e05e84bd021615e459b44bd817a16d40fd88cf11a62c34599449980fa0f4c59d447590f2222c402443f9b5e36dc40f85a0885310a42454431950e1eda1a9cedd06a63b7a1fac90508c21d621a4cdaf10562cb2167ce63059d0c6e7358830863336bc5968e631272190c38f869f0eb239aa183c2c714350b3e15288e50d3e11ea152ce631cfe2394518834908f5086e290829083cf0e340bc40bd817a2c14599821b166a02f458285b513560a0c75a84b5108a02d47318d5f001621042118d6709c613dc2948dd906661b947c68ef116663d8476482150a461a6c3f586a310fe21d443e888312ae3a3473b85af0c9614dc5968daf065e0dbc16c8a4b1e8224e41d88a571daa150c15282d907623d045988f2f0816152c3868f591e921f544198ee91dba3b7c382891906a2162c0f342a59d6a39dc731800b0846359c27184f70a520ccc746853706de150c5988d4914f23cbc2058b0f0a963af43868a311eb239fc7a48e6b0faa20cc7748edd1dbe1c141a881b30391086e59b8abd13961262106cd5f001613dc29483330a6e0dbc29e840b165a0cbc16c8a4b1e8224e41d8879883cf287446f41c994361e5a0cdccc10419055e50d8a5882930d440d941438cea1d9a090c5d115dd03a6506813c817b2ccc0f38b3310821eb42918817029203a475a80bd15fe2bec3bf8785160237640ab81f31356209c0e484ef0436259c09081f31cee205c7b08e63098a19aa090c897028607cc40b88271356225c2778e631abe002c2118d6709c613dc29483331ec22cd410a8b2d08fe15ac0cd8ae715aa04841ae8cc1088218820cdc8df147a05c40808a4703860fe418d819a84372cd429188411666205c0a480e91d6a02f40ab81c91e5e13bc0f988271cee398c6af800b0846359c27184f70a521e146ec833316023e343bf8afb15fe16d47788f611d9208543d6821b102e209c4d585b51de221fc4ba82a5060d086e1fa8b2d065e11fc525862d12720dbc10d88751d1a295c76a8543081619dc4198ee91dba3b7c1d281a51292028c0e58a1d0f9d086e1fa84ef104e26ac3d88203022e2b9c56a812083cf2cdc5808abd13962b6c47a419b83362c82090c8271356225c1018b2d073a0e6c277841d042a19ac0f3832508ce0a1c14d80371642194417189ff07b604841038181134605c43eb41e78cd6209c20e818707ae079c0f2829b02f600dc590865105c60c6c09082070356067c2ab84d48393205c0f98827135639dc59a841d0f0a376458083b11e823bc47318ec91abe108c6b384e309ee002c10a826307fe2d145b08431058a0b0c3978897059e23542c68171038607240e581c7034a086c5968ae50e4e19cc09683e302f10b3e41389ab042a0fd459681e50b8a237c1b58171021e070c0c88145050e251c186421b9f1a3d844cb82171e5e120423e8d9706322a0a0abcd5f1082352453c8b330cd61eb405e877f10e6398c00584231ace138c27b85290f0a37641998b0115f62bfc0748eb5102e3d8459a82150a4626ac413815712ce0b3c73b821b09de131444b81430ad5086e41389ab1cc6357c00584f70a520ccc1d88f41042a1eb41318a71112e12f43e18ae50ece1c9c3798673124a04b40b887eb02f2070c19a853482af205c41389ab166619ac3d680bd0efe21cc7318d5f001621042118d6709c613dc29487851bb20ccc5808f8d15f62bfc0748eb50b6a3bc47b08b351d92055c2778f2f08ea3cbc41389ab1abe21046a48a791cc6002c2118d6709c613dc29483331d6a0ec47a08ef11d9225fc1528daf065e292c316836f087e045c56a8813143636dc3ac8e6b10623b542088543081619dc4198ee91dba3b7c382848b1292221c4ee8a3100be086a23ac97510fe21d444183f5022e3a3473b832f0a6e292c1b7893914ae3b542a1840b0cee20cc7748edf091624640d5847482af) (q (ReplayFast.packedGroup 6 0x2f4016832f0046292c3378475007201d2016c1a91cc600bc1cb804f0a1a330429c85b9049e0834368802c80eb3b5429c8a6480e71a7c0778812805b09a413a402b817a16d4004882713562cc459a87ad08f2078c37386e912ae00b41628b95057e2ccc439802b064a23541df85c516c2237c031836b021a14d2015c7ad0b6a2cd40048dd9017a357c196847903c61b7437386e912ae00b45998873057e0b147b08d4903521e0441389ab0a4601d459a87ad001202f42da832d1bb211e40168b3310e60afc73b8b95058a087457d8aff1f1a3d846a4852314e22c6414d807b09de0e7c0398049007e00ac290407394da1b9c3748957135616d43d685210fd60e344ba897f1b2e01cc56a8b4307521aec26b82b50ded01ee5368b310f5a21cc37481e31f1a3d846a487810b8a127c2378d9700e600fc03d859b0a4101ee59884810f5a21cc2da85210dce1ba44ab882713562cc449587eb071a16143d8892d0d2205e41a1818302320d5449f8351038a001c0bb831700fd01d603a83f9077e03f40b881d504d2335c0c68a79022101d64d588271662171429080638fd6166c08b402b89de1b9c37489570dba078c5988781135616d43d6892b0fd60e3421585850f6225d43be834307a6112423e820900de01d40318743043e01ec1ef82210cde1784025802b008d01ce75a88791d1a398c0d484f3018e14a4199853706de1b740f18ec916623bc4310852112560e4c2c0860103a2335c0cd402d8f5a00242da80bd08f21b9c374895703c6087457d8aff166a2cc43c088271356148c5998873005a23543d8897512fe05440bd892b0b360e340aa8159022e2b540a780230f0e298c1f881850bf500b63d680bd0b6a0024599887308f21b9c374895703c6087457d8aff1abe26ac5988b350a4601cc277839b073a04a40568d5f02522cd459889ab017a16d400487ad065a11e40f186e70dd22ccc439807309de1b7410e8afb15fe3e347b087811bb2209c01f810909de1eb459988731e5e1ba43738d490352359c3c0852310f2222c7468e77005a13bc5998957104e26ac2da87ad14c61c6c090839f0fd610ac34987b10efa03a4095402d805a1482084c0fd0312298c084852083132ccc38d83dd0fd6045a056c16302f6008c49587eb071a16143d889750f0e19bc4bf8a6307e217ec1cc869303a61b541a283a902f20d8c1e98ad5015906161d48398829f00bc1cb850d121a1b040a78b43024a1b34358817882b3209c3d68a7105260e7c2ac86ab0d26175413a80e904d209ca0aac8270b8a1ce408b4151864a235459988270bd20efc2e2873916120dac46f810d0bf504ae1e984b282532cd459889ab017a16d400487ad065a11e40f186e70dd22ccc4398073073a0e6c4ab86dd1ec235240d487811bb2148c0948b35166226ac05e85b500121eb4196847903c61b9c3748b3310e601cc2778f2f0dba087457d8aff1f1a3d843c08dd9104e04ac27787ad10e61b9c37489571a9206a46b38781104e26ac2da852310f2222c7468e770a421fac1c6897512fe00b453185fb073e1a4c07783a8825703f429087eb0212045c53183dc8253058c01783970a1a330435586c1049e1094149805f022303ec2b5410982e21b9c37489570dba078c41389ab0b6a1eb449587eb071a16143d88117105a2b9c3618295021a09d207ec4ef11be1f3c573855d0c8a0bbc134809f0ec103be0bc80e915aa2b1c056c75f031100b637386e912ae16d44d587eb0f6224ac2c2838d104e3b243d6802d145620b434880ad0d8500b61d886e70dd2255c6a481a909e626ac75a85b51de2398c7a0892b0fd60e3421585850f6225d43ed802d164e25fc29c8d9713d6031c1c081d915aa36844098a32815b04340bc407396661e0441385c507fe251c53182230bf6048423684b30252046409e400980121a6c3ca878b016a26ac3f587ed12ae16f2007c41108e22ac2004c25f166a12d40f0801104722cc42918781025600240cb847f0d52068c0e182b9073205c40b48287001e0b0c1fc858d1665003e25a8827135623ac5908773077e2ccc42e890b02fa291c4ab897a80132cd425a825f16621e0409581e1104e26ac2da80bd0f5a148c0888a71001e213c39783f90b8a2ccc46f8171038601cc36e86e70f2201e4403896d001226344bf89470fd602b429a8b670752290c0c4876302b205441074073904e078425a85c511be26ac44b807311aa0dac08b810f0d26277c1864073904e078425a85c501fa06ea007c9ab0b6a003c37386e90f22255c4b687eb0a41003e3d68b35096a2ccc439811114e2352412f8b310f0204ac73b8eb50b6a3bc405e87a516023e3403983251736235400784ef088e06ea007c4b51e5e2ccc53881a91abe002c12f81e10022209c4d58ec91cc6148c08b8ae715ca17146d783f1004e003c017804f1982243410b8539049e1094273852b065e0eac298853706de14f4205810910663ba476a8a57127220846cb8da080e71eb42da87a516022ccc439878103c212d4413852300e6296c58484ef08ee05c40e182fb12ba259c077867116ce02b43f540ef9356209c44b839b09de1eb42da87a515f62bfc59987810022078425a813103fe009c007802f0a1a243407786d502f20fec099854680e72bec57f8b0116661e0425a81e1002208e441387ad0bf61c6c360850d02aa) (ReplayFast.packedGroup 6 0x1c59a87ad0b6a262c05e89b3104e210c4d5850715f607ec4678b0d0af203f416182c503ca0b5416b8b310b962c64131829b09de03fc2778b3300562cdc00385cb104e262c2da87ad0a4609a446181d5100203ec0b8810312162b9c48a887907ae07bc08986ed0aba167207fc6450a4222e43bb86630dda0f4c563874d067a17f40d3808d14da293a07ec41d16660a4c3ff8203112e218c432885b00fa165c1d9855d0be103ee57d8aff131616d4260400983c20022077cdaf039103a615d811d07d1012e20a87071435011e0258046816b335c0c6862104ce108c19784110d2a352420a8820815f0cbc07d8a4b09f502b632c810a80ff041c200407b86360fda03acb33159a1ff43cd40738b360e32003c007166e1bac24e8b32800f001c2da8985045a0d1c05b887f10ea212c59988bd0b06086c4f8859b0532111201cc95715ca209c538826309de040c1c68081012609940574007817a001c59686dd15ca16bc302864f0072018c0bc851e80c702d45728b330b361cec40d887f01fe0e3201cc007165a2ccc31f80390fd6148201cc827060500de0c688a1049d00be3738072805b27ec3074023966618c421f400984be004411c40078b6a02f43d689ab0012001c58285f309a202d437387eb00e5001e017800711a6233c2e84007805e02d459a8b310046001c162884f10763cbc5998f8d057e39dc16181e51abe002c20e80091bb2209c4d58ec91d6a3bc473187ad0a461a3c0168007109e26ac59a802310763cbc5998f8d057e39dc6af800b083a00246ec8ec91d6a3bc4731852314e221e41cf868b1d1a071c0e581a5006e14a4199853706de14f420587bd1dd23b5423a8a4b0072147a016c72f00c613bc1ce83f9022e0a1c1cc803715ce071c0e681cb0a5200e41ea81a50666292c23e84810c5a24e41b7853d08161ef47748ed514ae202412d802d0755018e39782bf109e171446f836b01fe19a403a4039805a085c26540379abe365c108402f801216d405e87ad08f21b9c01787eb0a4100be59a8b310f021eb400485b5017a11e437486e70dba087457d8aff0046001c162884f10762ccc15f8e77058607946ec882713563b2477886c512fe00bc3978897006e13bc1ce83bf022e0a1c07e8ae715aa00e40b88a5b052a2d0c098811b070900de4d588270b8a018c290402f8dba36bc6af851f0a460e7c0e581c7034a107443c8e8d1e5e3e340058eb51cc6085c29583330a6e0dbc29e840b0f7a3ba476a847514960cfc6cb8210800f2cd40118b31017a001c05a8b3300561ffc20e8293104e26ac2da87ad0f021a6c35a857912ca1fac039802f040600b408b807b006e00e203dc6b50d361e04599841d135616d401787b10f0e0b8c2e88207081e2d22039c6e912ae1a3a01cc39d07362ccc0f283bf050e0f7407e402f92ae16f2015c6eb160228e2003c0bd0b6a00243d684790dce001c3f58520800f2cd459889ab104e008c20e8293017a16d4004821d0af21eb423c86e70dd2255c1018965073a225c3da81e315f62bfc1968b330ffe045c3d88ae715aa00bc20e85850f0e280401b81a3062a18bc143818b000e00ac1ea402f92561482015c47d051d008e00485b5017a1eb403d8d490352357c6b3802b00462ccc28f884f10763e3459a85b513561a6c05a87eb0d8a25fc3f6815b05860b140f28b310d1e0afc5ca80091ec235240d487811bb2209c3d680390d3602d43f589ab1cc629c45b0868b077e00b40174039912e01d4277839d022e0a1c573874d030d008e015869b016a1fac0048f610f02376441389ab1d923ad4599851f0072008c03f84ef08d2045c0168f8d15c22b5403986e90b7901ce6d784ef1a9206a46af8d6700e501fe0118b35001200ac28f80b51a9206a46af8d671ec2376475a807f0dd216f203fca5d16661a6c3f58781104e26ac76485d10b36018c070802d15c22b547c68daf00e501ee4d58b050be6134405a869b0dd21fac4ab87b280eb0afc42787eb0b8a237c031836b021e155c26e4023966216d459a89ab001200ac34d851f00720c9405a87eb1ec235246ec8eb510fe129434787b1077e008c2de403980122ccc015869b016a1fac6a481a91abe359c7b08b310f02376441389ab1d923ad401c85b500122ccc015869b016a1fac59a8d490352357c6b38f611bb226ac75a8e6314e221fc252868b10761a3c3f687b112ea3e3457d897f005a00bc1df80230b7900e601c84ef022e00b45708adb15aa36bc7c680730dd216f2039ce631a9206a42798d97018e14a41998f2f16661a6c3f58827135616d477887ad0ba2255c1c685850d1e1fb43d889750fb62bec4bf833f1026292c519862d1b420dbc6db89051cd620c476a8543081619dc4198ee90a72122c2e6811b16d60cc201ccb330f5a2c2401c89cb139a166c5a8899680732ccc4a38117103204dc54b868c805f36bc4458e7710f23a3443f8a6f16660ec4797869b016a1fac279882713563ad47788f4102fa0e343ed80730a5628cc6cb8333065e368429b8a4b1b6e0dbc23a8770804726ac34d80b50fd62ccc538868b005a16d443f897512fe1fb457d860314de06a46af8d67104e3b242e8838d0b0a01cc5198022805b209c57289230d221ccc4df402390f23a344458e771cc606a427984f50a520ccc29b836f10fe20ec7c68b350a460e7c7978b331de2))) (q (ReplayFast.packedGroup 6 0x13620e8041000e209c4d5802b166e213c5a282930ffe1f643c7802d111e22b44f288b1040e19942e1804d0ff20eec2bd829912ad021e42587ab09de0efc0be89570ba212fc33a817107360efc0f2809f011e081422d83ea80f719942a34077828e0fec2ba860c809b1f142a4815f14790016003866b0f5605a417181390b7a166c026800702d20b8c09c8cd704e62cb42da8d491e82209c4d5802b166e001442782c50c4e0d1c6af8b1914f20a1c14d8077010e1604194860d0f0a176c189407780563cbc75a8d490352335c0c684f50e923d8473b8f8d0762398c0718ef11bb2292c316836f00f50016003816905c6082c1398b2d0b6a19ac3d589ab00562cdc2de80bf000a097c0f0800901d608f403b852d119e212c3d48293107e1e542f186aa80ef166c59b866b104e17440b684bf0ce20504538807714e20fc444787d91166083a03bc077111d05062e8866b0b3605b425f81710c3a1eac200855903821b1c06a82fb0db6008c56b8ac715961e9a002c02b166e1eac335800704e62cb40b485bd017e001c1398d49035205a466b818d09ea1d246ec8a4b00563cbc2da8f411ec23e3400286e70dd2255c110892b1abe29e415a4005800e09cc6a481a902d2335c0c684f50e923764525802b166e3cbc5968f411ec219ac4d58f8d0b7a357c53c82b50ba20acc131855909de1c6c2da87ab0b7a0d740b685d116aa12fc33884a30d8e03542ef8171042a2ce414481c1000a047c4aa81d303b62c8c03e404d96622b3445e8563130a09ac148828d0e26174425f867106be141402641398b6a1b9c374892b12ae1fac3d4883f0ef20c0a057cec915f6082c5968827135639dc77884ad027212b407682430bce3ad4057413981d2259c45e888d1d6a28ac05789250aea179a05fc2e30b3616d44d588d5017e097c0f0814105c6166c2da8827135629c4313888f0a5a255c2e884bf0ce203a415b81391612035459c414184c6156422d82fb109620fc1d38302817f082c4d5861d0b6a209c2cd80bf135618742da882714e2189c447852d12ae17441d184bf0ce2128c57d8215056e2c2436380d502a60a5459c40bf84c61564233845b05aa14b442587a914da225441f8afb0bb60504314864905ae02fa16ac5d102da2d5425184bf0bae085416a43038bb6192217dc5d102da2d5425f85d705a90b8e34e884d07690b5e0af810285ab0fa430642b782e2119c22d80e911fe02fa159c5bd000e209c53882b313b6166a159c5bd000e26ac30e85b50cd61eac4138a710c4e223c29689570ba20e8c25f867109462bec03b83f1056e296c14a82b316710ade35c80d5041e1f6215ace6301c618b473b83b11de209ac75a836f00f50ace28284ae852b22940af873a841f22a459c407780ee0ffa0b4c00704e616d43d58169166209ac1a3884d125614ba0b4cb2d04d227ec0158b37005a2cb433587ab104e26ac0158b3704c629c4313888f13b6213c4258b4712560ffc03b88d506460a1c0f2817f02d217144ab86ff1246155c2c0820f09ba1d0c282828181ba1afa03bc7ab128e01dc2e8863484e716d433587ab104e26ac2d786dd0de6255c1108895111a052c3f58a6f075e05042f0898d072909b628f861b071d02ce24880b284b7141427586d909c908e64478bef112508b62cb807c844b015c35442218d3a1f8210fce630d4104be36e812e843b1e344a8421b803e0c1c53d412f8f9217fa028cafb025d0096028802482b70d8c03e404b84fa359c0ad844100960ada106c3ef12a107fe29781b9125507be0b685d10fc107662da8b3f0ba221343f041cd929a1aca0e3c1c714ad055634f88e702a902de2d380a7016d072e677863d19d9072673b8a870311071e5588938827739b473f813a838b115c28841bf815627d20cdc19b050106766e284211b85007e010801f120d02ae05080a30bcd006605480ab0bcd005e00b8019120d066e473819c83172cdc4e5854e8313295c22b831a830f065c0314185882e2cd203dce631d6a365c03d415b95c6093a0acc37b0ab213bc274415591b206ca0a8c01b0a71053e59a81eb063904c6209826c825f262422c412b8ae2154c24b4129904e1cba03dcdaf069239ac03d407f80fe0ffa07fc7eb0afe2b94166812f01fe196440141218f561a4c3688ac90d361afc3f58680823700442c44119965a1b742bb874709b1044e572857d0ed903fe3f580fe822317243aa410f902e001a086c817000d042e40b800680272cdc56d8678800f001c1db80128213148c0b881be81ff15bc0b640fd8bca1be207dc4fd1d7902de054822480c7148c0b881c280733d0424583731449009e46784388027001c05e87ad0b6a2cd40098b050e2a02dc423892b09a212d459b84828027001c4c585b50026234c1ba401381fe2b9436e80bd01f61814003864f05562ccc2da81fb119e2c342838afb00562cdc59885cb1356210c41389b30f5a2cd44c58579083a03f444b82d705aa0b145b0802709de00e428e88010f461ddc0468675067a11542288581002500e6572859702f20e0403186750072128a07dc6dd01f503fe00380ff0dce16d40fd87eb0a4103fe59680fb800e2ccc2da81fb119e2c342838afb00562cdc2e589ab1086209c4d987ad166a262c2bc80fd01f629c41fc872f112e251c44d886310b60acc4798b5f033d03ee599802b166e) (q (ReplayFast.packedGroup 6 0x1f202dca43141e0582021cb01166e2c14087402f9356210c5684027804e0014283402796022cdc5828bcb000a26bc2038027005e1dfc2e8810d11ad00be00287ab0ef5009e0028b01160a009c59a80f5166200bc5968407135e10cc59b87ab0cd6173c530805d135a230c16480430d360dec2e8839902b21fac277856d00c20192021cb35004e03d45988b01166e00bc59688c3135a0b2402e800514c219ac3d586c10086016c5828b3508660dea017cb35004e10cc5808b37179600143d5866b0b9e298436e802f0f9215fc02e8ae50de6275c03080fe80cb04840bc40618a12195202dc0c3077d009e5808b37160a2bfc5e580050f5619ac53080511356210c013882700b617443bf88d30af604341ba82b10c2e217c35f812506162b54491405b8f561dea002c00516690156596816f052d01363c981c314e22a4201cca63080500be4d7808f025e043a002c02b166e00142bc8005005e00e421b8b2d15ca1b7402e8433023216d40158b3707220afc219840314c6176425a84b701ea2cc414f835d0cd61eac4fd81dd160e13440b583fd042a058c046803b0b2e096a01cc02b166e00142bc802f000a00e44d7802b166e023c097810a80732cb433587ab0b8626bc0158b370722077415f843300721a6c34e85d908061fac25b812f14c6164c3d9804d042a16444958825024e01f43328ac91422285c4de813d017220e2026c49302de03d4598829f06ba0e440ee82bf08660b64388852300b607940308ac3010a0a742c08043079e182c35f8a490f8a1f3436d84b3027e0aea01cc02b166e0e4407a8b3105f20d7433587ab0b860afc219838b101a12dc09785f314c6163c10a86b9010a0182017c00500562cdc2bc8005005e00e40158b37025e001401c86f315ca01744fd80f516620d7433587ab057e10cc0158b3704c615642f484ef005a0efc08c817d011a00ec522871d0d3a17443f582cc80771264259403980562cdc07a8b31165a230c134802d00ba27ec1ae82bf08660dec4d6806b050e058c142827f007605dc04e8065089a019a017c02b166e26bc017812f021a023a017c039135e001415f843300562cdc0268ba5096a100c02a869b0d3a1fac225802f0b7901562e187ab0d56133c37386e912ae01e42f1404d8072082c59685c3135e001415f843300562cdc08684011632098c2ac84ef0736015403b869d0fd61514225888102fa15b42bd83bf009a1fe4309805b1596021a03bc39b0b861eac35580af109a212c4ab8077158102be03c85e280ef05f43c14039800a352466b802b166e2cb4582810d08662c64131839b09de0afc2ac85c3135e357c53c807700aa00e434e877f0fd619241d785da80730014596802b166e2c14086843316320afc2ac8263073603d459880af06ba19ac3d58e6301c61ae43d5866b08660afc58285590d8e352466b8d5f14f2098c277802b166e043457d8f61041606340d484f50e922cb42e189af01ea3ad47c68e631de23764525862d06de02fc3bc86490f7220e4092807d040e0d243378ec906360bcc01c8693073102fe6a48cd7031a06a427a87491bb2292c15f87ab08662c142ac866b01aa1b1c6af8a7900562bec1058ef109461f142148f2f160a3d8407a8eb51f1a398c764853d081619dc4198ee91daa0d2418d40af8b8600443c181e10f0a26c40e840558b8603d4598835d0cd61eac15f802b166e1a6c373837f0d721b1c06a808500aa1fe423c858100221e0c0f081d080ab05c415f8433042a0404278830105fa0bcc0e9866f00aa081c0c0822c80ef00142198b0504c613bc0158b37021a2bec10585c3135e22044b380af109a212c4958967000a22042198b0504c613bc0158b37021a2bec1058827165a170c4d787ab1f1a3bc434d837f035602fc3c28dd90866098c7b080f51d6a08543e2810100b601da05fc9af121e11e441c825f03c21d72057c95702fa15b42bd83bf121e184c02d808783ee040448540779cc6038c6a48cd7031a06a427a8749149618b41b78b2d0cd61eac1cd81e51d9203a4076803906920c6a01ccf2f1daa150c2058677007220cc06a8ee914b612b2002c02b166e001425b84b500ee1b9c37489570a8a021c467852103b101de0158b37000a12dc25a87bf00ee021e08885c30a8a020e4678b3e80ef212c0158b37000a12d425b87bf0b862cfc2de404d8cd61eac531862b0c46165c05c860c800b00ac59b88170009011634f87d2800b209c4d5802b166e001c00286e70dd21b744ab8b2d0c4e098c022802d16622a52022c6e70dd2255c09c869d0769001600380bf000a10740208695000e3d047b0866b0f56209c4d5802b1f1a2cdc1d88e63009a001454a8acd083a001c3358827135600ac59b884f109a2d1414987ff023e223c02289fb04d2021a022c26b117a2b3420e866b0f5626ac2e1820b05220a641dd80770f8a0c14103878f008a182445980f105cd0136598835d009a189c44a888d02962c643da826314de0b0c162829b09de00b46af81e5050e05f40468f2f19ae046c2e184231ace28cc04185c31022376466b84230f56024404d869b097e19c45608479042a1f14057408381d61a740d087bf08f21af457d87c5010622b403b81d705c103ae1ae866b0f56209c4d5802b166e05b426a87eb0efa0ebc14485e0817f2cb4139408f8b8606ba041c5490105) (ReplayFast.packedGroup 6 0x2cc456688c7134d07be5978b35096a2a7c3f841ed9662158c1dc81b9137501964ab8064808b39dc02241e595321bc437788cb0ffa10aa074ce77042613840744045808a03a20eecb370dc612a20edc4c90999076627f863880c3018459441d781a208920bfc7bb0a16262c0bf41d395ca05720e8c55d0e7907164a6890483872cdc4e58834837f330466b862108bd05066af8b290c4205020dbc61b0ed506d629c868880272cdc1a782ad002506ce03b8db68343155c2f741958f7619ac384418f966e2af40fc41898dba1d1433982d28087209c3d689b903122ca4003802d05ee010c42784ef0e7102de05b8b2481971574065415b93962af43718add05e1010e41387ad016e26e40c48043056229c4427815b02b205e20c6c0a1015203ca0c4c89b05560f145b4415b814a2ccc13a85a70c8e1f143e6899910aa2644428815a820f165c0bc810702b10616143874c80b3262c0be817f077e016435741818b56169c352417f8aae0c9a0b1c51b16b90486261812082bb291c4db4155935e19120a9c4ef15e1051e5978753063d05066608cd70226131a09dc61b0ac904e608181d4826b20f4588412d818e0462089ccc10a05042e73b8a4b1272062452b8905033a1aca084c13b1d7903ce0bc8b390aea16ac40a832881b7036c2f740e99cee071412a40cb8c321d2a064c4f70e91031608585ba8007000c10e408d9dba3b7c3828351128606cc00184f880832cd42068890806b282c2d24033858e0572005c141049d00160028b2f0016078447c8b348017002c4b48b2c8017002c0028b2f166226bc59a84b50866058c596857f15ca03140198005166a058c5968ae50afe2cbc25a800b166223541918325008200d45968b2f096a0b2c16481b102fe0d6434280f2806b1494233879f06b21a140964033966600d40058005165e2cd40b18b2d018a2b942bf8433096a26bc11f8113006606d43f2879f019603241608171077e04241d68551031e051201ac66b0eca00d458c826306ba0afc277839b077e03a41e08b1b011a1e7c1ac8231007619d40d08a190b2e1c041a64033966a12d40f481eb0d5a0e6c019412d8cea03ca089cb2d0b8e1c0442b86750e15031646782cc80832cb42bf8005165e2db406285c7135e23541918041042a27f2079cb2d0afe26bc166870100832cb45728a8f0e1500de3e387d11685002e0028b2f166a12d40b18b2d0afe051c57280411666001401b800a80831f943cf81810cea1faa01bcb2f03d607a459a84b5030a0a6c490804107361f8c0db898080173bc473b80051bb62cd40b18b2d1abe2cbc6cb82110e4a292c0798e63127225a425a81e9028e3cbc40b8f4103d60a6c6a483b11d6a11c46d6800b04de04bc1b7857f15ca078c0ca88d102263d84764812d12ce255c33a87670ae61ce42f383bf14ae00dc4fd813904ba335c75e8e6b14f20b3a096c0f31cc6001459a8163165a25a459784b5028e3cbc40b8f411a920ec475a8d5f1b2e084439284711b5a002c6ed8a4b04de04bc1b7857f15ca078c0ca88d1022626e441389251ec239dc76481c319ae063453c825d010239ac08d815502a60e946b88d730e1e06fc36d812d128219f409a893b14de19945a141c3966a07a40f5829b104e12d44dc89fb077e098c39c8627015e181c0f640f3800a2cd40b18b2d12d22cbc25a81471e5e205c7a083b11d6a357c6cb82110e4a11c46d6800b1bb6292c137812f06de15fc57281e3032a23444dc8827124a3d8473b8ec91086059c245853d0386001459781e903d60a6c6a48163096a063401b8cd7077e031413287bb0ef61ce407941c384ba020434482570a9603fc12580f1087a3d644b08ef11065058e59781e111f103ce5968ae50afe26e40b38b2f046e21643e08163032a03ca0dfce770e4a292c097893906de14f4205854b01fe092c078843d1eb2258441986890392086c52b41a18df61a0c35f41939dba0f0c76f41819372170429082c082d708e40b4c0d70501058e232819f0e8e19fa0b0c5af15dd05560c18b4f147e054e7318e77165a11c46d6847b054a254475e8ed10242095c2a580ff049603c421e8f5912c22a24542848b037e145a0a7c6a7114e1d0a002c005166503ce079859e828f209c27641418e0e057209fc0f1049504e608d8ed10816048409c4061831a1c1c03041398a9620cc501412f9cee14dc22b862c824b1f542a641219dae3baa08dced50a81002e005852a823313cc294410f801614a2086cf8b06f1042e7c5851481ff3e342aa40fd9f1a0de2078cf8d0a2903b606780fc8047008c595404d89e2013201dc3e5007503ae27787ce81d32e1c0a740e394e21fd2061c349165501b60368b2c811302241e640bf91c62cba057c09109290036067800c812f025c296409d8b620882047c4a3165d021e03b8192810310c40e44077849e1052035c1551571019e3e485a704d901962d681ee80c30914519405b86de14fa028c48b0d9a10a2021c9b905ed00b64dc8894804f0ac40408896800b00142838b01166e0014013802d0af2010c4d78b35160a2f2c0288843104e0ac4313889d0a920182016cb01166e016c0218b35000a0edc598802d166a26ac42188270c4e2c14131405b804e2c0459b8b0515fe010c2bc8b2d15ca1b7459a800500a226ac421882705622234313805b00c3218c42d826309de)))) (q (q (ReplayFast.packedGroup 6 0x1b7c6d7813081d72cd41c884ef1356209c11c82f7031a2c8406980eb0b2e14640b885fd134504c63ed84f8821316a459a841d0f7626ac413851f15d6279c30d8239131a25fc2b3861311660b943ae81a30a920f1a070ce77021100fe0be89ab16562cd455e802b01c202c413d88d108a60ddc0b687b1007e198c19e868711d100b673b8cc1049e2cac13e8d97018e077c2128157001e188466b853b150e004c75a81c9025a04bc59a83911e8226ac41380a3014a02ac0b3813b0a3e0e941128e631b5e00b420586a10c66152c505898d02420fbc41984bb027d04260848a13024b048408d8244823f004c75a80ab1cee33041278b2b04fa365c06381df084a055c00789ab104e080c4218e631272295c0e5812d025e2cd466b853b0d423bc408ec11b1416048412240bb9356209c10180bb0aae255a068cb35045e0fa42b880ea819f2cd420e829300460e4427781e115b6234422e81fd1652097c1f48426804707844d58827166602b45958b350b8a1eec3c08023109e2e545b08129111a148c436811d069603440dd4023819e2ca40f085a9015a2cac3c087bb0b8a209c5998b090e720ffc329811f16561eec4d5882716662af44e580b104f6008c3b786870406257c118411f8696042c06881ba823b209c59580b1022b09ec09840d19356209c595873b147a291c08b80f902f223542ae80d0821702e40b540d1928e0f7a067c1e1015a17144d5882716662cac59a841d134a2d844278b29111a101412f842f000e237c0c38234819b02e40db401396562cd400984b515422cdc55f80ce80eb1f043d6886080272cac0098b2b0b5209544c285a3117a274c5998acd00ea054c5944075815a22f459a898513a601d459585630f762ccc20d81e30e6a2cb415e85a904aa168c2cb8acd0f02209c06684ef023e18ac0b182930229033659989850b52168c45e89d31612171439c81bb15e102b60568b2b0199033e59b8adb026a126c14882f4819b2cc45998b370162230455f84ab03ca070a056c0ad165a2cc439a8b32815b02b45948265166a12d459881e1019a0afc07a8685019e03441df8640819b07840568b2904ca2cd425a8b3108c62cac2b18eb3198209f46cb80c7104e1eec0c08d49049e077c4c288bd021a1404066863b1de2080473188171e822ccc79783b10e6a106c0928daf023a24cc32b821d02163b2413f4181966a2ca425a80ad16622a545a2828503fe2cca056cb2b03022cd45948b31165612d44c288bd0b52274c056843316662b3425385790c821564277823083032cc4009cb37118a02c442588cb002502b65988b3303a22cac59a84b5166222f44c289d316522ccc1f08e630ac60ef41d883871e823cbc73b8cc104fa365c063862119ae01840ef84631d6604b40c08d490e6a07fc056848704ce021c05a8daf1bb603bc09783190d42016c00185a51de209120e8cb2d0e6906065988b2b159a21dc59a84b5051a1ffc59a8b29083a12d4204882713722cac598856303c206040fb80bb022a2cc41e281d083ef1f043d683c683a32c4c15081d0824b2cc42b181f7117d03164b08125018901d62d48b2b130a043412a85a31656158c59989cb0b2e01d445f42959982335c0ecc1bf08e502b6595810d052901fe2c38b2b0dc62b743dd8abd09be19ac0c480ad0b2e2074315807e821b26140ec40038212282c00f80190005031611f810d018901167318044838b292c0e242959656158c13588be8523213442588ca851b2cd420e8292851339dc59a8ddb12a23bc41b481091066398c09f42819656114c1408a4d0681054e5998b3500be054c3204285966a0e741cd8b2f096a075c58d413f93ea04fa140c27b153a2a8c42687ec84ff08b43448244838b07240e2810a83ff2cac3dd8b3103ee26142b181fe84e71414139427b966a038446542798c5217b207ec40b106603f2087c10f04ef002c27b40fd92c2049407e42738c3617ba138c1570eb10866764821902423b4413c426d81422cf2117c5b50aae234c24b40d7824e01f2025cdaf165a012a05dc0bb111e035c06d40cf965e07ac067822e84bb05a405c85050961096e660821b0c4107662d981d8844309f403084f504421c1c03b425996661b8c55e8aaf0fd108f62d485f90fbd08c6599866b0f7612cc31185970a0a17b2074c7570c51011607484610089083650581091d1a006410641838f760d3c1f3886902d90526116855f06363b7476f8705029203ba07dc44301f5058e2d487a0823b26ac59688bd03060964150811d00d9042673b8108827f058c138823f046216ec1b28f55047a240413b40fd847e03f409f418d814e063212ac7bb13d90916419827b0a9603fc12185ba82373b2408d406b84fa018427a811900ee14c4525862d0abe08b476e8edf0e0a0c6c4a4806a8487258411f80f0835b14ec21d8e6d0359002e13e800b165104367ac810c81fb3d6407e423f9eb22b6211ecf371e8908de736869881ff3d8407f42319ec210b208dc50f023508b61b7811a844b2a9c29f407780ee25aa110ca1b12d508665188ebe83b70d4c10c41d18e6e076a0c4c1d1165502265728188802b024c044400d802a003210dc0611abe1104293821b165104be137812e843b292c073812e843729643838086841f1fac103c9ab12ae25b2102c5b30fc107e65988985117a16d406689c683ef) (q (ReplayFast.packedGroup 6 0x21743ee87eb12e9002659a8023002216a4778884f07223d044d58e7716660ec479780131d6a330413e8d97025a031c5958cd70c4201845948d5f03be00246a4800f0056001c408820b056236bc05a819b025e072454380e1003a188466b8b2b0f76365c66088e7005a253425d401d806a370c6e287db029e04cc332400f801235240088b351abe044c660827d1b2e031c66b862100c2077c594821b004616a41ce80ad058a0a1c778829b07f2213c59587bb07223d0473b8b3307623cbc0098eb51bb60ddc10e8a4b07ea01240e48a87001e29bc01f8b2904be357c59587bb03c226ac473813b005a00740108165048e0b4201fc03f01c210ec00d853900b609147648688801f39dc660827d1b2e031c66b862100c2077c52580111356209c59a821b1656357c08983f5150e004c75a81c9043a00246a48b29004616a41ce80ad058a0a1c778829b109e1eec1c88f4109de2ccc1d88f2f0252037c01f8daf03b20382004c0111356209c59a8b2904be008c1ce829b02fa16a41fc884f16561eec1c884ef166600c4446814b14de003c004861d013a065c0e0817110ba1fac1c6820f0d8a0e9c3c88afb12fe0df413a875b033d003e008884f13562cac59a802307220fe4413803105622ca412f839d015a0b14143829b0f0213bc0f08b3306ee0f1c0c68049032e07040b880411cee330466b862100c22cac00889ab104e2cd46af811304fa365c06381df04362ca434a800f1bb60fd454380131d6a0724427802307220fe4018888d14de052c158812d025e097c52985a91de21eec7a08b3307623cbc05180ab027622ac3198167074a08946d7898d1cc6102c23d80dd07b2152c0908289048901062cb810315ce2b943a6820909660fb447686b7018203ca018cb290a46001c1cc8197078d00460368b2b166a1e04011839d07360e442778b330b522ca40088147000e01ec5388559010e00c457285af02ba0f8c37980d080632cac05681e1004613bc59a839d0f0201b4594825f0b5200441cd814700f629c459985590ea600ac1c88007010e00a41498a6d14de0104660827d1b2e031c6a4824f03be004c75a812d1b5e195c558812f0062330413e80c71a92093c0ef86571562357c21281c914d211ec34f804f1cc6262c0f880b680633bc459a8419015a2cac3c083911e820e7427781e116660ec479780131d6a025c52384b315963b2411682450d1214e40ed80310922061206ece7707ea1a84001409f96660ec47978b350242027a068c17912ae02741c64097966a0e447a08b3307623cbc0098eb50916016c1228ec90d11021e3dd89ab104e141406a81690d7e1a6c44a80d90342255a03dcb2b166a008c1c88007166600ac12f8cc104fa365c0638d49049e077c3c087bb1e8213bc0f089ab104e39dc1d88f2f00263ad4096823905ee398c298807b0f76141405d80dd0d361b2203dc2a3012e36bc4e082990916357c2128ec90086157c02786891de20912027c6571cee013c5a784610d66071a027c6571cee11ec00789390392295c0e68a68808714dc316801f00320b1c208401180da2ca412f85a9198209f46cb80c71a92093c0ef80ad16562cd43c087bb00460e741c884ef03c239dc59980131d6a04b466b862100f629c45378a6d0ab2357c06780d10086004400388111b5e02d40cd812f03922a1c0148ef10069010e59587bb166a1e0403d8a710ab22ccc011806d0b522ca412f8a6f14da033c0688d5f1982335c6a48d970c42021c133827d018e093c0ef83911e82209c73b83b11e5e004c75a8ddb043a292c1fa8ef103922a1c070843b052a006c5a7869f1b5e14e43598ae5044a09142d28a0b0d4203ac73140358c42335c7a08e7716660ec479780131d6a365c5958b351982038425d801b169e1a7c29c86b30086089473182450d4200d2014cdc30fb6085c09b8029009e0f4c0fa828707a903ae065810681a32ccc59580b104f623ea067c7bb1356209c28282270c361afc2f6825d0da626344bf862905ae070203dc06d1652097c2d48b2b166a1e043dd8023072213bc0f089ab104e3cbc59980cf01a2001c30e820b012e08e4446895705322ce409988a7114a01ea068ce7700da2ca46608b2b1a922ccc41389ab004613bc59a83910b523cbc0f0878104be033c06f80b50c42357c66b8daf03362a1c0098eb5039209f46cb812d018e093c0ef812f0f7602bc0688f410762376c14a8ef101c1037e39680de81a3209c5958adb0229033e6a48b2b0f763d044d588270762239c2828203021602ec28f89e70c3608e44af861301ba1d746af86c913d2047c082876e813f095c2a58ec901fe3b442dd8a890485025e27789ab104e2cac2ab80d10dd203e40cf406d966a008c1ce839b072207844d58827166602b4595841d04820a4c4908b29012e253c3a9848d03ae001c11d81a3077e0a1c11c82f70c4e05f404f808b1642255c1ed83150de601b4247828e812f2ca412f8921166a107414981e10b52008c1c884ef1356209c59980ad165602bc08480cf0012001c0d182f70c4e025c590892b13ca16f459c89570ba206aa067cb2b1666078401184ef166a0e4420e82931652097c0848cc104fa365c09680c71abe002c0ef86950226335c12d800f025e033c7a08e7707623cbc0098eb5015a376c1e382711de2068c0cb81c9150e038407580630ece) (ReplayFast.packedGroup 6 0x943524009965a2cac0018b3715b62ccc55e89cb104e002446889ab038600ac15786ef165216a439082630f8229c405d811680132cd41548b2880072cac59a8b3300060afc00484ef07220e6c1ce800d15ca00443a9802100461eec3c08b290866099402e805f06ce206c1c185e509d605cc00781750cb209442008419005201c4126402994a208cc0f181eb08ce0f8c0cf82db0b2e069c16e803a80472cd400182bf165210cc3da4021966a00241cd839d00221d4c0068ae5072213bc0018b3316560784130836710362ca4342862507c6008459a8b29000610cc15f87b480431e0402f84eb0037003c26d401196562cd40048391001a26bc2d48b3309de2ca400e8003086615fc57282bf00221eec3c0805f019a100400d8ac715960084731898b02b20bac28587df061219641b0861f0dfa19cc36780370e810086595800d08e2330413e8d97018e188466b806103be2ccc0048b350722086c558812d04de18b400887810f762ca4001805f135e16a406682591d9235246af8f4107623cbc0098eb51bb624140358ef1063616fc12280230d12054421d401d800e06ba00dcb2b0fe62c7c3154011966a2ca400184330379003659a8009073a0e6c277800316662cac59681e1003a00843a98b2907061a940b8885d001a2cd41cd839d0ea61eec15f801500b20262006ce631b2e36bc660801d1a92093c32b827d018e077c59580ad165a078400484ef166a2ccc594800300be1e0415f802104c20e6c1ce8753086600443dd84eb001e00a4558812d04de18b4528805d00e2100420c824d04a61a941c1817110ba357c21285a900263ad4016831b14d211ec00d800d0f76143402386c102f621643ca85bd041d003641782db001a0a1c0768ad706ae0212016cb3500422cb40f08009073a0e6c5948a51000610cc02e8071057e100405680b303262ccc595875300223bc41c88f4107623cbc0098eb500b609147648688801b2cd459484330ea6078415f882f05b60a1c00680ed05de0cdc04240219b2e36bc660801d1a92093c32b827d018e077c0568b2b166a1e0459681e100120e447a0839d09de000c15f830f16660ec47978cd7037e18842d485a100422ca46af843304be017c0cd8ef1005a2cac3dd8b330fd21a1c3a8855d0c322a743778183024e21aa016c02d1bb618540148ec9005e398c00a817f0cbe0262017ccc104fa365c063824f03be04b4137853300263ad459a831b0b7e008c11684bb048a006c0da402d998209f46cb80c7049e077c09686570b4209bc310819b0a662cac3dd80131d6a2cd4239823714ae008c731815901961f6c56281ad0239008e07d84430249008600e85a916562cd43c087bb165a00241c884ef00062ccc05180a50a0a186c1b0898d12fe2ca412f805f001e02e435f84f10c921b4c36b817102be1c0a00ec0030af22ca2007c5050ca9002659a8003057e1904594400396662cac59a882700122cb457285af0f761e0400184ef07220e6c1ce815d1652003c3a98265003a2cd4001839d0736003c3a98009165a2ccc1c88b2915ca13bc0ae8b2b0b5e26ac056841d050a075c2da83e30de6001c1df8287036200bc4ab809d056201940458a510fd614640d185850f620b8200ec01d00420f8c379800701a100865948b35073a0e6c1c884ef15ca2c6c342805703c60624069859714e204e200ecb2915ca057459587bb0b5e26ac050801d14de29b40108b1b0b6a1bcc36e800712ae0274158808708560fec52f89f7151900862828b35058a015c14982b90db216e200ec9ab104e1d9c53f8202802300ac2358684801f002459680ad16562cd40018cc104fa365c09680c70e4a11c46d68b330722357c0058657156204bc5948f411cee0ec479780131d6a05042d48a6903922a1c0088ddb12a200744d585a902762cac3c087bb001e01fa00ecef101c100460038810801f2cd41ce82c5050e26ac2d4813b07222b94277815d104e234414083a10cc1000e131800f16561eec0048b2d0b5e11c4660827d1b2e031c3928dad1356209c73b8b3300263ad40968a710006205c59440039e821d9c5948d5f02e219d43398265001627044ab80630cae001c1018ab11bb6056c245812f120a072402d809f000609940f7819103d20512001cd49084a000c11e821e801f2cac3dd8009165a16bc4d58827166616a4594813b102e098c53880af0ece166c4f180d30e460622004c9ab166602b45958b35004613bc1c8839b073a1eec008884f058a0a6c14385a902fa00240a3800d034e2ca400382b1013a00740078ae502ba0f8c37981e6801f2ccc0118b2b015a2cd4008800904c20e6c1ce814705360b14143800d034e357c66084ef0722213c1fc81e1091a1d4c045800f1a9210941768e6304fa365c09680c70016077c298802b1de23d0473b83b11e5e004c75a8daf0086195c01680a7033a1a7c4438ab108f624e45348a57004100b673b8cc11666008c59587bb015a2cd400885a9001209841cd839d028e0a6c1628287001a069c6af800b04fa365c06381df05da398c2778391109e0fe40f0848d0ea6022c0078d49084a04b429880431b5e26ac5948007056200740158ef11e820ec479780131d6a122c027805b048a3b2434440218d42047200ec50501b5003e2d489ab166a068c0cb805314a600c43c98177056202740b8828b0622))) (q (q (ReplayFast.packedGroup 6 0xc60048b35057e2ca421987af165200341348b33003a017459a84330f021eb4002841f06760754007859700622b942d782e9104a040a018cb331bb23bc40158036805b081c4678064801b001438b802d00122cd45998391073a13bc2da80051652001c00b800d050e203c0bd805f00fa049c49585bd00020e8a006c009166a2ccc1c88b29000e005c2da80350866357c0158ef1057e00c40d38401166a13bc3c0841f001a00ec16f8e62806300245998b290b6a00d46af802b1de20bb4731800c805b0074594400d80122cd459983b107223d04797802d001a3762016c6211a92330413e824f09ea335c03b8119016a09bc3168daf165a3ad4187804b005a365c14a401d966a0afc31b4017935e18742da8a47148a165c1e883c50a0a1f3413c4005800a00242bc8b28800b0004597803300022cbc0028b29026a2f2c0048817000e005c3bf89ab0039005e0028b350062107c599878100022cbc5e5871b1356209c00b803f15ea2b942bb87eb124500fe0008b2f026a00245948b33000a2cd4018841f0bf62c0440b8f41198209f46a4824f09ea04646ec864d1cc60ccc05080a70916157405483b1162e3ad47978d5f084a2bfc57d8749149618b47648ef10abe102c2a580ff003e03c411f896110661a2418d80ef02c615d46b8870f12ba0cd41b8403396622c5c594401d8152029c1e28a76802f27344e7859b12561fac2074005803a2cd4018841f026a2ca45998433057e1e040008b2f15fe2f2c3dd8017003a2cd4018841f16521e043dd8269000a003c2754005826a2ca4599859700022cbc580801d04d2017459a8b1708660afc6ec80050d360dec0ea8ef10026398c01f8036800b04d40048b291666165c0008b2f102e2cd4018841f0f021eec38d8033000237646608d49049e365c6af8425018600046ec8cc104fa352412784f503be292c073813500122ca459987191cc618b45978b01102e3d041d88f2f1abe109458b8ef11d92001200bcb2d15ca16bc0218505002e003c115837b01b21b4c3c98825008217b2021cb2f165a1b742d78ae5166a107c5998aff15f62f2c09a859700861dfc34585d10c0a0e2403e40439666165c59786dd0de616bc59a841f0f021eec2fd871b02c2023c2cd87eb0f8618ac03e8ac70fee049c0bc86cf054e2d0c4bf8974808318a4081403f95ca16bc08188250ba100de6cb8cc11a92357c212824f0186330413e84f501ce077c525853300122ca440b8f4116660ec47978ec90009004e0bf801280672b942d786f30dba05842cd808f104a1cac51b402f939a05342cd401d965200045978bcb026a00244d78817003a001c017401d998235246af84251652188466b822104fa093c27a811900023764525826f135e2cd4018841f026a002459983b1165e2c5c75a8f2f08661e0457f8afb17962c043dd830f102e3d04003801d1b5e00cc02585970a6600dc3bf87890d361a2c32485bd002618ac30f8e63158e204c1098ef1005900de59a8001165e2c043dd8bcb00121e04018841f165204d440b800700663b246608d491abe10943108cd7044209f412784f502323764525826f135e0074025853316663d041d88b171d6a3cbc57f8afb0e3217ec73180510636052434482570a9603fc00f80f1047e25847788832806b26bc40b801c8067028c05280d50efe0f42018c13516522cd421982bf080100260048001165d002659b86eb00122cca017c0a704d9008e5998f2f0d2e008a016c23714ae110c07d802582360484012402184ae0082014c2111b5e2cb473180c90cae08740e2805b0d120092010c54b15120082012c40b1066008e2a5802192c203fc11f80f1003f092c09a82288033295c505811b024203f2002ceb5063636bc59881490816152c07f824b01e208fc0028960802f14142dc400380062ca200ac7bb155d004e00a8098800b20cc3448121011a03ea001c0031666001459b8abd11a22cd4004893d095500260048b36800700145968003166500466a481a90392295c482801f003200cc32b4009957a070a001cb3715be23444e581dc80032cd45958001096a12e459b835b13962cca000cb2b000600040c78b3280032cb459a8001057e000c59b8adb16562ccc55e89cb00120984157835b15fa2be4594843303e601742d4855900ea1d3c37a866b07660044333825d06750046595855d0bd603a41ef400d80062cdc5958ddb11a2062a004cb2b00062cdc56d8b3313962af45968b3500020afc41389b911a20d6c2d48afd165210cc12f81f30c8215644e4874f0cd62904067813c8003000c59b8adb16562ccc4e5800111a20772000c003166e2ccc4e58b2b157a0ec479788271cee2b6c0098eb5198209f46cb80c7166a2cb46d78009001a3d0446889ab0162070c015835b055e232c6ed8afd15f22ca46af80010ad2212c2fa825f0d4a002c73181df0cae071410e8a4b1272004419c875310523bc4034804d004e01bc1f789050d42046c20580c5106604845058017034a3b2434440119666000c59b8b2b157a070c05888cb0ad2398c73b802b1bb6330413e8d97018e2cb40068d5f0016077c5258939043a36bc32b80131d6a071459a89cb06b62be457e8f4107623cbc0a085990d42046c106812104ae03147788832801b00245968003166e2ccc4e58b2b157a2b6c59a83c9079600ac1578b2904be) (ReplayFast.packedGroup 6 0x5e0038b2e802b1bcc032400f801e2cbc59983e3002d004e427895701c6050a006cf4116660ec47978b35083a209c73b888d16c213bc77881fb068e074c7318eb50bce0032007cb2f001e08bc2bd400f80122ca459a841d16a63d0459780070f02365c59983b11e5e1eb46ec8cc11abe002c00289ab104e003c45e88cf1d6a01942e886e7139e16dc017865b011e05c44ae8967042a009c32e8ef10c66073c24586cb1d9200a2007c00916522cd420e8b531e822cbc0038d971982357c0058dd9000a2ccc1d88f2f0f5a26ac413800f0026223411c89db05fe0bdc4e0859b167e24ac2e881990cb6257c75a8ef10c66122c7648028801f2ca46ec8cc11abe09dc0058d9703be292c002821d16660ec459780091356209c0168113002a33046af82770016365c0ef8a4b000a087459983b1051a213c77881fb068e398c75a800e802b0bdc4e08e6303323ad4778800e80272ca41348009166a10745a98f411982357c005800514e20a340298a53109e3bc40fd81a5068e3ad47648028801300242da8001165d00260008b2f002600245948011026a2cbc425884d12562cfc2de4013966e00ac5994011826a2cbc4d586a30222004446785d1017a02fa008c135165e26ac3518111013a020a007ce77127236bc7978d970186195c06e86a10102048408d800f04ae20cc01185e680132cbc00d80090ac604345998acd04d624ac0ca40098f023ad45948dd9165e330413e8d49049e13d408c80051356209c5998f2f00122cb46d6872515ca16bc36e86f31496255c0978011002a193c56587cb017a1f0c032814b119e2d8a008cd97000a39dc59780131cc624e42388cc11a922ca46ec824f0cae24143508011102e006200dcb3700562cca003c817000d00662d786f312ae26ac4138b35000e189c13140178b5e2cbc37989570f762bb404480670d3a006c0bc87eb0b3617d2008c02b07622cd4277839103a63d042f38ef100310036350800e80132cbc59980131cc600ac1d88f2f002e3ad46608d491abe10945948dd904fa093c27a87bb000a39dc59a8d9703be08745258939003a002405380a10152157439f848b0fb636bc32b801101ba016c0908ec91da2008400f8f4080132ccc59787bb001216bc57686f30112019c34e895700e605e2004c017166a2ca40068b2f1666004c731802b07623cbc6608d491abe10946ec8f410011007e15e849307e621ec0f1828706d900361f98055001900760028e77165e2ccc0098e631bb2330413e8d49049e13d46cb81df149624e410e802b07623cbc59a8eb51abe10943dd83911e82007405380a10152157439f848b0fb636bc32b801101ba016c09080211d923b4200ecb3507223d042778b2f1666004c731802b07623cbc6ec87bb001216bc57686f30112019c4ab869d03cd00260028e77198209f46a4824f09ea365c0ef8a4b1272087475a8daf0186195c04086a101ba046c0908ec91da200240108705011a144a00bccc104fa352412784f50232335c3108077000a3764525812f165e2ca40168eb51abe39dc599802b002600d47318b2d1b5e012c2df831b0d42046c6608d490366398c59983b11e5e3ad46af8425165237640028d9701ba0114090851b0012205c7a0400d85361762004c2570042152c38280ff110e007c10c8242800b00140008b2e800b0014006855d166224dc4c288bd077a2cca002c00d166a2ca4219802d00ba00c40068b29005a2cd421987ad0b6a002401284b5000a005c14f816f135a09a458384350dba015200bc005166a002401285b5001a005c25a802f1652001c00e4031965a2b9436e87470aee1362016c0a90142029c2da8155017a00b2017c09101362cfa012c009004a15e4594402580020092016c9af167100960048b2916661e0400685b50aba1eb40028817000e00944c6897f005a1a7438d853509fe08141248a5b024617bc4ad895902be03dc0728928805b00342da80171652002440b8007000a2cfc04d801c804b00342da80170aba00140dc807910962cfa00bc8d30255003600680090af22ca2007ca5714160092006c009166a003425a85b5000a00b45998009166a003459484330f022e943d682bf002e09a4017803909d6003c2cb869b0d3a1fac2da89af0d46006c4e680d6805f002459a800d096a1eb42da8005108a1ba43738b290be602f4017809300c900be002820e805b2cb42d786dd0c221e7434d820e803b16d4016401b8d3a24ac2de85d0802f002459a800d165210cc3c08ba5057e006c34e8403007200bc59a85b5135e1a6c34e87eb0d461eb400e8775017a16f400b80d70ba100762ff892b024e088c00e807c8037002459a800d096a00144d785b50f5a17cc42280bd0f9a1f1437386e9002e006c4e68064803b1bf41398596803700140048b35096a211437486e70f5a16d42f980bd0f02006c52f8a5b003a024c032401d80122cd425a80050fd62b042c986a312fe049c2a3401b80122cd425a80050e3601f43f58ac1024e1a8a006cb350036003400288bd0911006e59880f5165100360068781165200745998031166a00241c884ef165201742da87ad15ca1b7402f803304ca0d9c19d881b003500ce5948b35000a16bc5728009072213bc02e8433146a0ba458382150202209419d881b0206003c2ca4031965a004c73180010061004e38c869b0025)) (q (ReplayFast.packedGroup 3 0x2659b835b13962cca002c3b11982357c0058009166a2ca40038135000a26ac1418eb50ed212d459787ad1de237645d286e5083a209c6cb800d012a234c2d786e90eaa158422784d1109e29c421780bd017608e401e85391e5e3d047648028801b001c09a8b35096a0034425884d167d00360038b35096a2ca400840078032001c0008b2f00562cca003c0011652005c5998007119e003c59685af165e0052003c005135600245978dd9001e2cb46d684710b5e33046af82770e4a292c087812f1652001c5998cc11abe002c5948e771b2e195c4828a87166a10745a983e300262cd420e8b530019006600d8001165d) (ReplayFast.packedGroup 1 0x1656000c599800500022cba002c0051662158c3d68acd03f219a44c288bd03da1c22002c0050b6a00045974005800e04d400480051665))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800880800000006000a000000000000010044020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800880800000006000a000000000000010044020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800880800000006000a000000000000010044020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 86, 90, 100, 157, 159, 173, 174, 207, 215, 219, 231, 234] 0x4800880800000006000a000000000000010044020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)

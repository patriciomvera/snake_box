import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc658523e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1dc33857) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe25bd24e)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x12223c46889) (leaf 0x63e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x113e2026a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ce19c31847) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd5da4246)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x7a0d416825)) (.fork (leaf 0x13224444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10960b264)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1e61dc39863) (leaf 0x1488e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee5d53a8)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xb5d64234)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x139842)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 17 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 1 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021842c851) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xcdd94242)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x104a07) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x102dfe260)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xde19c2782f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe75c738c)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6a8d3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x118e2a26c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde1b435863) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdcdb224a)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x20230440841)) (.fork (leaf 0x15a2744888d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x10e615266)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023fc6f8bf)) (.fork (leaf 0xfa1d439835) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12d82a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x11d88a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13b846)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 26 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xbe15c2781f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1620c417811) (leaf 0xc9d8c240)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x14620c11803)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xffdf825e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1bc35867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x128820)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c578a7)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13683c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13e675282))) (.fork (.fork (leaf 0x720d412815) (leaf 0xd95ab248)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1338b6)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf25dd256)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb9d6c236)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13a8c4)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe61ac31843) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x760d419813) (leaf 0xd1d9c244)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xbe15c0f817)) (.fork (leaf 0x2022043e841) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x105603262)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e634c59873)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xeadce252)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb1d5c2b6)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11c63126e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61bc3582b) (leaf 0x144681286))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdfdb824c)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x20238440861)) (.fork (leaf 0x15e27c4788b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x110e1a432)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x5602c)) (.fork (leaf 0xf21dc39837) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12e8ac)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc2d7e23c)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13c8c8)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c237c6d89f)) (.fork (leaf 0xc217c2b84f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1620c417829) (leaf 0xc7d8830e)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfedf625e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da394668ad)) (.fork (leaf 0xe21bc35867) (leaf 0x148689510))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe35bf37c)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2d44e895)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x114e2226a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x141852))) (.fork (.fork (leaf 0x720d419825) (leaf 0x124898)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x620bc1682b)) (.fork (leaf 0x19226444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10a60d264)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf05d9256)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb7d68236)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x12263d272)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0xd619c31823) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x122814)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xba1540e815)) (.fork (leaf 0x1021fc3d85f) (leaf 0x150870))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x103e00260)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021c436851) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1298a2)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728e3)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11a62d26e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61b43584b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x12689c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde1ac2784b)) (.fork (leaf 0x19a2744680d) (leaf 0x15787e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x10fe18268)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x7)) (.fork (leaf 0xfa1d42a835) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf85e925a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xc0d7a2f2)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12964b276)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 30 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe17c2781f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820c416811) (leaf 0xcbd9031e)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x15222414809)) (.fork (leaf 0xfe1ec3986b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1308b0)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xe65c5388)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x17a2ec5a8b3)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11762744c)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21a433849) (leaf 0x142854))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdbdb024a)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x19a2444688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10d613266)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf45e1258)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xbcd722e2)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x125e44274)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 26 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x103163) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x123896)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x106e06262)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf61d439833) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xecdd2254)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x11a804)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e635270)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x145683504))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe0dba24c)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x2023c440871)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x111e1c436)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x6a054)) (.fork (leaf 0xee1cc33857) (leaf 0x14c868))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfbdf025c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc4581300)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d653278)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746689d)) (.fork (leaf 0x10815d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820c417829) (leaf 0xc758723e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2402803004003004)) (.fork (leaf 0xee19c2b837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12f8ae)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21b43582d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe2dbe37a)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3345688d)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11462126a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd65a5348)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x7e0dc17827)) (.fork (leaf 0x19224444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12b826)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb6d66234)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12163b272)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce39471863)) (.fork (leaf 0xe61ac33863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0xced96242)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xde13c1780f)) (.fork (leaf 0x1021f43685d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1035ff260)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x108a0f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe7dc838e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be36c6b8d3)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13783e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61b435863) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde19c27847)) (.fork (leaf 0x19a2b44888d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x134838)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x5)) (.fork (leaf 0x1ea1d439835) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf75e725a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbfd782ee)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x128649276)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x116a2b)) (.fork (leaf 0xfe17c2b81f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820c416829) (leaf 0xcad8e240)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x12222408809)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1005f93f0)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3bc738af)) (.fork (leaf 0xde1ac3382f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec568ab)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xae15429813) (leaf 0x116e2626c)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee39c638a7)) (.fork (leaf 0xe21a433849) (leaf 0x13f677282))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x12589a)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1622bc1882f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ce12266)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12c8a8)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbbd702de)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x125643274)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1c61cc35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xd2d9e33a)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xee15c1b817)) (.fork (leaf 0x20220430841) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x105e04406)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1478de))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12a824)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb2d5e2ba)) (leaf 0x114197)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1388c0)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d239c54869)) (.fork (leaf 0xf61ac2582b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b924c)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xee1cc33863)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11161b434)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x5d03a)) (.fork (leaf 0xfe1dc39857) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xfb5ef25c)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12c651278)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xc217c2781f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x120810)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x11620c05803)) (.fork (leaf 0x1021e43a859) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xff5f725e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3945686d)) (.fork (leaf 0xe21bc3582f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe45c124e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394568a5)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11562326a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c71867)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13de74282))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd85a9248)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xda1ac1682b)) (.fork (leaf 0x11e23445883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ae0e264)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1498e2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf15db256)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb8d6a236)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12363f272)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 14 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 28 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 25 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0xe619c31843) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd0d9a244)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xea1541a815)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x103145) (leaf 0x131832)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021c434851) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe9dcc252)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb0d5a2b2)) (leaf 0x115195)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11b62f26e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c72869)) (.fork (leaf 0xf61bc35863) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdf5b724c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2444788b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x110619430)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x4e01c)) (.fork (leaf 0xf21dc39867) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf95eb25a)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11e80c)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12a64d276)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 30 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 20 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021842e859) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x121892)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1025fd260)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1161ef)) (.fork (leaf 0x1de1bc3584f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe6dc638a)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3946a8c5)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11862926c)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1d21a433849) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdc5b124a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10de14266)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023fc778df)) (.fork (leaf 0xf21d439835) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xf55e3258)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xbdd742e6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x126e46274)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 15 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 26 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ce1bc33863) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xd4da2246)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1422741081d)) (.fork (leaf 0x14624c41803) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1328b4)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61d439863) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeddd4254)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb4d62234)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11f637270)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239464869)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12781e)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x11518f) (leaf 0x2bd))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1358ba)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f80e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13d84a)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 4 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc6d8623e)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x12f82e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x144858))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3344e88d)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x113e2043e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd5da4346)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15a29416825)) (.fork (leaf 0x15224444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10960b414)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeedd63aa)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb6565234)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1398c2)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1621c418811) (leaf 0xce595242)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1021f43d85d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe7dc8250)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x118e2a452)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61bc3686b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdcdb2362)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2744888d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x10e615428)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xea1cc2a835) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12d8aa)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbf57723a)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13b8c6)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 15 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 29 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1101df)) (.fork (leaf 0x1be17c2b84f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0xca58d240)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18620c21803)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xffdf83ee)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e23bc738af)) (.fork (leaf 0xde1ac3384f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1288a0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1622bc568ab)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1368bc)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xd9dac248)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1622b41882d)) (.fork (leaf 0x19623c45883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10c611266)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12c828)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba56d236)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x124e42274)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xe61ac31823) (leaf 0x140850))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd259d338)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x13e25c0f817)) (.fork (leaf 0x2022043c841) (leaf 0x151872))) (.fork (.fork (leaf 0xce12423843) (leaf 0x105e04262)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61dc3a873) (leaf 0x14785e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xeb5cf252)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb255d2b8)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x138840)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c64869)) (.fork (leaf 0xf61ac3184b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdfdb836e)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xde1ac33863)) (.fork (leaf 0x15e27c4780f) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11161b268)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5702e)) (.fork (leaf 0xf21dc2b837) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xfadee25c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc357f23c)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12be50278)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 0 5 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 13 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6b89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820c417811) (leaf 0xc8589310)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021e43b839) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da3946686d)) (.fork (leaf 0xe21bc3584f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe3dc037e)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544e895)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xe214427811) (leaf 0x114e22442)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c63867)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xd7da8248)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1922a444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10a60d418)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x149862))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf0dda256)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb8569236)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x122e3e272)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e639471863)) (.fork (leaf 0x1c61ac33863) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x122894)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x103e003fe)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021c436831) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe95cb252)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738e3)) (leaf 0x10f195)) (.fork (.fork (leaf 0xb215422815) (leaf 0x11ae2e26e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61b43582b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdedb624c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb215c2a853)) (.fork (leaf 0x19a2b44680d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x110619268)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x87)) (.fork (leaf 0x1ea1d42a835) (leaf 0x160eba296))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf8dea25a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xc157b2f4)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x129e4c276)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 30 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 20 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846f8a1)) (.fork (leaf 0x10aa13) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x121812)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19222424809)) (.fork (leaf 0xfe1ec3983b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x101dfc260)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x114a27)) (.fork (leaf 0xde1ac2782f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe6dc6250)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da394668c5)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x117e2826c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d21e434867) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdbdb035e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xea1cc1a833)) (.fork (leaf 0x19a2744688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10d613424)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xf21d439855) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf4de2258)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xbd5732e4)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x126645274)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 15 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10a163) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xd45a1246)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x18622c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x107607262)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xed5d3254)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xb4561234)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11ee36270)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a472869)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x145e84286))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe0dba372)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e440879)) (.fork (leaf 0x11018f) (leaf 0x2bb))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13583a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x73066)) (.fork (leaf 0xee1cc33837) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfbdf03de)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4d82302)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12de54278)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10c15d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0xc758730c)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee1dc33857) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfe5f525e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1b43582d) (leaf 0x148689288))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe35bf24e)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17e2bc4f88f)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x114621440)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x124818)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xee19c1b827)) (.fork (leaf 0x15226444809) (leaf 0x153876))) (.fork (.fork (leaf 0x107147) (leaf 0x109e0c416)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12b8a6)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x11b806)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x121e3c272)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xd619c31843) (leaf 0x13766727e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcf597242)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7a0d40e815)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021c436869) (leaf 0x14685c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x129822)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c728e3)) (leaf 0x3283505a09812a24842014)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1378be)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xda1ac3184b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12681c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee19c2b847)) (.fork (leaf 0x19a2b44e88d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1348b8)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x85)) (.fork (leaf 0xf21d42a835) (leaf 0x14b866))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf7de825a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xc05792f0)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x128e4a276)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1181df)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xcb58f240)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x130830)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de39c5786f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14585a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe65c5250)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x17e2ec578ab)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11762726c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21a433829) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xdb5af24a)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x720dc1a833)) (.fork (leaf 0x13a2444688b) (leaf 0x15587a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ce12422)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x110a1f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf3de0258)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbc5712e0)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x125643484)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x123816)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x4207c0e81b)) (.fork (leaf 0x12622c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x106605262)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61d439853) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12a8a4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb355f2bc)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11de34270)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x145683286))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xf61cc35863)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x111e1c268)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x6704e)) (.fork (leaf 0xfe1dc39837) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfb5ef3dc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc3d802fe)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12ce52278)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 21 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x120890)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x12620c09803)) (.fork (leaf 0x1021e43a839) (leaf 0x168eca592))) (.fork (.fork (leaf 0x10ca17) (leaf 0xff5f73ec)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe45c1380)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3945a8a5)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x115623444)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xd8daa248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15623445883) (leaf 0x154878))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ae0e41a)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x159eac292))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf1ddc256)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb956b236)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a844)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 14 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0xe619c31823) (leaf 0x13866927e))) (.fork (.fork (leaf 0x760d419823) (leaf 0xd159b244)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2022043f87d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1318b2)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e638c69873)) (.fork (leaf 0x1021c434831) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xea5cd252)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb155b2b4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11be3026e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf61bc3584b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xdf5b736c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e27c4888f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x110e1a268)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4f01e)) (.fork (leaf 0xf21dc39857) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12e82c)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11e88c)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13c848)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021842e851) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xcd593242)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x13a2340e80d)) (.fork (leaf 0xf61cc3583b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1025fd3f8)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe75c7250)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c668cb)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x118629450)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21a433829) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdc5b1360)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2344580d) (leaf 0x185703604))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10de14426)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023fc778bf)) (.fork (leaf 0xfa1d439855) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xf5de4258)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11d80a)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x126e4648a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 29 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 33 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd55a3246)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x14227c1081f)) (.fork (leaf 0x18628c41803) (leaf 0x152874))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x108e0a264)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148860))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee5d5254)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb5563234)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11fe38270)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239454869)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12789e)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023fc4087f)) (.fork (leaf 0x11718f) (leaf 0x2bf))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11361f26a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x1ee1dc39837) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xfcdf225c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f88e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13d8ca)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 1 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x133220bc85d11f510562fb89870bf11046468874511c5103647d885913562172205c4e30456134a202c6dd0c4d0fee27184d287f323cc24d838087ef08ac26c43f59a9e08346a843f18dd21b9c0e241f783ee23ca14ccb6505322d9a1f4c771117a20e2160c2c111e90af615e88f487b31cfc38543cb8f9e07121bec37d11ed0f261068510858f0b1c47a43c789a223fa1e2c8ed0ff217521e1c8f302de125413343bd82c60a221cdc225058d0e661f083dd038d0e2e1ef84f307a10e060f888f286db23fc45b88cf06d722cc47f43698bb223b21b3c5dd11d90d96323882f0c4d0d6e47986c513221afa1acc4fd014609fa1abc4fd09990d56434883a86a713341a8c39f073a070a1a7c289128e0a121a6c39b0732070a1a5cd711b0109ce1398bcc869309cc5e5434784e62f221a2c273178d0d0e1398bc48447088c56f432584462b72191c22315b50c861118ad8863f088c56b417382e62b4218ec173159d0c6e0b98acc862f05cc565431582e62b22122c24515650c4e1228ab086230914557430d848a2ab2185c24515550c260058aa284fb09f4528430584fa293a181c27d14990c0613e8a4a849f093c518426984d2288217fc269143d09b61368a12848f09b45084237940608dc12389f485f308dc4f842f591d61dda179c8e70c790bae47585b285bf239c2d442d791d615da0bac8e902e90156474805485a723dc249834106e90ace304860b12150a863b6886910790a765f08be3052f0d0c47b4273978200045e1426783da23ca128c08300f5092e5148a2b0127169404988f8848b2a9c0ef8aa882e72b14563817182e219240b988fa82e305c4479422395a6079456a421395262a44533893d14d1002e0058a8d14f9002e14b829d04fa294c13c8a4504e628d41348a2704ce088c122824b04a2084c0058d7f1afa26da005c00b1389084e10989d284a309444ee424b849627aa122c24513f5088e1118a0a84cf099c50c429d94aa299214bc27d04f2093c53c8a7b14ce29a452a8a6114a2290c5188a29125628aa11bc23713be075c4f04237846e278a13eca4703c2292213cc24f04e628ca127c27904fa093c1238237140a281c4ff89f313ea27bc4f1812913c109f61368a1484f309a4511427384e609b41338a1684e709a4512426d941a000c50742699436076c50e42678446093c5044223848a088c4fc4245849609144f4424b84a2092c4ed425184a2099c6be8d7b1369099e00589c284a3084c4e8424f8446091c4fb4223848a088c4f34245849609144ec424b8496093c6bd8d791365093e00589c08497084c4e74247844608dc4f24223848a088c4eb4245848a091c6bc8d771361091e00589be848b084c4e642378446275411b82451aea35cc4d64245801626ea11bc2131391088e11182371aee35d44d74237801626f2111c9cb042723a44e3400b91ca26e2004c00912fe002a108c00912fa002a106c00912f6002a104c00912f2002a0f4c00912e2002a003c00912c2002a002c0051236001a0f2c0051232001a0f0c005122e001a001c005122a001a000c0011226000a0efc0011222000a0edc001121e000a0ebc001121a000a0eac8eb11ce241a0e3c8e911ca24120e2c8e711d6240a0e1c8e511d224020ddc8db001506863c5800683331e1c00341938f02001a0c6c77f000d062e3be800683131dec00341878ec2000a0c2c7570015060e3aa800a83031954003417f8c4a000a0bec623000505ee30f800282bf1874001415d8b8a001a0aac5c3000d053e2df8006829b16f4003414b8b76001a0a4c5b9000d051e2db8006828b164c00141438b1e001a09dc58b000d04d62c380068267160c00341318b02001a097c553000504b62a880028257153c00141298a9a000a093c0070a960012092c0070a920012091c0070a8e0012090c0070a8a001208fc0070a86001208ec0070a82001208dc0030a7e000208cc0030a7a000208bc0030a76000208ac0030a720002089c0030a6e0002088c0090a6a002a087c0090a66002a086c0090a62002a085c0090a5e002a084c52b0011041e2928008820b148c00440ff8a1a002207dc50b001103de256800881eb12a400440f3894e0022078c421001103be20f800881db0d6400240cb86ae0012064c3550009030e1a9800481830d4400240bf869e001205dc34d000902e61a58004816f0d2400240b5864a0002059c323000102c61908000815f0c7c00040ad863a0002055c31b000102a61898008814b063400240a18316001204fc1890009026e0c3800481330614002409583060012048c181000901fe0bf800480f305f4002407782f6001203ac14f000101ce0a6800080e3051c000406f81760012036c0b7000901ae05a800480d302cc002406781620012032c0af0009018e056800480c302ac002405f8152001202ec0790001016e03b800080a301d4000404f80e60002025c071000101260368004808b01ac002404380ce001201fc065000900de03080048067017c002402f80ba0012016c05b000900ae0178000805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b9a123c3010afe092c17f824705f2163a215c42b104a23ea30fcd1f093a348230ec8290c621b8c2f4450b8fca142a259c2fd09650d4e47f84f906a5186e47f84fd06a505460ef81a902d2054230cc8f50e7e1c1a2bcc8fb09f216922a1c0010af114ee38388f48a570a3c0ac85430a7d148e0ed80a300f514560ed853a8963058c295448f90ca219c29185148823076c041839500f500260048410874323fc1d08356873723d4168839a86cb077c1b244558d9e085c5498a910c0e18142db813911d90826247820908aa0e0c258461787a6259c1ea42c380d6017c1e841cf91ea0afc4a782c2839b23c40e68941039d05360a688ee817b078405e46158d7e23ca26ac4d511fd133626688fe8893112447d4611800e1d62307c6c311e50ece1d988f88c17216447d460990c223ea301c85b11f5083610688d48c03215c47d452790be23ea108c2110a4d17562ea88ec8bf7175c47645f98e1a23d22fbc70911e905d60b88174864f000419342eb814e0baa0f4c1e9103917d60ef815087630ec447c43b5876a23e21dbc3b711f10eee1dd88f887730ee447c45f383b601ea07cc0f911d9040608088ec81fb03f4476403183ae00c20f9c1f311e5112e22588fa88a3114447d45f1841212c20f7c1ef11e5074e0e988f08bdf073447841c9839223c22f6c1cf11e107460e888f088ff11fc47e447988f223f223ec47d11f911ee23d88fc8bd3077c3134319800e0c621bbc37711ed120624088fc8bcf084446c437f86fe23da1bac37511ed178e45988fe8bbb1c3c47a44cf899e23fa2edc2c311e90b1616288f48bb317dc47745d38bf623ba2e8c5f311dd173e2fc88ee8b9b1c4447a45c98bea23ba2e3c70b11e914b638388f486230024296430388aa1164484403d807a23c2136c31106062a6c54e821314fa2a0c5368a5504d90c0e18185c70b920c0c52a826d14de295c180857f04960bfc123858f05f227b448f89ee8b930c0c5348a6d14aa09b22e3ca6714da295413645c591ea1c244cb870c8397072c47845c386ba0d7c0e1438f91f6141447d816f071d170647981a902d2099a2c7c58f1401160e2c18d448b7f160c6a1430386062a22125c24b145915fe2bf8a3a8b7b080c36b88f28b77320c3ef8c848b731ea42b488f1007a23b22dbc6d5043e07542d9c005038d16ae5d382fd174916a65ba8b5116b1169e39f8706893b127447b45a5868211422cdc505013a09fa0fac1f511e5166645d88b71215165e282827e8b2b23d40cf82cf05890bf617e874711dd0bf617e88f48b2723d416a82be8833106447f459191e2121411081cc8aab067c15f451191e2056c17081ca877f15cc1bdc37b11ed0e3e250854e8613075c2aa415b82b623c213cc7c30f7e0712127c3df07b62422122cc33071e30d2111c9a10fd905ce1068935077e1442005c5910b26088c0b98269158609140058a55049e2974184821314e1002e184821304f229d4545800b1549164e0d28aec8b232bfc5784313834a2baa134c3130b220c0c545826904f229da2c8caa106062a1c53e430384d229cc52a826d846e2962134c237049e297a11bc3030b22164c134826d0b1e08da2c9c24b145d16462bf8a3c8b1f23dc2c788ef13fe15cc4fe458f91e627fc02989fc8b1b2ecc0038bb48b172fbc0028bf08b132ff41b08bfe8b0f32cc2098cb48b0b345c4458d148b0735042728d3e860b35841088d6284fb35a40048d6a84f3093c531827d0afe09e4520424f860a160c125824e8b0715fc51f424b9452092c476808f1455069657088f115c6069447e458182ca07ec0fa457f946e029c51c457d95222a4c30c861303a907c63c887f90ab61e8a0f6c8f303da01e40f8457986760d7419345778f8223fa2bac171014e09fa2b6c7d511f115ae11089088ac314142b085678a52159604e81c68ac3059c295455f850a09fc03f817489a7134c47f455d91de154e39f85f28aa30f3405d83d28a9f0d0422444e59182139447f454d91de17d40a4854b8bfe07522a4c2270452070a2a3c2e311e115162ed88ec8a8724b4131454191e20654478815903f6074229fc28f02b2099229ec4e70526098229dc22900f514e606280c7038514de2198431038514d62428487121114ce47b841306fd14c63d887bb03a914be3e088f886c323f41b088f6829323bc2fa81490be514ae14782868a5309fc142807f0a4b0a440e345238c2a185c485451590d6219c432886903aa183c308890a8a1f33e44368cfa8a1b1f8c3f381d48a171f8c3f087e703aa1b4448544ff86c211f227bc6bb11e5108e47e847f12d211e21fbc4fd07ed0a7e5b2829f16cd02e647988f70846126c1fc837503da02e4275c079038d0f2e3e883ca806b00d447844d78f1e0712268cd470a12352225bc94503e512ce158870c86f30de447b44af963a2cca256cb65052a2d9a255c6010c061072254c8fd084a124c23b4145828a05ec0e244a791fa1094252c49508ed0afe15f88f4894712841bd447788ee23f20a6c147029a17da23acd29041234aa239c95d057d11c664183e3190911be67c8cfb10e621d40ea446d8726134a235cc5518d5118e65f81e9198110866a58420889f1094266444d92da135221ac70d11e9108e47b849b06f10fd61fa8d5488430fd46a9441f90ce21944854413882623da20ec8d1119e242a20cc4d712b6) (ReplayFast.packedGroup 6 0x33ea101cb1704062c623a5cc8307e632123a4ccdb19d91d1e18983248e872c5c36a8b188e830d0427c83d68a1b320c2868c848e7b08ec11e81c28e7308bc11881c28e6f2c5c3678b188e472f3c3b98bd08803329c2008ca887d318dc1f4413d8cee1a2433c8c9f0cf60d1c391413995262a4409c813d038d1cd62f481c48e63319c397cc7b191d01f603e85f28e5706b415e472789261202392c63103891c8e33f8cd30e2e1c8666f871b99e2340238bc64b0b0e0fd4326831308420c920a1cb4516b104ee47685630f4a04ec0a189890a89060641c81811081176e47a82bd1296176a2acc55906111c462b185ff0a8916c647785fd0b621762387c8ff0466138c267470d91fa06b424d84768277050c09d85fa8e1723b42fe859d06d11c2635d86c08e0f1fc43fe841e8e030a0c4a282848dff07143688308894b0bc40fa4419832a12920a0c8ff09fa106209fc141027e242236dc8ff09fa102a36cc8bd11fe139411584d28daf156c18445478a8e0b3c2fc46d3851e058c35246d18cde19b40e246cd8336070a365c0a70ba11b260a485c902861aea363c2f7059115260e18549031f055c0c785f48d8b0a4404e828282ab23b438e85fd0b3a1fe41b4414b829605542ec46c3919a1dc441d459f91da167c2fe83688d83210441f876d0c6e075235fc7ef0fee107a105c82110460712102c20504160e6235ec23b02a11aee434886b03a91ab60ca88f08d5723cc17883c28127024c47646a785fa0bdc2fc46a5850e24d414444b791e612dc1c042f185e20c1c48446a3867e0c9a350c8f909c602141d9440b881623fa34fc2430482070a34cc73b0e2a17e234bc1fb03fe0e6234ac1690be91a4e217842d03851a460e4894903951a3e0fd81ff038d145617b82d503220b22040c0a301021452346c8f105c2055c0e544018802200447c468b904e20a40e24689991e32442388c7718b2318a080c8f50cde14b207ec8ed020224a407e468791f614140b684488ca73364677464999b233aa1a2cccf19560d1231ecc87193118ee62f8c788c73317c639463598723132319cc0f184516366078c288b1316342c4462d96d62e02314cb6b170d0c7e18f8b548c4f2d045aa462596822d6a18ac315166506960d28b0e8c472bd45874621834a2c222dbcaf516110d0e18b864919110c5e17f863d18e90bfe17f863b18c10bfe14e8639189d0a7614e863518750a7614e863318490a7614e82ff062e0d0c5eb429d853a304217fc5ad05fe18b45cc45ad8b0a18a45c145858b06189c5b64583863e18945ab431f863e188c5a1431f862a188459a431586160c7c58f430b834a0c54585425183b6004c1a68250834b0c2c0d28af680f7076c0628083047a01ea2bdc6cf042e16da290c8f50cde1cfc38344058cda208c0ef86470c62101220dc8150b590d2e44d8778861f235c2bd40d5861e0352069c41b01a5016620d805882ef14840bb40578a42015a11bc2370ca5092e11b8a830496161454c430b846e0c2c1a58a8488eb11d42c1464f88ea193a325c64b0c9d1a1667b8d068d0733d4683468199ee341233fccf51a0919f666a8ce48cf73354671467999460d2233bcc81192919c663f8c948cd73204649466998fe324a333cc5518d9199662b8c6a8cc730bc62246619862311a32fc3231835162e2c58c1a84e72e34139465d971e09ca317cb8f0c5d196e5b08b768cb32d8c5bc465796762d32005c00b165519560058b288ca72a0c18542378ca608dc52d465394ae29ba13ecd5904f90c966ab827c863b35646ae43139aae3572134c26916250be61348b10801709a40058b1484db0be457c42698ca60c4c192831d04da09a4560465385f22bf2328c2f915f509f66ad827c87eb35341fa45839a7a160a327cd3b0b0516fe69c85be8c9b34dc2df44759a2611d2325cd1108e9163e687858e8b0f34342c7457f9a1615fa1a4ccb106910d1e657834688c732b423185871971118e2318cc48c9331c431ecc5d0c77312c31ccc370c6b3084319c29d18190c8e5ee83228b172f7c191432197b60c8218dcbd9063516265ea8316853b0d0c2c4858b17a60a745f2458b8b162fca2c4c589180109ce5d082728c5f2e8c139430d973e0c322d5cb9d06190c065cd83008b1b2e5c17f43438c5a0d0c2c68b950b562ea22c6c58d176d18b65bf862996d2189e5a98625967e188e598862196360c7e5838315834a2bca185ca97049506962c281a5063e0c5455c8a95061506960d28ae48b0b2a041a5ca5714d5091e4f78246860b27b4123427d869609f41828d6684fb09f46b7434b869616141828d648b0b09f46b6447588ea349c2c28d1c88eb11d4698458f8b1e34942c28d1a8b1f11d4697457f8afe348c2c28d188aff11d469643498692161c65e434988c633221a3c3470b0e32ea1a3c463198d0d161a28587196d0d162318cc286470c8c1a2829d17d90d162c58bfa86471624604432186420c8c14e8bea8647162c5fc43218b12301a18dc31b06420a745f443218b162fda18dc58918090c5e18b831b053a2f9a18dc58b17e90c5e2c48c0284e709cc18b85ab17610c5e2c68bbe861b0d2418685ab175d0c362c68bbc86030d1c18085ab17590c062c68bba85ff0d1417f85ab17550bfe2c68bb885f30be4191826d157a0c6a17cc1a515d1092e1258321062e0c3455d424b834a))) (q (ReplayFast.packedGroup 6 0x23ba46dc08d04b923661cb87c111f1235e13188d5925a0992107c08b038d081e103820f0731234e5b282a516cd232e47c83b9125a0eea462c4e904210836462820c8cb319645a88b5c918f147c29b84cc918722fc41c48c185a222ee11982c88f1323d40d68788917329f452a82128cfb30cc3dc8c34894b23cc1ef83db0d2e129233dc41f1216231441d46798cf219f21a4c3490cf90c6e1a4867a86030c0418d47fd84d22c9a33ec7fd0cf922de3fe8ce08647118c6438c9c86430c843918323183922d61908c1890030c8460b446388c620021a3cca1068d22ce24e88fc85c70b8c47840b9905602e244cc11f1131226e00a889a869f141404e834f00de0f420b0c15302c11f8608f87e08833106447e46998d3223d2128c00d04a1227e1ae889e90c3218447a47f18fe223f216fc08f05bd0cae3b988e50655188e32886229147109c21481c29143109447d489f884e025a44ecc9f068d00c6026803091371a4c04b48998d7618dc41d48978c6217a2448c2d104c1223e33c867a911b0e241c689088ae70c2c40184af04062c0a029c0530ae623ca444c05f00c60982443cc8b1107200464d846290ff01ac037826080cf019c03682608f5b008400f813911da1814477468599ae336c67986850c960fd43bc84210c9a1eb42c3438d98660e3461a4389986a30cc1c488f6871b0e3447b463d8c7a0d1243ec7c5072623e226bc79109ad135647f84cf12de135243cc8f3035a215a43bca55102121d606481c690e70974034826290e32d645b7486f8b0e1c863fe87208ea311ac629866918ce19e463d87508b031604479429f917e210214cc29f05322422292c28f0a49218e27184d890c30b1449c82bc90bf089429e437991ee0dec4b18378882b105447746a3884e1a8a173c2e705a20f661ec88f490bb23c416a85ee808b010c02280f890b7323c6808c9f19e20d1c42cc7fd19bd215e24d82668bcf1c7c44285e690ab0234297485391f61254224445d88ba21b447d48518ff61fcc1db44c383be130c1e5484d87a6258c1e8483591f20eec49483b48987147c26384c3116223c40ab88ef0a4205444794831852e0d04416c8fb0c122644301482b91ee23cc023849b06f201241fc40938e3a168c2ea408f811e024a413c7650006071a412c00307da071a410c16b089108760ab82e104b9086610c821d049d20760ad85ec903710d42e282fd070105860b0819b0be920662a881c686af23fc11f8356842f2c5c58c8217043e071a2a5c5fd0a95205e3fc87ec902b097404c8260902703b40e3441181461042029c05311ed06760ce81ca9023084c53e43b191f20ec44b583b28ef7138c1d94751991e19ec64f867f068e192c3fe83f519be1de467884211a02161c326471791e605940fd81f2880307940ea4305860a33cc34287ad0e2d0c5630f8b0311da1d445348af1062904f618284010ef6310c6298c3d027909b630f8b0511e623c4578820304da2c34590480f860a1c5a33cc4010cf10d163bd8401068915fe182857e88c7100423146518c3e19422c4c7230b110c6e391831a8b0b187c1238585170d0c8639183208cbf1c8c32f48058c3e09b20d2c2470c3e0692134c61f04d10bfe12387230c3e0bfc639431f8c3e091c18f45838c3e091c2c14317848e1c8c30f8316853b091c30f8723053a3132310c2470c3e18822d6c61f048e16b2401c61f048e0c52185c61f048e0c2a109c61f048e084a32bc00b0cad192e182864a88eb0c1423a464f860a193a2c7c3050b1d161e18285868cfb1dec33e467b8ef619ea1a3c401068d0d262008ca5069120063bd8cd08ffb1dec66941ab82da17d201fc1cb007e07420d3c1a70356070a2d3c5a711e90a1e0b782868fe311f44a884808fcb12b45b947e191de04842b7854c8fbf104c40588f70fab0d041e6462f91e20b540cf81ca8b1723f424d81b108ed0fbe5b282a916cd0f9e1f383ef12110c3639184010ef60c145a884ad0c4e2dbc3148b8b061a18bc190858b182e198c615846b188219a4629867918ce19ec63d867f191e192c64f83f5068e1de4669842119be19346788d010b0d073e47a82d1039d18165498605152108de47c8c5b08e208da3dbc81f0d7620fa3d9c8f5035a1ebe17b82c48f5b3404681850f19d233b23d3ccf90eca33ea3d2c47912e611ea3c6c8f505aa067c1634087810e0a44132478b82de07d23c4c2f7058d1e1e60f8c430f0b309c3c1cc0b18251e0661f8c0b0c651dfe1fa864d08421de23bbc86d08be23ea32ac41306e90be624d88fc8017187c32a82f916061df43bb800a85f30be4005477d84062bba3bdc8fd199610ac666461f956a056c55b43058c3e23f2123c2470ea223b42b48304880332a46538401100e23b23bccd5f04f91dde13682688907067c24984828ed723ec1a08767892611222d0c8af11561802020c8f90b421f9c2b64035808200d4018476590fe21f40ea476387fa0ffc48444a391ee0d0425147618826202c1eb475f8ae20c223aec04d11ed1d6e09485d08e2323b42ff85630e221d664c485fa8e231c44476475791e6013447984a102de06ac1334097867a0c9a03ec09700f904f66288c6918f604f23aac385038d1d4e27d84d88e5723d417b872a849733b467e423798c631dc6454213846e084c1254751860a00f4123474f9826309a3a6ccf910fe) (q (ReplayFast.packedGroup 6 0x134445b882706090d163f28a550ae50d0e48387e514aa118a123c90714aa1f943fe83450e46091c30f8343193109ce48384d104e51a162688684861b241c268830c827b241c268813c862b29543f28314901f13444074635920e18d22c2ca550fca1612333c9070ccd11ae483846a834b29540d242ff920e29543f287fd05fd0c7e52a87e5063d160e52a87e50b050c5e48387e514aa1ff418b462194aa18822d6ca550fca16b2401ca550fca200a185ca550615084e52a8212895f1f9425746578fca195a005c7e500162cec5a743f589a20fd2210c4d1084126b64838c5093571f9459c49a98fca2cda4d1c90718a525fe3ff85690ba90a763f2890714aa307c14e477f89a2193c3bf489188ba07843b245a989ca26541d8417f91f21dc413c810782f605fc41c40f38a0a0ae415d88f70b5223f424982b5018a031c4bf87c108ee170c2118341055e260434388f911160d0440f816d122a17d443680f302b6268c41e84e5117e26543b988910762041c1fe8910934f26543bb49a3922a17d44d0c86d133b056c4724997873223e22d4c5a911f9265645e808d11f1264e22e844a931b1414429498b8fca295431084af0efa200a4c3c6270c5318a4180497f91fe261c27c897f11f1262649c87c10771261e47f84f90726231a4c2c4e50ee221024c1c0990d492606207831092ff1f0443e84cc92fb05bc35245a98852109c29c420796be16a2102c205040e093a1b3c6d10e7e1c4a154c36913060d9a152c2a9054a071a3f2cb2d045a2cba3d8cb5116ba1f921aacc330f6230d20ccc85919e105160cc8355028a23fa4bdc09f073125e61cc83b48d9b21a442041a383461b324b8c62d0b1101ee051839500f5257e0e1853906a2148a408c7f90f221fb2048c091014a1a92237c525038e022c132435588de06840cc88fb11da257c1e5817b06a911be3e088f9011a2954605822d165a11bc47d819911fa08b4002835510d2056c1688841111623c4317803b0de225c2237c8f516f61b8459e8b51095a195c408865b0ca2251c134865f16722d245ae8b731712252c40088b11a663424237497387aa24d41eb49718a4a09920d0c18b034220b23eec80b0fba174214dcb6505362d9a4b7cb3d095a2d14438475185c2021a237c7c111f211c464b8d49024a048447d846f19ce335c434882d0316307c61a8663185631043a8496b911611ea3a8c8d90f921f046248c6f18b61d423bac3610e1a23da31fca5511de29f4302830a85131494144446d94aa204220dcb4716b2245a0ccc189033220b2179c4fd08d90b7e4008c2a832723e43ff85a30ad9051609288fb0242051435d882c828b25ac11688fb03161dd40c9818d11fa22c42058961024a049c41d815b02f60bcc0a2863f08360b7a205c4fd0726138c1e38977081525b605183cc92d7064c378883a92cf1fe447643a7874e0f5a4b2c6dd0dbe071216fc11312be0b7c4b0c8f9134215b24afc55b0f221fe43d4495d835a1b1a410c8fb0d260d0441047e382b620e22aac8f5059e23d41198554833b23c401c819c88030fb43f1840092b700f43d4495991ea1c742e2495791ea1b842e2495586022dbc5c249538722070a4a8c09f038d253e039827e879f0f344b583ce91c708dc44145ab82b6072a231c7fd08c6187c391824706863272180c7fd060109ce3fe865916be09cc5b9865f1712198c2d5846b100219a4615888f188219fc62988e3101d16263fe858892971ff42d5465d8ffa19724a3c7fd04e50a763fe829c9287141404e83d0880310040e3433187220cc4193407980f201dc0e842bd91ea0bdc15e493f89b6137c444444991f60d042bc80910891087e01d821f10b9084626f8210927b23d428f872a92770d441e34939872e1f1447c493788261d844938874926723d43368618926323f4212847c80b7014402d827e925f05bc229492b80a201741e6492980a615c4133492787ae01941e6450789f2141c2f14721859e1b1a332cc13185a248c3308c530cca319c3348c7b111e323c33f889d0e42203a491cc2d0f0d24863e088fe923f1c74389477998c631f433b888f0cfe192c1fa8779084219342c38d0119e2216444e8c8f0d12246e2dd8c6e8eef139445f825c88bb11743bb81c6885710ac47e49198ae21b5a395c8f50f6624e43954917895a2dba413ccd719b5182e3bb88268c0323ec30089a70c151d566198c35048a1d52393c8fd0e4e2534254491386ca244c2f440d180ae0342413c45d104d1d9e47d87670926024422849158926114a3b3c76711f5244e47d81710ecd214e47d816f10a52446149828d12111b9637186e5038914c661985311869243e352828f0acd1ff65c982e3172109a63fe8269121a2c32134c2691649243658b8b19160a2554581490798920e5c3e288f8906f1a2c39a460d906e269c41c46078c0e18340ea48b3916611da482c38511ed12d627284b50bc5240e113842903552406478803d05c2074a475c033005a074a474c0ed01860ee2473c7f30ff6214406083b286670ccc1934727884a1c9a472c83b133620fa444c20103fa2422033c1c70a4a022c033887f111202f2471cc671a0231ec6788c8f113a2162239caf10c4623c45908b2304062c0c2db42c191ea11cc16046c7844a1b1a470c88311bf322c64685bb18de18e246ec8f505a214e415f405380a6) (ReplayFast.packedGroup 6 0x70a538c71d0bed29be5b7894a8493092412983c693fb13744fe473198561cc2536cc5909a330ac330846b1826309c09e8a6d09a230cc61a81e50f761432536cc2b0cc211ac60984d1184e1d2c3aa813c94d723b42b185ff0bf5299627284d28bab23b43ff85d4893b127447e4a639882199a123c2ff048d001e33e80071119298628f87c111fd297e4458a5d8ee21e8a2eac5d504f1296e337827893af30ac61389d694b31d540f0853093af248c4eb482199ae26ac63d8671111e20824f3c73911b90c764778a7d13cd09f618e827c94af13f41a884d894ab08b437084cc94a7156c105430196a20c0210ac215038d29461c9870e949f22044328840949b055c0a84a1391e61cfc5094a4b916a30aa505c03b03991cc6620873085d3282c298421185d20842524c5370c99291e20f890b110220f239ac6d10e69291625686290c4e2812521c88b03e1209e0cd882687ef138c1c983f6948315cc12e4a3f982a302c5114a3d9356286251dc63111c928e60e2820b0c6220e22f4c4e5117a1352192c62b0bd10c4e1898324946f23d4370871d0b8928d627e896c87f70e4c1fd4a33895a2bc44028269167a2d245a88b5d16e62c344a5896f135216dc1098a7c94632a4c3038a9092eb156c0e2409391da1ffc2ad8092899f25d42674a2f842616da516cc4113551ebe47a81910f5d0c166158c410cce19a41824a2b89c602341304305984e26ac4f48c7b0609192666e8ced1a06161c23a831d04fa27542bf8cff19ae1922514cc0b1445238631d88e0944f1b444c649c593da27124fccb3d168a18944fc4a2598fa323a10dcb1704362c62511c58d135a307c319442199fa10824f5cb3d0b0612b44b8457b8af62c5a4d1ccf90c1633ea367cb170d9e2c62410cc6313d51976009800f10410c8632e8320928f251c190465f8cba197a1fac9470cbd0c761fa831c86270fd418946679346199a4f6c9a318d126ae4d18c6684d309a44d5494b9716252a4d4cb2313511de63bc88ec92bf1cf44af4937901624da3eec7dd11dd231e46388fe937b089c4f649b9937a23fa4c6c9b911e917562ea88ec930b263447d497f92fe23b2205c40b11fd2466445898485e70bcc47f421f843e23c244cc66f123120fe0918898886f10ac21b42a9855223b2198c32906610586214816085af014c16b42f5852e0bd2391c723046d18b641f81aa8b1318b42c44a098ab6177a2b7c56f0b910cbe5498a91141204e20f4c48f03d2107a193c32f064d288617182d50bed1c860c8872093d7323c63b89ea943f30ac620408b811602f24e9c7290e32107a4e1c88f191e270a4dbcb6f0c5116165a8841a860316141804093812623b2469c9b70c6a234c4e94a1d8a56138c0334a1b8c8e187250cc66918f6223c647889d142f339c47d8cd70a1e1c6a50ac4af0c4918b618f84ad0c59284e2b884f68ccb161c2bf86649423216466d8cf119da340467e85870841283e01e81ca8e63268c398889c923b074448e85ec941b029c2ec426d84da26a2239c473135126b661f89ac93ef1a3c40e49e7895e27dc58c45bf95262a444f38138884311d42bf83f50b7e0c74210827c907f056c41f49d79346275a505c1e50ea927de57889f711e128065008588941300143034a0783a6056c41c4a0594ce23b457888f111de29f43028344940722dc67842cd859a0b22500c9db0c5927fe2a5841493fb13bc1e349fb91e62c14101858293cb2bc447888f3160a080c4f2459391ea14e42c949f9895a2dba4fbc4af068a115458b4305991e318c44e8c770692221c18249f59712252a4f9ccf908ba33ea4f8c04910e927be59089a893db055c0d549eb913a322c42c88830d0915ee2bd8b1892db0e7c4b6428b813a0a2a44dc3511136070a4f4cc3d1359279e0f2860685670acc35d49e58b6e12ba4f1c06300de21324f0c03d0f4525066318c76901f310433489a3111e319c33f8c7b101d097e12f894104c1277e2578b4693bb027438049db895e189a4ecc3990ac919f66198c350cfa1ed44854401990632143a5840093af199c09e49d58b7e10824e9c3ef0ea9274660a8c2688031f9c20049cf8c4e25c24e6cc3d135a318a1c2cc33070a30d23c0c7811359216e58b8b19042e0784367480f90b6203a4e0c8591a6a27024e5cc77110d15961eb83d3066a15924e4cb850601271e2578b4716b1204e1eb89271025271663d86770d12223c4e1c89d0cfe21644e0ccf11a02161c3bf405580a601524dfc33b064d26f627784dd09a516b62d685888e3719fc42c871b101d224667c889119f51c8e6328c7711be1c8c645464d8c9a070a4ddc9b50c7126e639f85a71332171a4dbcc0b053926d6319863493671b4c2b349b1800a152a481c46b12050bbe47a896512b10b2e17782cb058915b63b8856c920719a444745298aa214a2074c0e912050a0e29282828ccb11d42df8664935f1d2c0e383ed99060fb4642490795e20d123c0cc1f182a309c3c0490381ca072a412cc83190a1d2c412850c8f6f047c09186370f6d1dbe3b786cc8d9f1b3c36a81d4904f055c48147fd8ae20712152cb65054a2d9a3f2c1570be91de62a2856903951d1e47a82cd05da0b122eac55b0ba9091e31e82470e4711c462c466587ea10843a3464d86a2150a30fc64d084115ce17182cf0bed134648384d10cc9118e2688778860b)))) (q (q (ReplayFast.packedGroup 6 0x23d437080ab098a12ec25f84c70a2625dc14f87c90f8222bc3e787d111f223bc56d820511f2126c0ca847d11ea1b844778adb090a222c461815b0c62071426b81d70fda0b0c0a8884d00962142102c49b032a131425f84c70a2614641d889450766213410284c303e6170c1b88373125609421d9c0a315310ec6432849b032a0e944ec839906e621342e080a30b85012e02581c2853f1f24457835901ce147c26284bf098e25dc4778413093606543b988f50dc21a64406880907620b8c38f829f05c606543b983b3007607fc2f788bf0b890a7e0fd8449083e22fc472884111160a7a2e2c88b15850ece20989d90f8223e21d8c49b032a23d437089570bf22b6417e8a73074a071c4f189dc874b07ec2e2435981ce1dcc28f88f50dc2131425f84c712ee23b451b8a710e3a23cc21a82fd076222bc3e487f907660d843f6841311de2b642f285fb02560f2c0ef85c306b2028c1d283d28767126c0ca847d1116290c1d9441183e20ece461863107950ec63e088f881cf039c1d880e70822039c3fd84c509761fcc04683b288231fe447643b18fe623e2073c8ef0f8223e43e887cf11ee147c47a86e1098a12ec26385130a322b6c47981950c9a0d8423487ed0d6620d410284c30b86020c1d880e701c61042073c5ef01ce1042359c8f30936065447a88f90dc223b438e843509662b642f28369011e0ed410285c50731193628f87cf11ea1b843e88adb11e623dc4bb838f0a3e1f3c47a86e10fa22b6c3e088a7115e23dc26284bb0a2625dc326883511e6126c0ca88f908fa1214161464d95b623cc24d819511ea0554388847d11161c222e2c16303e912963e787d115b623cc24d81950f8223e429d82fd03ea21941d2c16307310b0e479849b032a219407cc8f3094a0e62055c977015603e214fc15b03a103e600b8011002a193447b40ab8a3e20e43e088f9098a12ec25f85130a3225dc07c88390f8223e419480ab0a3e000426284bf07560b0c47b40f981f223e41f088f70f92027442640f991ee02b4055877311ea1b8400086b3065202b4055877300020e9447a86e1053e03e43c888f7117e171447a840507951716479819509362a2c3e88a3881f3214c2e28a3701f1214e47b876710ca071a14fc8f50dc2278447b849b11de0a7c42949e191e623bc3e88ada8d67214447787610fda22bc3e8879115b607144798631032a126c54588c285bb1b840e2868b0c621cd207cc2e311da23dc47d87670926071c022803b06f600bc07c429f87b60f7c47a86e10d320654545868f117e207c14f88c30c6211f44f084850a6a1fe435f88ed0e8a203400482dd0a5a1acc56184a5038d27863d183cb0ab604ac4768a2113c112960b184a493c327845034a8b911611f214fc29f111611f2161c8f50dc223bc3e487610586213405387d115b623cc0ca868f093612dc0238a8b038e0bf40b181f495b72b6c47a4ad992ae219241cc7c111f2131425d84bf098e147c4bb8ad9011a23b441c877301560ca41d5857311dd20e600b8011002a25dc32688f68ae723dc3fc87610fda204445788b1114e0f2c49988f3032a126c27f888b1072057c2b9852b10ca019a56cc7c10976131c28f897715ba23e419488f715b223ba56ec0170022005432688f695b71b4430c4ad99162097c2928865126614841e5486591e6065424d8ab485b30b6413147b98c8e1cd20d3c7b911fd01ae3e0886511fd017e035805f07a500c60d38030954b23cc0c88aa4874f05c413f406980de01a41da43a387460e9a56bc05305a52b561a0892695a7056c171803d03952b462368651161a27bc2c24acf91f60cfc2138984959b34043bfc5870efd2b2e3e088fe9593029c2ae4ac794d21622562cce7109233a2561c8f103fe00ec503448d91fa06542468ac1890a11ea20cc8fd084e10623d4c3610f51247648e88f092d323dc1bb896906f92afe21288fc957b1f0c47c4abb801a0d342f9c0850be5085e10b88f0957323641ee8834956f0e6441a4ab583fe011c25b4ab391fe147c38749cf967a2d4425689ce956311b43288b0d13de16dc25789f9167a160c25686288f7313ec1e3459782de165a3dac7b50f7121963e287c110c92abe4f18284860b1d541824aad903e23ea555c46b0cd12aa63e083a094eb004c00b843314e92a9e0b181c6954b22240fa43878a4a0e1c4884a3f93d228fc1c28245054a25c2551c50313012a862e48149056524be2828341125d2a7e0d481c3009a0f0a4e1cc13124630b44d5866118f6199c33b89c285b7242448882db04c12a7622f8a589537026c12d4a998986170a2eec9e3038d06c60d685dc835306c40d442a3854e0a8c0e34a978efa27ba224c8fb09f2112254acd090b0d1ee63dc890a817f02dc05f837a89eb13d44844a8f91f613e43b5465d8826126c47d865d05a5219611584fd078d0ace432886705652a3627a89809517014c2e84a8981462132543c2350472170a542c22b09aa186c0b4815104a61a92398ca1710021cc2541c8cd14712a0627d816f04fd29fe27d892e850f13ec143465d91f6013402384f906821974224853306a224da438cb4510e2272209fc5d3027e0c6253dcb470c4a0c32539c02314e524ee27e893a94f323ec27c865c94ef02dc05f837694eb126c2c581a908ed284663787230d12220c1a38a1094e703042b241a98352) (q (ReplayFast.packedGroup 6 0x4543dc406982f601a2491ca9f11e5200e4018ad08063004401840b9900602e2483ca3f11ed236e49d88fe91a72ad447943a5874a23ca462c4a1125d22be53a88fc90f727f447f485394e223d241cc66d14b508461ff821087f70fec47f4833844e2932217c42f048206aa226c8ff089a1332262c4c511e912961b084a4819b19b4066481b91ea08fc3a347e3803a006410b47798046007c10b436f91e60dc41b783350d1e07ca3aec36905c61de2279c4e5117e265410e437f8a0613cc444403786fe00dc1ba448191fa11dc4a684808d231a4447846eb8c56239236bc81f117e1c2203ac075129d1ace48388f08d4307d4275895086fb23dc1be892506fd197647b819506c2126c23b465382b618c413146418c8218ac39a464d8086074a293c8fb0c8e1ee441985268c73121c46242818dde1bac154406580de01941404189831221022a9c8ef0ae2154a2fdc19511e1179637088bf0bc51716023838086670ca419945738dae014c43c88f68ac723cc0d6849b05ee14b625b81f5008e2a9a275c1f50066099a262c5c7133214b20f7c94903dd130e38e85fb06d2158c2ce86ba897f0f841db404591ee011c0228968897723643e088ca894b0a5c1ba444998fa19dc447867f0c9609f430f85871a0233c442c889d080f11c46474403832a11ea1e0c225059e14aa1dac4310866132c2c943b38b8612a21b2c2d109c608cc46d43598466138c40a42d991da1fe4388429f845a08fc1b5425191ee124c19e837481ab16ec62d40cd8dce0d9205ccad1139102ae0b181f5013e1a92025c04b11e1017e02484ea8097012c26284bb097e131c28f897700be1e443c788f70a5e02e43e880aa817323b447780b905c2335c64b88f50f9211c463787c118b623dc04688151456278c3aa8c1f167a11b4328826916921e3c3c883f108e61ec432b865916f627d4190866308d619a44478d090a1e1f4456d89e513f2302c4e488011826248c61389ab13d231ec11b86891106227466d88b719e61a04680858708ea09f44ea857f19fa194c31e86390c6a273c31940b98fa223d447783f115b60e3c47940ab8a3e23d402f87910f1e0fc447b8977019a131c025852f12ee147c28c8513097e12ec26280ab00be02e41708cd7011a20543c888f50f1e0fc426b806914562cf432b8af1100a09a45a486590d161f0462d8d09183e23dc5bd8c970a1e1ee44798b0504062c3460589ef07ea1ec44fa8801185619842358a7d0f92084c63789e313ca11c43aa89f90cd231044e4888f1356304c63d8c27191e27a444e823710b2220c3408cdb19e634042c3847504fa27542bf8cfd0ca618f431c8635139e18ca066c8ef15b60e3c47940b98f92035447a87910f1e0fc447b825111ea1f2447b8341092631bc26b87910d161f043c783f106c2143c0668931017109464778adb071e23ca06ac8fb19ce143c2388c6f167a23d43c8878f07e22bc440282691692299c23684730f62195c32c8b7b13ea0c846848c1f11ee325c4778a7d140a181456d89f911e62c144e4820313d622d46058cd7182a1e043198c2b124627b4330866718f619ac447867f14222d4446940b999ae325c2388c5b16f62cf447a87910f1e0fc4578880504d22d24533846d08e61ec44fa8c0b1002195c32c8321183e30ac330846b0cd2223c26b8d0911ee23bc53e8a050c0a2b6c4fc88f3160a272410189eb0f0e1e0431989ab046e31ec4418c8f19b6227442c868119e634042c3847504fa27542bf8cfd0ca618f431c8635186a0e143c980b90ae503360d18195010a23cc03487b881730f6c1ef84850a6a0b0c48887b902b60b62034c15b02be290202fc04b098a12ec25f84c70a3e14643e087c90f9e1f4445888f901721dcc4778adb06b223cc0ca80690a3e1f3c45887d111de2b6c47984c7098a1f243e088f901721dcc45388af0156144c4bb87f90fda23dc209880d1012017c34b84c3094a0a7c47788f70f8223e434b83db101220343fc88a7116222bc1e0834111f609440e18abb0d4203ac20180cd01aa101a14fc29f097e25b214fc1c30b86094432e405f897e131447c820511e6126c2098195015612ec1da805f010a130c34781c30eba12da034c8ed011a28ac55c8835102a01a41ef83db0d2e071c01d88f70936011c1c081cd015214d2128c8f5093606540eb875d0796206c0af89d311c908161ee83350ec102e647788f7040a147c3e788b10fa22b6c479819511ea1f243e088f9114e22bc02584c5097612fc26387e31082094447687f911ee1fb420980b905c612cc36983b1053d02e6404880d082623dc26384bb00961f0447c825111da147c3e788b10fa22b6c4798195015623d44bb825d10e6021426185c30386197402689d3096602e2102c88b0a3e1f3c45887d115b623cc02584c7097e13143e487c111f20d642a088851102065445388af097625dc24d8a8b0766056c0ab88e50b86021412f89e30b8a147c3e788b10fa22b6c479849b11ea1f243e088f912ee203440484490e7617e438c820511d917163f687f911ce23b434785799416071a224c90b083e21ec2bc43b38976131c12e808515310d6647982e10a8e23b417e86d30ff223dc3f688650826276214fc82b13b1094617088da8097012c47b40e786c21fb2025c51f009623cc47a86e111de24cc29083ca80970d6407387730a3e) (ReplayFast.packedGroup 6 0x2b0c2d54079813201e4352448d960a23cc4788af1157505ce0aa86d681f307940e38399066a25ca00fc4b5056a0abc60580f90032007c010856681f329f4109865104d2002c2398b4b0cb21ec45a888ef133e262c20d894b06422b7c15d87c118b6307c25a80e705720abc4008c2b0cc211ac10984731316106c476860514ce23cc47b87c111f211c462d88fd0936260460f8c97160a342463783970ff21fb41b0847b11e22bc410185c5091a121c54280f9159a27643aa81c7143e213460989630812014461389e9104234cc25e85370052099c1fc837b04de22240658172933f2b7c15d88f70f8223e42388c5b14fa084c239865104d22d2c3d888fd096a34240738c6f05720abc06380c501e614dc60584eb0b831944134800b08e62d2c32c865f183e23dc64b88f319ae23c44f28a850eaa2b64481873089d70274497405f91e623dc24d82b9055e011c27585c10166017a25aca7d04261944134800b08e62d2c32c88ef0a1e039c2158adf18de335c28484c1087e17942bb8d3319ce2cf43d8899f11fa23dc56f80e7098214242bb88f908e229f410984730ca209a45a5842b0bca1ec462d8d33087e325c00586591a1231bc66b82bb05720ad415782ab011a02545a8896f12960c844e182ab055e0ad415c842b098214242f288f7011a025406280c700e609c405981c304c202bc25a86e90dce017c1cc89890ff629c24e1ca8115b211ac334888f142e22746478c7b1356287c6058800933f262c4f0894b0642325c6848b51095a189c31488b5181629ca02fc8f311ee126c00c801d008e158c02f837892cf10ac0b884430c0522ce27e827f1419225655088ee90c7103c48445d18292174435d85750ffb142441646458c8e1f8447785750a1220b443486bb0a9a16bc3fe45a189f2218a2b7c44f11fd039e47b88fd05760ae4073856f11fa0aec15c8423111622cc23b849312ce2c0c3dc800b10ee11cc5a586590ade1f3c67382b9057623f4211888b1166225440f850f181634244798adf18de335c3228791183e0fc464b87c10fa20f2c47c8c5b0da2077c50d83250c8e11c44788af1167a0f0420685a10b6e1ec45a28a5910d234cc5a88a330cbe2d644b78801061a270c257885b066214e4522464583061fb2073c8fb01e6124c47684770ff2039a307c86b0c8a1032150c81f0eda0a84366815b0eed0ace05389fe83071f3c40f88f3056a0abc3f787f7133e1f4447786d10e7e00243ad841f056605242b883f107961c4c32381830c1d1d6e477873f105a103428486470aea07143ad86fe916722544b388f305720ad41b0835d0fa21f3c3f686d10ff223b429c88ef03be071450981710fca23c244ac81f12ce23cc15d82b9056a22cc44a836106ba1f443e787ed0ff21fdc476853911de077c39f86ff038a1e7409488f1029213cc15988408adf0aec15a83a0856723bc35d82b30add259e15d82b512ce2aa447c496792ce23c2528ca5111fd259e47b82b50576063c47e89670e192a3638a8a8c953f142427e85e2950b058c0fd81f695030a44352497b92f62622398cd3313c21cc20faca8511fd05ae0b581f5037e17d234ac1690d2a06fc0fa47cd8dae17f43e6470f8f221d7a0fcc7bd0e1e23e20e8c04703fe07e20b2c16f09d60a1c540806302c9026604c809f03a11f3638e8a9e8e1f1f243e6870e8c87190c4794121824a0484384888b0845190e2508266889b23fc27d844c831f05a40c7432786520c9a192c64306492b8602981710d6a21e256fcae10f922b7a570c7bd11f12b7e47e82b508152b7634788f0812b0254132807f013e07da56cc8f7183e1d543314a1f91ee307c3aa8a1e930f12b44c3498f9082263c41e49a5934a1fb2568c7f914e119ee0ad867a959b0c7c256862880cb23cc0fb80650d1d2b0e4458708877b0a3c1de4abb84062ac255ccb5108352ad628484b48d431a8435240b3816600ac0e14aa78a12213254fc59d05511766053854b0bb1260e0b18982812b025403b81f68b8b23cc0ff85c4953300fc0e58399004e070c02e8051109926c64d881c6951b1cec389453b85fa0bdc29d498b960a23cc4768a670c0a262a25fc8f9011212fa42ec1c70d1e00ec42e4a7599e21a0456642c780b60b1a539c8f918b611c44e14a7189ae1fb252dc15b03a518e61ff8638949b23cc34b81f692b7256c3d5888b0d21113e27c844e8e6b07140ad88230e69290647e836108fa124c47b4009912a002251fc8fd0b861c32492c8fd0b8611da0fbc8f303ea24940fb451b8a362a32510c33907ba0f420b2c6a102ca071a201c8411116100c4784a0b82b60d924bcc88b08451cc64a58730902b20544bc4359811a0d62503c4e511c927f63e088fe93d71fcc52e49e196a2106a4eec15b134d273e03087009333220c4cbc4711915259e1b085c30fda01ec4b3408b813a022a267c8ff099e134a4cac2b50556098245dc2cf1175162e47e835f0b1525b647e8495084a11fa353c6e10e3a1a9a41bc11b0232056c41b493392660f2a3c5c8f3092a1e2a27ac3cb11fd13be27784f492af13f42b249518482090c2e1494f804200641128560810f0894168808692770d14478492f803e006446c87c1132e213237fc1c50ae21bfa15fc2e30e3a0afa293c1150a4d1ee6134880515e119ce47988f1032e19ca2b9c8990ae514b629688f282f7))) (q (ReplayFast.packedGroup 6 0x16121b4c5a30bbd0c160c188f3003e0aec15c82b51096213c47e88ff092a113c212839309aa23e448c847e83070abc15a82b9003e0a5c47e88fb11e605ac4c2417991f623cc1c7816b91e6165c028817681cf197440b40d782d623ca00fc2b9056a0abc073801f11f6035c479859700a223f40bbc8a300520f0a06bc01f11f6039c0bb801f11f6039c06b842511f905de47f842511f9035e56f801f11f603cc15d82b5055e0aac47888f7183e11b43288269001623b44778473169619643e088f908e2316c64b8d3311f631bc5028b47040e1f3c4088d0907e21f441b3871d18162ae459e865f129620046158661129e053402dc52b18260c1200fc8f701ce23f40bc817714d2016c06380c50a6e23fc56f80f3003e34242158c6f056a0abc15587c106d22b7c15d88fd00b6031c07380c50a6e23fc0c187c111f211c462d8179111605dc5348c9701e623bc00f873f14fa084c3288269001634242158c6f056a0aac35c8c1f0aba029c1cb88f115e211cc5a58c0b0cb2035c0a48c3505d21b243fe892e81af0c341a28a9101ae28c42df886b07ba2a9c416436991fe183c44588ef001234cc6738c970e7e29f4109865104d2002c2878cd711e22bc42398b4b181619641508345168e2784103894b0cbe200453983690f9e1f4436888ef00121cfc5a8837b108e0d5430e8b3d130d0dee20b875b0c8e135a1b4c82d0c02191c1aac7d111de29c41e587f70ae22252150ca911462035e06b82a0861b335c5a382070cbe1cc43318902830723f40bc817714d2016c06380e7018a14dc56f80f3003e342463782bb1606060c4c88c1f14fa084c3288269001611cc5a58659111623fc6998ce7192e23bc39f850f19ae1f3c3e887c111f2316c4788af108e216dc605831d168e2784103894b0cbe20046158a730cc211ac334888f0e6230cc61a8355070a1eec42d85bf15621b5c16e85710291060e53e82130ca209a40058b0308e62d2c32c817714d2016c47e80c701ce031429b88ff1a662b7c0798ce7192e007c684850f18de335c15a82ab0c1e1f3c0c187d10f821b4453888f918b623c45788c1f0c8e1874238852b0b6e2cf46058a59063a1ec453d417980b623f406380e7018a14dc47f88ef003e002439f842b05721f3c3e886d102f210143708a71038a1c4c1b687ef0fee1c3c56987150f3a291a0bcc8fd00b6031c07380c50a6e23fc3e088f9011a007c3e787d10da203cc47782bb05720ad415782ab11e205e401d80e3007a1c3c1f883cb03be191c41b8539123a0994057897a82f31b44477873f11fa10ac288868d019a02cc0e284d708f615c42ac88f7093a126c2e884f682ef016c47e80c701ce031429b88ff003e10ac15c80e502ee1f3c40887d107e20f2c288817a82ef039c47e801f00b6031c062853711fe1184233888b11de1cfc3f080e101d6039421582b9056a0aac3e782a110221f441e583f10da2077c0bd86470c3a18ac52d853902b607542a680af0162099425d81e100a60dec04f89f080b7302c15a82b905762b7c073801f11fa016c03a82ab11fa109421588ef0e7e23b43f086bb105a325c45588fd084a10ac477873f11da1f8435d882d0a12339c60f88f714fa084c3288269001611cc5a586591a12143c6378cd7140a2d1c103865f07f623e425a8b3d13f2252c400814b029b2d44522414b9a6a0fec53688f880eb23b4477873f15be0ae415a82af055617f420a88b3014e13f40b8828500fe23b447785fd082a16bc27e80a70e7e05242b88053029a078447b87f9055201d42a286fb023615a449c87ed0e6a074c0e5884d06c211844f8837880eb2b44476405b855e0ad4073801f11da23bc39f842b11fe016c0a5860f02ee142447788ed01ce10ac00f873f0fc2016c0a588ff00120abc15a83bf00ea123c20b86470ba215c41e5407595be23b447f87c111f211c462d80e711de007c39f87e100b6052c67380091a660abc15a8c1f11ee34246378cd7082a1724053857500ea09fc142840d00fe1aec14a81e1029a1d54069855f0d5205e464b8a7d04261944476847304d22d2c3d8800b0cb2143c38e8a05167a2d1c3128c0b061905e6308870706d105de304860110d2152c20a87cf0c89052e02d88ff055e0ad4073801f11da23bc39f88931322052c2848177014e01d41df84ab0b921ae4069855e82ef224c477873f082a157425586af0e5222a4389414b803e264402d8ce701ce23b453e82130ca209a40058a6711de18142398b4b0cb21cfc3f0850f08562b7c6378cd70c061aec0a58b510f622d9c359841b12960c8469988ff1a12325c3e085e5167a189c31488b5181629ca069c17902ee034c21c8437002a004406743bf8e521f443e788a906cd016e47e80e7055e0ad400f88f7057610f421f89810852110c22088ef057209fc02d86a5159202cc56b847b077e102407a88f1090e244200fc8fd01ce2b7c63782bb05720ad415782ab003e23fc21984310a72325c47e88ff084a34d4215813d0b0b102c47c413d91fa23cc47b849b14fa084c328826908e62d2c477898b168e081c476860514ce002c32c8d0911e217142c2894b0642302c25a8801091a307c61586610f0e199c47b8ce70a1e335c60584d118263164613813d070a0e4c3b888f309fa2a1436c8a1d107e296225ac8ed0fea1c740aa85a30e22233435d897f11ca) (q (ReplayFast.packedGroup 6 0xec647c8acb0a6e23f21d6c93b0619037e1ee8399121e149406ec07704c60eb413240d791da1ffc3b8859f14d606040ea407580ea124c47e407580ea035c21388fc81af0aec03a8017002a0ae449240d1802e004447f842d06a501d606888f309420d040048413056a0abc03a82af0572034447984a10012104c15a82bb002623f400f88f101ae108a03ac02b038601442cb402b805601d2068c8ef01ba037c07988ed01a2077c06d40d191fa034456f800908260ae415d83410762170c282892a8763124c23b40df91fa124c06882b905760d8423b40d181a22b7c1a08009082610fc495801f11f9037647f80dd084a23f206ec8ff09f20ad415d887d0999034615a82bb01ba034447f84f910fa1332068c0df01a200ac1a083b101e623b41b081df0796226447743b195be002420981c30a0a24aa068c0d1092623f2068c0dd05720aec23b40cf8caa00a40f3805501a2033a1aac81308a10d3e3308c1f18550d2e47c832900390d1e47e849b12490c9623685b6863305bc32142f59002198c615846b101d0bae13c88f8803b008c00e8ab711f10a4e3b68869131d086648b89c8816f02dc06083d6842b2c344f7418d822a046408d86e70c81062e45f850511f6207c54f418998de316c6318c7d080e0c6c11b834710b21a04508418791da152c2eb418385da0bec48441798856207c1ab416b844223c20a5c827038504f647d84a114f103a63d78b030b05039e5ae8b7281c723fc11f844c81bf0ae447e82b5055e05e447b406f80c601bc1e940dd95be23ec004841311ee0d04282892b003e23f206dc899079501d60148374803f23dc21488a30b8600a4169400991fa037400488ff01b610cc2188539084a23ec03a8d09001223fc06d8433086229f4109865104d2002c29c88ed11de11cc5a5865901ba1cfc3f08c97084a23ec2878ce708562b7c6378cd705760ae415a82ab0d762d443d884fd140a106c4a58321003e075460580df10022cf40a688f7183e052a00fc00911fe036c219843114fa084c3288269001614e42398b4b0cb21ec45a88a050836252c1908adf09fa10946848c97003e31bc15d82b5031a062c6428c35183e198c69a8cd7181620046158c410cce19a44478a17113a323c63d89ab07f6316206fc8ff096a18dc47c88e50726299206dc2b5057600241d0405b957a28e201dc15b069d002600486e701ce00243748adf00b623b407980dd11de1cfc00f83f10aa615c40a482eb0b6a0d2c47d881f115222940a282f4801323f402d88ed01e623ec40f88ef01ba007c15d82b9056a0aac47b818711b21f4400487d1003e061c47b88fd15be016c47680f311f6207c47780c5018e037415d82b9056a0abc155853700762b7c3e088f908e2316c60580db01ba19bc33683ca81b723dc43b865104d2002c2398b4b0cb22bc4684805b11da03cc47d881f14fa29a464b80dd18de0aec15c82b50556038c06d816b152203343188325076224ec60f8a5b013e2964186403b80761dcc05781830a7204f442281df1082135c538879f0dfd00ee3e088f911b223c440f85a906d6142442288e509d6056c06f8487090a118455188cb07ba093c07481d300760364292831881bf23e403c803f03960e6406f83b8801325e40c487c111f21f440c388ef11f6002440f873f108621141aa8527019a18c4505836a831306243b985430a72077c26b8a710f3a1bfa0c4c83d13ba2102074c3dd0432085202dc8fd05560ad43e088f910220f2c47780dd0e7e1fe43e783f10fa21b4448f868b00b605ec1d8815b064a21dc3288269001611cc5a5865911e2077c3f683611a12307c47b8adf072e302c3f0847118b6325c00f829718de0aec15c852b14b209bc1a7840f05260a3429a80e9084611ec5028493061a10c429c88f701ba007c56f82bb05720aac27e88a707ee2a6403a888b03aa1aec0c443b182b62354329434f92e60f841cc88eb12d227c4326426f88120f6c4b9405b981621dc3288269001623bc06e88110ff21f3c1f884731696196439f87d10da2247c59e87b10cbe23c43f683611a12307c47b87c111f22b7c1cb847118b6325c00f829718de0aec15c82b5055e0aac47d80f30952281469989f9129620046158661029a0d3c02d4183815e031c062813d0a6e178a0b5c7fb0fa229c209ec2b5055614e403889a6822f14dc1fb40e7822e0f2a06ec8f1027a23cc00f829715be0aec15c82af11ee2a1406e84fd11fa126c432851b01ce1f0409e40e791f20e4c1cc89d907620f442048051013a071c386847b0a6e12f4243802907f221e41bc888904de032c1e440dd91e2037407988ed055e0ae415d82b511fa23cc0b580e681bb0abc15c88f311e223dc5428a7d0426060c09e881f15be31bc15d88fd10ca26bc06e86e1117e2a7c49084eb18b62c143dc88f311e2080c5788805161a27bc5a589e5168e081c6058d090b81037615d82af11ee2b7c47e88f110ca0ae453e813d0306143c6378b050f7223cc478820315e2201458689ef1696084c4f28b47040e27e44a588f718162004684800b0cb20c8454289af19ce34cc66b8c970f8223e462d8a73073217043d68291091a022c53480dd14cd0dee3e688ec860b2cf425685ac827b23f449c830511fe060c56f8c6f05760ae415a82af055604f42158356827b0d5c21984310a72325c69a88ff027a) (ReplayFast.packedGroup 6 0x2d44ec403b91e623bc39f82b9056a0aac15786d1038a135c01d404591e623bc39f82b9056a0aac15786e90dce1c141f884d70f8200ee2b88a1301f218540b88071043e1a9429c82530a4a02d41a5402f91de23b400182f911e61f3c01786e10e3a1f441b3402f90ee11cc5a88b3d12de12b401786290c4e2812017ca7d10ee1944134800b00060be45818473169619643d882b9057628cc19088b5069e002460f8c2b0f0e199c64b88ed0c0a299c47e846115be0abc15582b500f22bc46848b5100ea23ec2878ce719ae31bc01d84c1005e1d5402280cf042d0116182878113da31ec33b888f0cfe284431a8c0b0c6500ee64b88fb0a1e339c66b8d33138a1e0418287e3135e19a44478a17113a323c63d89ab0f82316a015c8f918b611c451e4003801200ac47780c500ba014403a88fb15be0ae415a82ab055e035c004802b11de0314476805d00a20054009800d085601d42098adf056a0aac157873f0076013c37086e70df6000c28488ad050a09fc069807f0161000e022805311de23b447d886b10d2152c2e9805f098210dc0698577087623e402c8003008e0ef405886a501661492001c05310d623b447788690a96174c02a80030d76051c154405f91f621ac47688ef10d2152c29480030d76051c154404590620f5451a857711f20f741f08045038e00dc1b080da807700ac00488ef018a23b402e8051085601d447d841305720ad415582af15be23f402f8297094a24ac1ea8377146a1f0406d85090192179447c80cd008a00ea02fc2af00120ad403a802b00a2031447688ef0856076c404880d11f6017c004807511da202440688fb10d621a44e987f90f9e061c1b3855b07e1017e4168509119e0e9c206889300be22a403940d78156035c2e288f081af104c06b84c1005e206206bc41301be1b84490818b01ad037e406880911da10ac20985290a1215dc47c839907aa0a5c19a81c701be019c0f08967156a1aec435886913a61fa437381870aae0f2a055c0ab11e5035e4ec88f881670e6419a83d48163079c0ba404f801223bc4068809018a23b402881db00ea0ad4157804f052e01cc47d871913a61ca4416841d0a12224c1d3840c809f23bc06288ed009e076c03a88fb0012104c56f82b505560abc4958a9f03162ad43bb89950fd61f3c0ad827111fa1b440bd8573079501ce3e7836680bf1c64394890a805f027426084c9155d00ae01582b9055e0aec017888b08f60d84059837103be01cc0388267030900be01582b9055e0994017836101660dc40ef807300e2099c47e8467030900be01580b1085601d447d88fd11de00bc45e80d708662b2a017c02f11fa00ac058853900e60aec15c847b066a0ad415582af11e21214243805e805f0ae415d847b11fa00ac19a80b1052e01d415a82ab055e23b401788f1090a121c02f88f10e3a1c6439488fb0012104c15c82b5055e05c4404880d13a6259c2068509083a224c1e0882b0acd00be236865104d2002c15d8adf11da1fe462d82b908f6342447e8c0b08e200ac19a80b100ea23ec2878ce719ae31bc15a82ab055e29ac1bd8b3d1692196464b8c1f005e325c236865104d2002c59e8b490cb2342447e847119ae01cc2198d3316a21a9454084ad051e2d745b9865f15b211ac334888f142e22746478c7b1356287c400894b12de11ca017c1c300520de42398a050f6227e432f894b10020d3c615846b0cd2223c33f80f516a212b43138629182629cc3c38c271a6626ac26084bd18f6323c44e885919e234042c38475062627542bf8cfd19da336c441823713d209142b38525005d03d607a88f1090e2a8c1c386a484cb1f0447c418591fa0ae415582af079619bc07c88ed0ae623ba07cc8ef141e1d7a06bc77110821dbc004853911da035c404880d13a5037e54086a081bb1f441b3405f8d4a2a8c292838706f200a447580710385010e2e28a4d073201fc017c07704c500ae5a8802b0a1210ac26085e5167a195c256865b10ee19441348b4900ea15dc62d88f915be24d4004841318de0ae415a82ab055e0aec64b88ef14fa23644b983dd008a0e6402183dd07c2307c2388755073200dc0198047005e0d84059852d1522077c06d8473181634240c240438caa0ddc0598043009201c40e9404580360a3c06e8288805723f400488ef056a0abc02f80df11de00ac37087d1008900ae01588ef00121f0447c88d90409017e479805f1366033e46c87c1040a23e2022c7cf06cd00ae5a88a7d04261944134800b095a196c59e8b491a1223f4015800911de307c64b807508262b7c63782b505560abc15d8c0b019e0d8405987c103be01cc03888f918b6036c487847111da006c1228855027209741d18473008a0612067c413006e159c4878525019e01dc07c4185862a0c3207cc85504c900ae0048413005614dc47e40df8012104c01583b10012037c209802b0a6e23f206fc7c118b62b7c004841311b20f3405386fb0df223bc60f880d1012325c53e8075056a0aac15782bb01be00243f58adf082623641e680a70df21bf447782b9055e02cc0ef807300e20f2c49485d30612172c476803d11fa119c31740df8caa00dc02985d3030a0f5c1cc88fb124e03e423882130ca209a4005842b18de2d4406f829b06da1c742f2871f0cb623b45348af108e610745a588810cfa0a846058d090759))))) (q (q (q (ReplayFast.packedGroup 6 0x195c02f4289862a0c7432c87b1051106260c488f8808f011c47941a584ce06921d3cc4313550e8e62189ec8743310c3334391988227b21a7c8b5069d0e1e45a8c2c870b20041a74363900230b21a5cb7113910d163dc8b48865b1ee45a5400b8f72002a134c26916910c761348b4a862b09a4005431192761892186c93b0c4d0c2649d8b46860311b431142c188da1942109c2130c450ae640a88f8856b130c476416582ca23ca157c19110b906ce4018acc836306cc0d842ab876623f20f6c8030601015e02b88f483b707b447c419b83b623ea07ac82301e901d603a88fc809f013c47940458f920112075c19b01d50a863e484ea8537179447f42979192179a147c2e50c71090e3e088fe80a323fc27e8243073e014213fc2fd014e174a069c0d311d9089e02888fe831b20a40c6418f844e063a127c24f1099010e02188f684a71ee4136825316f6251c13f89f480bf196402f406985aa01a2144c9f5128d017e02f894684ff2d2c3d8427196a212b432d426784261942132c8b90ca1098e5a884ad01cd094e0058b4b0cb1091654f85051559015e33685a680ab0cb402b805484431fe44d2421d811a138c11a821c843f023410e41f589320c420f8c63b11bd07be3e083a083db23342b641e791f20e4c55b41db89f2153a0e2cc5b11f218ec4cb4185917e207c36b81d5133620fa0bdcb1716321f8c44888f10daa080c479408b85220f84045414b91f62b3c0a5417590fa05ce46c88fe829b138c0a3c0510096109426c413b935a307c31940f991fa06dc25440f590d61baa06ec4250a3e0372075c4330fc90386170853e81bf228454740dd846602d206dc8fb11461daa06bc08d0a79034e3ac8544819f18c436140b587261682059c1ef04cd02c61a78c0b1001026611083e6812b216453a407589162b02018c1c30b8600e401840738f222262022c9390f8201144b9407191ea0fc456d4069833e0b0202fc7b113e901462698977078d013e0ca8856806712242488908805723c40ac809904c5000e01987c111f2000c15d83f710ee1944134800b00d2196460584ad16a2025403a88fb00060144021803311fa0aec15c842300e212b46998c5b11f221dc0348c0b1a12207c64b8adf18de0ad41558b5d16e601cc37d88f115e211cc1e0896f129620041a7805f08d600ac0278b170fc606fc2378021143d013e25785b7009e2c0a04acb5d16e6197a027c70d1066013c2e14073808600cc3e787d100e6014400487eb00862264477407387e20d9c4774071801210141e587eb113223ba034c65104d22d2c239405f9a6601440198c0b1a1201d447d8c970086143c6738cd715be31bc0048a730c52189c59e840507961fac44c88ee8067000c15d803300060aec15a8aa88067294447c402d805a00cc2f7405d8e220dea021c8f300060abc15d88fd0b1601a460f82af05560ad415c8adf00ba23cc47e849b11e2010c00182bb0e1a24e4004841300be0dc44b9406991f21f040fa405f857223cc47e849b055e23c42e282ab056a2b7c02e804310ee279415d80030e1a294449c87c118b611c46058c97084634243dc800b08e62d2c32c80750012104c63781ed07f206fc4b9833506c6071c619887309c60c32021c5c50732010c496809480bb23f415d82b5000601a403a88fb0006014415d82b912f20ad402e807100060aec03a88fb00a20ae44bc88f30eea1fe4039800305760ad403a88fb00a20ae44bc805d00be1dcc479849b055e0384075898911e20f8434b83dd0a5901ce09d817311dd01c647f8393156501a627288bf09a9017e03a88fb0006014415d82b500ba07c430686310796000c15d8a5080bb23e42f487710f7e07c402d4051856a0aec00183a100a10166359862680a31f0447888fd11da031400182b9056a0abc15d842300b223c447c82bb0006302c47e82b90846121c242888b1a122b7c2388c5b11da29f44778c97018a031c53480750012104c63782b50556017447888f90576000c60582b90846222c6848adf08e2316c534846d0ca209a4005847316961964578800911da23bc60f8a7d192e01d463782b5055613cc02883f711f1014602883c1031e055c58187510b6e1d5418e830c80bb249429c849706760e442a1897304de0f7c1d483ab14ae0b6c45f805080b323cc51f849b0d290146236865104d2002c2398b4b0cb22bc447888fb103e307c40686e106da1edc3e887e90f9e0a841b385e7068a1c5433e830c8007000c47f805111da031c062853711f901463dc800b000623fc47e8431086614e4533846d14fa23bc3028473169619643598b47040e0ad456f807511f62ae44a58321183e325c6848d350856143c6738cd718de0ae415582bb18162004478834f00b223ec02884b5167a053202ccc1314e6275c25a84d1048a0e1450e8c5880a3014447c402b99ae00aa028c8ff07261b6a023ca85007501161ee88f8807713f41c989d8805f2a14479400380060be4479849d11fa11843e7807511f600242098adf05720ad415582af00f200bc06380c511de14dc39f8045159623e401d8405031603741e588d90dfa15c44ec821f0c2900ee2158003093a23f401780c7018a14dc3e782f908c2011456588f905722b7c15782ab056a01e447888f300ea23ec004841310aa1f44368803b022a077c0668647106e01a429c803f156a) (q (ReplayFast.packedGroup 6 0x23bc2cf87c30d76082c06785d4891f1ef40d7c1af11ed113e4b586d6835f113c47f86e111f223ec01c871d00a61fe421a8713025a1ac40d788ef0f9223f424d829b052e22fc40f850911a223641e588f10c620e0425b88e50d1e1a5c24782050931113e22786e111f2061c47e4499941a2132227c8fd00721c74227851f0bf1113e47b844f000600e438e8434889f00e438e84350e4223c2220c13b18c50f6e58683da882308fc56f851487f31b8447f41e996a207a217ac3cd051227d417a43bb8ee6263a1d6c93f111213c4269438191fe1b840c582a086ff277c1d8403980721b7c36e8ad10bd623ba1b4c9e907450ca63b88a82850b119c4f44259949612ba12bcc13012907a64ef84988377277c50a4197968a0eb2099c2df08d628b424e410583ca119a077c9bb0c7902561c3844e809f1ffc1b4403991e21adc02980390fea013c3c8878f11fa065412b88fb119a1dc447785e106d21f0c3cc8a38809f00e447785eb0445011e099813106d100e60ba8197129200e40dd804700a61adc1b088fd04ae23ec47b849b06f20bf402781710f22201c14b88ef0e8a1cec2f587cb04161f643eb87db0c06219c3da81e8808f014c35b894906c223f447b849b06f203bc17e804f11f21a5c0ff804700a61adc4a4836111fa095c67388fb11ee126c1bc82fd009e325c0fd81ff11f2080c582800b11de29f41338b0d13de2bc419687b1145e277c04a850304b102565a88b591816196432f8c6f01de05c460f88f71a1223f447c8697129208040fd880708e2316c142810500960a641bf8d3314de0a841c282df0d1e119c2358a2d019619a463d8cf9191e335c04a42858f220f2c47b8361103e302c47e849b183e342462d865d12d611ec66b841100ba121c30e850f0ee61e4c14c8703106a30d45bd84bd1a6609ca023c8ff008e13f4207884d127e09dc1134259881e276212bc2fd078509362098053088106ee01c88070fda17ac477419791fa1adc17e8053049a23da01cc8fd00a61adc0cb82fd077623e402986b7007204a4142832907021a5c27288ff0ff20f2c3e787d1105e178c0dd82970c62232c4728773091e0ad451c879b0f32095c12c895a87770f0c47d438185fa23f412688f6865323e438e83290d2e0edc04788ef0bc20234154432991fa1adc17e8053049a23da14dc8ff103e0a6a142c28511fa126c47b428591f2138c38e86b705fa014c0cb838111f21a5c3fc83b707760a143478a77017e104c23a4285811e12fc15485e111dd065e0cb819110a5095647f829b0fa21a2a126c19507f1061e115840a807323f427988ff0e3a13dc3fc84eb025a23e417e851103fe1a5c46583b70ee6139412b824d04aa096401c82fd12f900e647d881f0796104455a883f13660a140ef888b000a0ca405188ef0d22070c01c81868a2313ac0cb86b705fa014c1fc88f689e713cc47e44f78ff2023c2ef85e111dd13ce47c871d09ee1a5c27184f3076d13de27581970d6e0bf402983f911ed13ce047808d078913ae429819109d623ec47e86b705fa014c1e144eb91fa13ac27987f911fe10ac42982fd0fa223dc57088ef112e17ac53844f389d6214c47e897703220bf445d80090bd623ba275c8fd10a60bf427586b700a6214c28f865d032223e417e88f707f21a5c46587f90ee625e43d144eb91fe207c3e888f715c223bc44b85eb15a1048e08f8123024e0612268cb7d00062dea261caf1060112ee1d58439960623cc53e88ed14ce18143108438896b2d442568a00895f1e141d344a5895a21c224ccb59083712b44aa439199d20e4420d8c7b08e2126224ecc7b093319ac6478095911e227404a4497967a101a0e2c1c511051246046877a80db01b44e74099962e2c6410d8099042d123647e849b09010d8e609836286d31c741b4400f801e1a7c0a8448b982a16320c4c9b5031107c63e287c1099907160f881c489130e544a9447586c21fb2239c2290a4502960528a9a88ab0c344ed87ad0af510e64ef8b19162e23bc53e8455087111be637872288db13e456a44678eaa23da231c44d074111461808af087572c0c1d5444f874e113660f8c268887028c1ca85f288830cd44b4443d836e00d221dc7f90fd910e65788308886f1f040ba856e885b21244c94301860227bc4d4890d0649106e62c88f919d2118a059c0b311e5105e4ed89b6882b139445f84d2881b25c410b89da880f2854256895487cf23bc53e86050c410f6e4f7877d04250f562cc841d0bc50f4e4ed877d06190f2634783e507d622221dec4f90fa90b4e1c9814c82c3000c16440f1903e23fc47b88fd07920f4c078872711e103c640f88ff045623c441183c901e21f0c26b40f191fa207c47f842b104623dc1e483d3077a03c207bc9f5016103c647f82230826144c27d88f70fe626940ba8279044e075c1a082d311de00dc3b08533146a03fc1d780c9126e03c40b38161122a292404880f706560bc402a43d386c2088c3de841311e20d0451a88270b850f2640f88ff11f20e4c1e443cd863a1ec21e4c81f11fa23e40a688fe81c723fc28f80e2878f23d4337898c829b13ec115814c82bb053c0ae8960877f1dc43f987aa876722741d943bd91fa124c47b43b390b2220c34243b196a212b41d6cb5914dd084e10989ef1352243451743ab84ce2c344d48af1145d0ea61848af080bf) (ReplayFast.packedGroup 6 0x128c026889a801f23fc2128017001e09040ad8a07034d027647f8041007223dc3b888fd084a13e424a88f1032a0d041c788c501e221b4361898f02b6222c217891d09fe07ec23d87c5146a204c02dc5c3006d010647f88fd0082061c47c404f890e0842023c04700b5010647b804f11f623f44788195093601041b0878f0f2225ac3e183288083013c47e849b0fe623bc3b888cd11f623c40ca809d01fe1dc447d88cd11e223bc027809d085620fc47e88ff08661f1423d849b09fa302c2878cd719ce065469a803916f625442e187c31a12089c3df80a3146a307c256884d0aa20dc41d78a27008103fe215840312d6088c24e8a5d0f861efc406832902be04ac39d84c4813b23fc3e288fd09fa13344a8848c80831fcc020853118b22bc4402831511e209b425b831d03f61a3c412832f07e6054c0c98a7d14d20c22027c8fb11fa23c40ca88ff12ee23dc24d804f06c21e3c3c88a8b0f860ca2027c8fd11fe23ec47788f709fa126c289851912ee23c40ca847b0f8a1efc027822d12ca089c04e81d7078e03fc3b888cd11161bc430640ff88fa03fc1ae8168809f23fc47e88ef0fe61efc3e18223101a1f1424e88f708f623ec27e849b035e144c28c89770ee223c40ca869915b6107c027827903ae07fc466888b14be183409586f50bed07fe23e835d12a2089c04e80ff02d3058c24c815081ff219427e849b032a255c0e381ff01fe0cd405b83e501da032451a8a490be205a417881f6846f323c11b83b283eb140c0fa403991ee23b401c88f104e634cc14086e10e3a10d417e8a3711fa065447d84950b8a2dec53382c115e20c0418e8203160a0c944ef820713ea16041298cd718de307c05888ef14fa181416c80b916a2224452585050b120a8460a8781192e119c2318d0907210a0601c88ff11ee09ce47e88fb084a0e3a01cc03911ed054e6378c9704e500e6476803912b21b7438e8153007223b44ac822d146e23f447f84fd0dbe21f411384e50ff223c40ca871d05d60a0447783d900e60b640aa86d104161aec3b488e5158620fc377854b078a00142b489f685031b7c4768281056a034c52988e482a723e42d185d4807323f424d88ed0e3a23c40ca815311fe1b8421a892105fa00e447c85c5005e0e640c588d913b20a844268413038e23bc05380050b9e17f42ff818482a723c447e819511da1c7427e886511de0b640aa86bb02a60e4c17584bf0d4e061401785b2897f061c47e415391da23e42d1804f0ba905460e1853702a6054224ec8090fde1fb2247ccd718de227442c8685110608dc4f4858d0b1229f2237cc6f08dd07fe0ff848e89330dbc51a409d813a01bc380448f8792159223dc4130445116622c8aa488df1a2417a8c7a889b31bc338866918f611c462c825685eb11341d142eb813a0f8442641898b12062209acb59061204d44ef42958dc22a3212acb67052a2d920d8c0230042119a096c11d023e14c2093c125024e14c2059c0190036119a02dc8f100b623fc699805311ee23bc47e849b08de02cc24d88ff0dc2062c45f816f06820a843e787d108f60bdc29d8adb025a219412a83cb0d1610b451d40b38f9e1f4418786e103160a840ba88ed11de1f2462d88f9181634241018c9705820c5458284b7161a1a5c34782eb109a081418e83cd0166196432f81b116f627d45788385064a11ac0f4825705e911ee029816f09420c6449486b505b911be3e088fe875b23fc3e088f8861f1ad42b882dc80b708ac02d42f599ae31bc2388a1885d72a5c18042d7981628a42c683a2852f11bc44140b384ea09dc05941af8fee0a5a0aec3930732213205ec89d1a6a1c6a036c08900da02741f089e3017904d63bc832e8263000c28a405b91fa06bc02d88f7093617ec3b887f30261016e0d7815d19ce23ec47b8c1f00b61ef40d7405b80b61f0409a405b8f8234d462c84fd18de23b447885fb093a2dec578830109361fcc3b888cd0a1e0b0464b81ef085610cc41f82d700821f143df884d014614dc2e181d712d6016a16bc50d19ae14c46848c0b05e904d647b88ef11e2014c16b84050ae209e2098c13502621e843d4896a835f23c447781af032a23b402988f7093a0bac219830f0dc212f40f386b10c310c3e0c388f885d70fdc47c41e791ee126c27e88f90726065425b886503f61a5c0f3884d013a028c34785c3017d0b5e17984df09360e4c0ca84b710ca07ec01d8409081e0eb20d8c0090a2906be3e4818711f105f627884d882bf1afc14b841e82bb23f40ae842507ed057621b88f8825f222c4b641298eca1b02023c129008e23f4212812f045a07ba097c047025223f401c871d036225b444587c10ee22334521860d0c62061c175412991f20e4c02384f9007223f42128a550e3a037421a40cf984e0da2027c823019d011e0d78039008e23f4530871d0b8e17e409686dd04f1011e47b88fd091e23bc0d788f1093617ec3ff804711f6014c3b888cd02ba290c0eb812f0252226423d84230f82013c43284b706ba10ac47f85fd03f620fc27e869f0a6e07540ba80a3000a1774380415d835e057436e827882bb24843e088f7035e23f42fd88f10932127446687710ffe011c2d188fb00721c742e686b105ae0c3c33a867302fa057c06786f7030e057435d449d85ee0b54001823f059112660d787ff0126011c2d188fb0e3a))) (q (ReplayFast.packedGroup 6 0x1ef40a688f88063339c018802f893606540fd84b700a61f72007c0cb0a1e005c47887c911fe01745bd88f7093621940ca8a7d04ce080c5828b0d13de0c743de8c5b11f21f2c69a8c97074a307c0078ce7005e1e441058d0919ae2bc41298c0b145e277c10389f501620b7c2358039036228b42248c6313d2309c0f48c1280732dec1338b0d13de0c7451789df040e27d416f8cd70a1e071c0f08039145a112463189e9184e07a46094039986a04b43ca8793007100be00b89a50442003c67388f111ee065424d83a50196143c3e488ff00ba2c1410187bd02ea34d464b8d0916f629f45788a2f0061003e06588f7093623c40ca801711de1ef447c81750f9223fc40580f1084a1e2c1e1820103fa0134017801711e206543e488ff09f605bc06580f111ee126c1d288650f7a23e40ba87fb001e126c0ca8079038e01940b2835d0832022425c8850805f269423a865d15161464041802f0d3e003c0d384db0ec5020e21280f109360cf444f8a7f0ee60272007c8ff084a126c47c833714fe21b447480c3001e020c44f89228063316c0058267161a27bc18e865918160fd44ef820713ea0e142358a6911f22d440f48257182600c46318a290b1204e404684e311cd032e00b87c911fe23dc47d816f01bd01e624d8195005d017628f84108063335c224402f86320594026869e805b0a14631401791fa00b40178425124223e400b88f100ba03cc213842900f600c447b405d91de23b4478801711fa00b4017842511fe1b843e8871d0f9e0d9c215892111f2236445f8507084e10a447b81ad05ee05bc4918a4d151100be065802f0f8223e2017c8f7002e302c47880031a121c8400b88fd00ba325c09788fb0702126c065802d0dc2248447787cf0fa205d40c5850f19ae0bdc47882d518b634cc1018ce7035a0adc2328079055e0cd41ee820507a200bc1878ac880bb04bc47788ed11f6032c016842b0ff2055416c805d117e0a6c0d786bb110212ac3e887cf11ca034c3188974825f005c09788fd0196012c00b872111e104be00188f6819723c447f8017005a23f44bb88f711fe0bdc0d68003117501b6445847e805b00b41c788f680831f0447c402d808223bc47888f7002e23f401681ad00da08f411d834680db005c47e802d035a04c44bc82d906f5010647f802d002e0d5c11f839303de23e201cc6bb131d00b6016838f11ed00b600b88fd11e2080c016851f11fe236414d85091242316c47c850f192e34cc28b851d056e0ac466b81ad11ee126c0368d09181600e42e283a5005e071c4ec8ce7081205bc22c88c4807323f400b851f11fe23bc3e787d10dc20d9c20287150072135c24e403991fa005c28f88ff0dc2248447c802d00f6236414d88d1103e06bc45f82bb07aa057c52788e50ee6056c2a186bd006100be60f8af1100a23c42388c6f160a0e94136815108ce0f3453e865f145e2b641bf8132805b23f400b851f11fe1f3c3e888d905361424370892111f20ac415681ad11da1c743fc88f111ee126c47782eb0e16017416c8367030a222c1d280050059005e02088fd002e00bc370803911de032c0b78495084a066c47b40cb875a1f443e78adb11ee236445f88f1032a05bc282849506820e3c46982eb04de112c215845d11ca056c31883cb03ae036c051884d07160f3c34b8399081e247422b8487019500b647881c70d1e00b425b404586720112065c19505e222243c540958e960a1200bc8f71816010437088ef002e148420283ca802f342460f8b7b15e2201418a80410dc223bc261831d0cb20fd447e8039005e1a6447887c111f2207c45f817519ae29f42388c5b035e025464b820318de2c1451789df040e27d41c2846b0cd2223c0a98495032a234c1a08505084a04bc254804f14fe005c4a8886d0c5a032a0a9cd3305360db446881e90cfa304c12b8c2718f627a411b409591ee00bc02088fd00960a6c3e887cf1a1206bc5bd8af1100a1b8447784c3063a1ec44fa8adb160a1a64144824311f211c442488d111b2316c5a8881f06da34cc64b88f1032a080c45f816f0a0a31bc1a0867d14fa335c4728a2f0c6e18c40f484d7069e1274235841d0cd22204447829314620254370871d09662b445268760812b29a42c48c15012a31ec6478c0b091d05460058270808f1b442d3402f99ae010447d88ef0dc21a643e088f908e2316c0d7850f103e2dec6058af1100a0c54261831d0cb20fd46738c6f183e325c01788f111ee23f424d8c1f008222fc37088fb007223bc34c87c111f205d412284c3032a080c5788ce716f6012c023804f14fa1f443e78adb160a234c684801702ba054405183610cba22bc25e8537009a079a0a8c8f908e231bc62d8c0b100a0c5418e865907ea28bc4ef820713ea0e14235866905be325c45f86e1103e05d412282eb19ae143c23389d902ba28b420986cb08761fb43a28a690d7e2d440f488e5182618dc613832f13d20622017cd3305360db41e688d10cfa27d433182df08d628b43348c7b111e323c33f889d10b233c46808d090efd005e24d819502c600bc0fd81f3009a054c05182750a6e054400b834682a70bac42682c300ea0dbc1b983ce8257071c19c835481ff33e467d874d08be0cba04ec86d131d010647e88ff0082027447c83930299032e27c839305d61094462815d038e028c06580c30b86) (q (ReplayFast.packedGroup 6 0x23cc47780730fa201c2041c8ed0f9e23bc03987d100e1012627e82cf078223bc47b80030e42020c4798117011200ec50e815d08260014159402b91da23bc3028a7d14ce2d1413980c2804f2df453382c1167a09a457887b113ea302c47888fd14fa23b447786050052009c62c825711f21dc419e83f5070a304c1c3846300f223d40cf8d09059e325c297809f04aa1d3401589711452318c024842503f217a466b88f7068625e467480f10301027e6058c5904ae304c47c8c5911fa165417e8b7d19ae10dc64b8d0911f6339c2878343192e16ec1b68c1f05020d72024cc13070e34241ae85bb089a11bc44e8240805727ec39b80e8804f009c27182f280532cf4184402791e2037447d88fd0aaa165447a819f059e207c1fb802b10d61f2404f81e50866130447b84e302b6235c12e80850b8614dc01480270396074c2308379009209ac0ae409f914e2392015c3f711e223d447e88ef11da23dc66b8c0b16fa299c1608b3d04d22bc43d889f5183e0b7c64b80dd11f6143c673833d07ea0e143028a7d00f218fc2aa859505fa067c68482cf0056056452c8a630f9231bc2388669111e19fc25689551826309c4f4846f113a066468086650496336c14b89b512e20c3c4fd402b8866132426088ef11da23dc3fc84e311ae0974439808f010a00ac2e1853708c200a401381d3013e1f241bc8049038e057400282050bb10db6477880b0b61037647e80dd11e907e647e842503f109061a48cd704810d76684866b144a22741ae4281984e0a021aec34919ae0902125c8fb19ce143c125435780320084362894513650b2e16588f486ab0bdc11286d2854702cc151888c86a71414362434b859e06440e94291868213e4229410584b20412145c505044a0bdc0b782910515082e4da8296807f2d44105402b90e623b4015803f13621d721a3cb3d13d228a40d8821709690d0e6378c0b183e23dc05e8c83190a1d2c12a87e705d2255411b42ff983e0d2c3a7890683eb31dc05989cc83e707d417f8c5908e207ca05dc0bb06ed0cf61348162866f01cc1e540918122071a18bc259062e28b2082cc130e5e309c44e89e9128204120a7c8ed0a9607540a7854480b3304c60f8c2700b10c5659e8a2913d206c40938336854b28b425781b101660a944aa431394ce0c4c476429d960623cc4788af1064a0c52105ca6711da23bc53e829c820b19ac443888f0415016659e8a6711da27a4483812700b215f43d68104866f216c25a433594ce0f9c476432995262a443d6861305d10c8e59e874b07da095420643198f06118a18bcb3d036202cc09382a510b6105a120c8fb19ce090218acaf102490c4e4778a7d0c0a0162156cc6f08de318c44e8c77032606643a683070a1a0534443827d19b60ab2188c38d036202cc188420b99b6082a188c1830ac1049653388ed024a276a14ec60505390c3e2568b51167a299c47684b512e2049639b830d08aa04942be40338a6a00cc23f420b834e079e0f3820a8613106c5788078860f0694341850f19d107f666d81a703fa143c0d2830683fb23ec67480dd0d0633b40af8d0303f90aa62fe82a8860f057c68081fd83fa09f2161c7cf11fd0aee19687b0856f33b413e8d0303f907fe637847103fd0ad60a9827c841b304c226846f040107fe334820c812b0b7c63784af18261134613888f03fe066444e872f012a11ba09ec13d06a5094e0d28cdb029a069c1294285801e0a1447e42b1833234042c3866b110e223c66d81e719da1082157c0b3080202f20f6c1ed046d085610a8300855b33b40998d030b0d0a1647a823f127909060cc850f04810a0629889cc846f292c609844d184e223c4f4867f08de08da077c88712e21a0c077864884e3161c66e81a71a01090633f8240841b223c106420b82be082a10ac77d0429064e0c48c77111e064c138427598ee04b44e6427384261df401c42718cfe22744e040bd8cd21cbc44780bc848305346808241062507fe34181fe844308842c34237829a227411b831284a7340413e82418b0e04ca11bc86f02650836397820c84433404108ccdb0335083633f889d02be0664105c27d1a0207f2100c88f113a19fc0cc81ff82be340418981fd8b0e054a0fac317191a0d0a0f9cc8b0645079e45b8680834f22dc67941a590b21a020cdc85919e5064e63e8c90831331ec338418798f632420b4c3150cb5059632b865a82c70c5432c400b801619620afcd330c950556699864e82a734cc30f414d9a6a192a099cd350c3d04ae09588fa826314242164047808e23d2097c30703e903ce18c88f281d7124447c404f8a26013a065c18711fd030e25d88ee813b10e4477408986be10f2041c229088501f63d288fc80f301741884065846a03aa02ec3010611014e03e81c2807306944f7403190ce0832017c46b0cd5003e47e800f11e2005c47787c911fe1f1c3e5805d144d003e47e88f714fa099c4788203160a2c344f7831d002e1ef462d88f90f961f2469a88ff192e01744328b7b0196143c00782fd1a122bc41298c0b145e277c10389f5070a11ac01887910416307c66b82df005e23e40ba814c805f339c0178039036228b42248c6313d2309c0f48c128063005c3de88f10f9223fc02e800f05fa23dc5bd8a7d04062c145788a2f1a12032c28781751a6a325c11089a50062005c3e488ff02ea) (ReplayFast.packedGroup 6 0x3a4227409d91de23f42498505068223b41e780a3013a124c1af85c3114605b44bc845310da18b204ec96b08ee1c2400f809e812b23b401388f511e223fc02088ef05b22d4460f88fd092614141a08c97033e34243fc88bf19ae2df460582c119d202f4209840f081210ec1b080e900ea01f44b587a7090e04a414c844b02d205bc0b383f508a2027415d8b5913ea08641c282df18260c64613820d012a27a462d83e90a6102f647788fd092614141a088f5033e23b41e780a3017211dc00f85db057e09ec385844b12d604a205cc50506be170c0b680da8157009c05587c911fd02ae47b88f1004e23fc06888fb024623d447980bd05ee0be40558a590a1e339c0208cd70406342464b8b7d18160b044798b05042a0c740b183f5057627d41c2833503d2307c60982df08c602e2068c8f5004e23fc06a80d111ed035647a88f305ee02f415e82c511ee23c447988f5017a0bdc0b781f701e60d0428281c111fa108c03e817706e624aa068c8f111da23cc05e88ef05b20bdc3ab83410a0a05bc02088bf149a23f406780d108ca222c4c2881f01d21c22068c5051482228c0ba8a88819f24e43b0843a817b064447840b9819e07fa041c88701aa020a04fc2bf00b7016c476409385ee25f2038c7690e49016e2ce82a880b32a744f44027804e23da021c4db09da051a019c54b01a5009e02c8033004e010c04988ed00b623cc3de801680b71efc17740598066009c02187bd012623f428f801711e610dc47d840504f1010e01987c100661ef447a80430a3e23f2021c03311da23f421b88fb0a1e339c64b8a6705822df457883010512302c1e689f5070a335c6848b5109fa23bc53e860507522d641fd8c5908d6010a019c8fd017a012c47688f9004e22fc0688a3711e2067c06f87470f92016c40f88ef05b200cc3c880e90d76239431883ca806702f447688f911fa012c01380d1146e23c406f819f0f921fe43a3805b11de307c16c860514fa342402c881f072623b44788a37033e012c3a387f9092610943a9834100da027c47784df04de01c438582e3058a0bec019405999ce143c66b84fd07260bac2388c6f16fa325c62d8c0b14ce0b043f688ab040a2bc410b830100ba0c7410381630cbe27d41c2846b00b2207c47888bf0f661a3c171870b030a1b5c35d876d0342222c47285b91039016658180b91826095c613872f113a0ac463b8c6316a20162074c8ed0ff21f442fe84d701a618c43cc87971185016e1c988fb084a1d4c1a0809f00b6137c137840f0065037e06888ef01bb1b84476871d0f9e1f441b340d191e6012c47687f901a223cc3e4801681a323d43d982e30f920e4c27e88ef05d60b6438580c3030a001456e8562818723ec0b780de80b713f417588fb01be124c1a0816702da04ac51a805a817b23f406588f8816b060c1668908813f136c0be407191da1fe427e8711082a1c2202cca6711da27a451483290b11009e47b88ef14ce0b0459e833d1816009c47e851f16f60fd4134826313ea0e1402580bd081631642358c6f013e12b45a888ed192e34244788605183e0b7c02c802711fa147c5bd809f11da181402580bd081631645a888f1016901664798b0308a22d145788b59064a25541528c13089a309c18a846f18c6227463b834914fa0164674850f19ae0694038814d190632143a5827d0fce15ec1748133048e07cc13840bd8f7a027e01388fd0096032c47c405985822cf413487b113ea095c6098387183e0a7402c8cd7013d02d653382c1167a0cf460583f504d22bc418087b113ea0e142358c6f183e0b7c5a28b59054a06241018c971a1223b453e863f061a101c66b82ff1826223c2378c63113a31dc04f8ce90a1e0694038814d190632143a5832304fa1f9c17489b502660a5c110409f98de318c63b846f113a062444782ad0326066408e812d13461d2c1f780ee810718ec4cc40718cd6221c447825280932dec26887208087302c60f82df054a0d0a004c00912b900fe5bd82fe804f009c47888fd084a00fc068856f073e068c47b89bd055500fe47e84250f8202d447c402798160b0459e833d04d223f4684803f004e2dec1fa84ad16a2098c4fa8385009201c40658c5908d6010c4aa8b59168a0c0457840718f7a012601f88fd081623e2021ccd718de23ec2878ce7192e302c12b88f7017a320c642874b0fce0ba460f8236804f23f401388f1059e010c47e88f1059e009c024895d000623da024c8fd007e01240658c5911f212b466b8c6f1a1223ec2878ce711da325c6058a6705822cf419e826916061ec432f88ef14fa1814578807914de0e142358c1f00e204b43a181ec80e301c455887371816325c041404391e6010c4ae408385820cf413487b10cbe29bc1c2846b0a1a02f412b89b716a20c4a038cc5911f231bc11b8257055d0126024803f081623f2024c7bd11f100fe01388fd11f623c4476852f007e079402487c9072613f404188f710ca27642098811114e03d41e5404991de23dc001872111e6063403983ca807f009c68488fd11f6143c67388ed192e23c460582c1167a0cf413484ad0f9231bc1c9847109fa335c0248b7b07ea01c41018083160a08545a287b113ea0e1447b8c1f05d60b7c19a849718260c6461384b5068e0b5c237889d056231dc6328af1007d01c647688f1004e23f43e480490f9e)))) (q (q (ReplayFast.packedGroup 6 0xa4479802711ea0894003402b98de11c43974027804e005a014c02911fe08ac003402991ee1f0447688ef0c0a29f453382c1167a0cf41348007181623c4578802b0c7e01e4103865f1a1208945bd802913ea307c1c28c970456302c6098045184e23e4238803116a20c5401f40318f8223f402288f908e231bc62d8c0b05822cf419e826911e62c1410a87b10cbe01645bd89f5070a11ac3348b45000e126c35688f115e2080c19284971826095c3978c97006208d411c84c70996249202cc225000d00c66848203096a288c4718030808b001c11587c911fd001e00388fc807f0b7c6378c5b08d60c5c226872f11c600c644e834919ae00c2013c7c911fd007e2828493068200dc4ec4007807e23b400388ef14fa23c401388ff1816299c1608b51008a037459e8c1f095a09a419e802b15e2039c5ac83b10c7e049432f838505be26dc18c852f004e23fc00388ed007e037425689b71816304c60f82df0e7e23c403987cf07e2151c47b8c9718de11c4295801f0a1e090c6848c5b066e063466b8a590209007e60f8c2711ee325c47d8341003e335c23389e905ea27f46848058808b1f2447f403f9816299c16088f3160a085418e81630576197c5a88027000e23b447f804500b6316c47c850f192e23bc53e833511e218143e48203075231bc00b83b116b211c459e8385095a0f4c23589b70cd2304c12b872f113a0d2401f8ce70cfe2bc46738b51004e302c53383051446238c5018d0102aa09f40a9858f0496335c66d403f804e23fc00387c918de011402d88f908e2316c60588f3002e12b44db82570e5e19a464b889d069223dc2878341003e335c684803e80b71f0447f403f88e212b44db8c1f18b6095c397889d020a00c423388e3078200fa022c8f3000e009c02288ff0f92005a02ccc6f11f211c43978669113a0d2467488fb03fe00c467c8cfb0e9a0164471404591ee23ec4788c0b14ce0b044798b05042a0c740b18b3d0f62197c5a283b1070a2d445ac84ad02de23b4013886511de29f419a860507a626dc609838708c6011401387c911fd01161a989f31596316c12b88f9004e325c66b8ce91a1207fa018ccdb034e079c183850f02be33a415b4007800e23c200fc3e1072e250a003c8f7004e23fc3e480070062143c6058a6714fa23b44778605167a007c4798b7d16060cd41848c13058209a43d889f5004e307c16f8c27062a11bc19e83f5070a118c2268c97113a0d2466b81a519ae143c6378c971a12057c13e81530b0e34040cd8cdb0aee238a018cc0b14ce29f447688ef0c0a001c59e801f11e62df458183350612304c16082690f6227d40138c1f05be309c18a846f067a0fd41c28463089a325c44e834919d223f466b84ad16a20c4c4b882f511ea0b3c022852b1a1200c40ff40458a5e23fa018c1fd0e9a00c200fc027000e007c47d850f19ce342464b8b7d1816299c1608b3d067a0fd413488ed11de29f40158605040e307c4fa82df070a2d442568b5912aa304c18c844d19ae223c33f815f04fa054c2c38d010332227423782ff061a2bc200fcd0911fa126c6378c9711ea067c0038b7d18160b0459e833d07ea09a401388ff0056081c60f89f505be0e1400f850f16a20d5425682f702de0a2c5ac846703a2335c4aa8a63135e04143e08c5a803f0d0447e849b11ea067c167809306aa0bdc0b7838f0f121ebc282828d03a20b1c28b851d0896159c1818409003d0106059812d112100e60d880b3111a0a8c27388d704be05641074033868200da018ca590415009602e8b58800f009c47f87c911da009c47f8007085620a440f88fd004a1e441e5402591f6141447b83410ece23bc249843b12720a8420987df0256028c05c8036800f016c055802711de23d447f88fd192e147428b88ed11e2067c020847118de22fc66b8b7d1816299c160860505b21f3c47b8c1f000e1e4407486e5124234243d3818b18b60a841e582e90af618c447286bb0c1623ec1a0849314fa112c01c816f02ce0f341448b0315b227d419a846b0129001e60f88ed0ff223fc64b804119ae302c16087c118b600cc47f88ed0f82316c21d880d08261fe40208939183e23dc16c8605192e23f42388c6f19ae302c53382c10a0a0d0402282a1019e29f410b83df07c600e41e6828913ea0e1423580250246143c0388d0915e2221431f81e9020a30d409380070f36053c018403391f6339c091850f00e234245788301079a0a244fa838505be11ac0ff8a2d186a049c3cd8032812b07a40824031919e00c2012c5050fbe028c47b84930682104c05c8655006e27640b387670896036c232809b014200942f6405b91ee23b4478802711fe010447a88fd033e016c215881f11f60d04282849311de1a1c23b892506c20e5405187df0875016e477802711fe025447d8c9711da23c447a88fd033e34243fc8b7d18160b0460f845105760a244fa838505be01c444588851102266c04e859d01d2016c2fe843b0e5a1d7440688090cf5027e0a2836a813b23ec28788ff0246339c020847118de335c2988a630cd208043978a2d0f82316a038c2d9117e23b4384807101d210ea038c809101a0b6409188ed0ff222fc14987090a96016c3e880d30e5a1ccc2ad841f11ca01c44c7409591da23c447a88fd033e009c47f8041117e124c47782d9012a0274209843b06c2) (q (ReplayFast.packedGroup 6 0x101447783c7079501ce47c82d311f501a64e88c0b00e501664a681c8808300ac020404f81060352020c74f18de0102021cc0b01390106012811f004d00d61cf808080530f9404c402798de316447c872f030e07d4200401f8172033c2878ce90e91005e00f88f90f8223f447f8027003e005c479851f047e00a41b088f7157a135c0ef840511f62afc07c861a805323fc11f851f004e007c47c87f3002e23cc0d78abd119a1dc447b800311e20b540cf82c911de0bf43de822302ea1efc0f784fd086e2034368842b086210cc47d883f149e101413c81d70ae2231c4af835b0146023c426850b03b5009e00f88f9004e1f0447f4027803e23e43e088fd0a3e13f403488f0804b316412b874f18b223e4397818704ea143200fc01f0f92032c47e401f803e005c47e8025004e23c416a819f11de23cc47f881f080a0f2c337879111e21f4414d88d1058606bc45f873f0ae21bfc24e829506b600f420e841f0b7a26740e9402791de335c0138c0b002e2c0c00f802502a22df41fa8a7d01ce0eac3d889f5070a23cc5788a2f0486316c5a888ff103e22fc2878471192e1424282818b013e339c3718091079608640f4810f0d9e29a437986ed0ff217f4504402791ee05d401381d70226045400b88f3181601ec00f850f004a23fc40f8b7d11e229f41d58b0315e228bc07387b113ea05441fa8385044a335c64b84710486316c6378aab111e048c47e819f16a222fc175803504ae02440158ce7113a0d0424988a3034a028413e8153017208444438c77013a00a4434886d146224540b685c3038611f444f83330ee6085c5218ac68053228c24988e502b606ac2e18029038500d65a8821903d2043c10b8a69040a2b42013c0250486316c0ba82eb1816005c581801f004a05445be83f514fa039c1d587b113ea0e144798af1145e23c466b88ff103e22fc2878471192e00d408c86310dc6286c01388e5158a02440f48b190af6085c34d869d040a052201ac3cb11fd00a644f8a8b0775009647b801f002e23cc0148405004a23f447888ef0246013c0cf82d50726147c0bc823f09fa105403d800305920bec17683cb11e61cfc1c981d70f222264337875f0ae214dc1ad803d024203f42c8860701e500a647e802511e2067c28f83b507ed009606588fc803f23dc6058017160623ec53e83ab01d2039c47887b10cbe2bc451788fd00f60164021819f01c622fc24983410a0a325c479801f022a046408d81df0c6220a43718027124223940ba8c5b054204340128427114614e401a813102e2059c16e839907a209dc13d878c804b20a460f88fb11fa124c1a08ce901b212043b3891308b6147428b8ad90cda00c45be837f03d2010200fcc1f1816005c58188fb14fa0eac07480e711e21ec432f8b5115e228bc47e807b00b2010c4778cd70926038c2828ce908e231bc64b87c111b21f4415083cb18b6043426b81d701b6228c0b3816d09021fc400f846715b2070c28e8517090a104c5558331053210ec09c821714d200941bf8028808331bc16f84710e9e025466b8091008203d2021c19f047e0e4c212851f01a6010c0868483090a02d429a40e391fe10940714025804a2bc2014c2df01ea28b43a7802b136e2274014817b01fe0c7a087c10f0e6e271a034c8ff047e23f403480c5018e05d4463410d868209ba079c27f049d039647f84e30466133a06cc8fb0926169206acc6f08e2272a05ec89d0053223c05e4017850a23fc00b87c111f1005e47e8017001e23c416a802905ee06b41cd80c7029500a60628028812331bc555825701e5005e14288ff002e1f0462d401791ee325c086847118de143c14288ff0246335c53e826701aa003c5be8c0b07ea0bdc47e81ad11e20b545788213063a1ec44fa83851556223c00b828511fe207c45f88fd035a339c0b78091047610a42fa89a11189024667388fd093601ec14288ff117e06b400785c301220a7c0ba8ac511ca18c41e581d70e7a228c088409180f6170c0d682f7007e05bc3c6859b018e14e44518489064e02444624017817a22740158225001e2df453e826715e2084c18e87b113ea095c10188ef11fa1e3400b8a91065e036408e4017802e29a40728c1f05be28b452c811d83f6260c0e94111951626fc3b98840821f29f4109813511dd043614287c911fd0416167819f02c2165205ec199034a02f207ac47118de0da4015889d0692273407a40f3911e19fc01580a1113a03cc13e40f598ee221c07a40bd817202f415a40f594061a0c050827d02a6033c66b874881e703bc0a940df98de0b7c516809b111e19fc055827d026602e40cc889d0e5e061c3a583ed18ee085c06f89cc816b0434088810f1036000c05a40ef833202e2005c345001503a6196800a81cf034419640df8e9e03760dd841a81ab2d442568168813b122c220407980f2246c04e40d3893e034a00bc30b16a211440f481b316fa005c58140d385f6146a068c3ab04ce0f6a067cd03152902f668081548173340454a40ab9a120532050cd0902bd02761d08188813711ac0c44095874219a203cc3a10cd501ce09d83a280e304ec632405d93d2319202dc95b000d016605c88fa808b0d2c478403f82de12840e84031962e2c6410d856a805308f43c4402791fe22fc345836a800f009c1158006804f23b4014802711fe28dc1128006804f) (ReplayFast.packedGroup 6 0x1d3c02089cd145e227425a89b5038a007e1088307003e0282084c8fd015223bc28f84e511f21efc3e1817f008d04164028af082070e241c6846705e212c2080c36900f103fe07a874e813708ac27e8356805f026c48d802e8007000c47b40fd99ae03ee44e831b0157339c47d8cd70a1e02aa07cc22b074e0da462c81b101662872027cc77009d03de62d88f908e200ba07acb51094903be5a8800513b612b44db40eb82860322072c4130fd900de47b84a1006d038e17e8286819325544db8b7b000a276a05dc0c901750306292807b05b502ae33f80ef0141004e1c48310801b004c00688f48143030405580a0805300a4478405791ea015c47f405391ea014c47f40df8f8223fa06cc4fd048a23fa00ac01514a1034e00b898c819f005c42f40cd802e0f02065c7b100be03da060c0c104f90316479800f167a0d1200bc017000d03060a98015026502f63e088fe815f005405e40ad802a037a055c015015502a600a80ca814b1f2447f4051802a014204fc015044d024600a856e811f00541244089802a21ea043c01511b502163e488fe80ff005426a407d8f8223fa03ac015028101ce3e788fe80df1f4447f40638f8223fa025c81f11fd005600a88fc80770294229401591ee001c47880610f8223e404684e3002a08ac1708865043a14ac50e803b06c20d7c1a688e708ea2694031403b80c208ac3e088f9011a138c12f828d05c2005443280d70a56012c14788f3032a1f2401d807501a5018e209803a802b018c00a88f50cde19b41e5406391de005445885a6802b001c00a804b07ee1f0447c4015802a06d40db84310f82132429b853911f20214239401585a20184119804b0f9213f400a803500c610cc3e085370a7223e447b88c101120d64515826b02b9018e02583f70f8223e201ac0c50069005602580150022045c3e088f880c301cc00340578dce015a019c8f7092600ca029c73f020224ca014c2e1032a15042bc4009844a147409784130011009e4788409081e2224067400b8056009a002c8fd11ee08940028a610f821ef40ba88ff09fa23fc4dc88f1020a089c2708b19162e05ac478821b01a61de43f182fb0aca00a40c14005800e089403180050f9223fa002c8fd11e223e410d8b19162e05ac03e84e700de00142818762800b01bc284807d09ca036447988f1033e1f8c47c87790732018c47f8061103e05d404682cf07721dcc005800510d2027c36682171076111c21f84451116056c2fa819d00a602b43f8400b80de03644798063002e05ec66b87370e8607540f0850516a2339c005406f91f201f427384e501b223cc478808f0fc61de41cc806311fe018400b881f02ea0234167821b16322c5c0b5807f11f21f8c3bc839902ea021c478807d11f2139c047817504362c6458b816b00de034c47b40879196149447c80d911e61f8c3bc839900c6005c0bd8cd702ea2c6458b816b004203d46738b51001501fe46b815b00fe139c478808f04362c6458b816b07fa1d8c28e8183020a23da03fc3b90ee620ec434885b016e034c47b407d91e223e404787e30ef20e640318175011a005c03082cf16322c5c0b5809104c20edc12e82b907fa1fec0ad81bf00fa1474488407d81b223cc478819f00fa067c47f81d70022164c06683ca80fb01f406c88f311e2023c47f8b19162e05ac06687d109ae1fb4209806f0152041447b407d93ce02b4057847880df02dc037821680c705d447c808d002e018406c88f311e20b3c10d8b19162e05ac119821d09c60d94060815b03720ffc1fe88fd0a3e13bc26984d9076a033403181d70795018e218895e80c305d4072800702f6335c06c88f300c6005c674806111f21f8c3bc8399011a038c5a8800b98162cf41a287b1095a23c447c890d167a002c32f8c5b15e21de453e80d1145e050c60f8ad914de0b7c64b807e80c3001c4788017162e01840de808680c323ec47e88f1104e23c447d800701ca018c47e88f9011a1f8c3bc8399076e139c04782cf16322c5c0b580610a720cfc4a140618fc61de41cc821b0206018430b80d311ed018e47e88f9000e1f8c3bc80e50732005c47d817500fa23e447d80e511e2001c3f187790732086c58c8b1702d6018c07a821680fb01f447c808d11e20b3c10d8b19162e05ac28e885f0ec501f603e80eb068223da03ec8f911e2067c04682cf04362c6458b816b0ec6139c048826104b608c40df807d0b8623da07ac33911f20ff41ff891101d714041eb840f11ed018e15380630ec6185c20788f681cb1f2407288f9072623fa072c8fb11f21f2447f80e50a3e23f2060c8f909c6023407583b7018221fc10b40f38f9223fa071c8f909c60e4c1db40d9840623c2069c40910c5014e29c848900a5033e29a891c801b003400a89e6817b04f447d400985a2002439540b589ba13c43e084d2815302a407d8109121101fe18b807e813312b45a88b3d04ce09a4131809880ff31bc0158471155602f203bc07f00ee096a007c00f000d00de1be803710e902661098196812b273406a4091802e08bc10f40538e72014a047c517051d020e1808143138e2cf4041832480b300f447882e100b22402041c00f16050206605825680f7023417284e904c1003e00b800f11e901ce47e801711ea003c47988ef00e623d439f8839098901ce47c80cb002e23d400788f300e6))) (q (q (ReplayFast.packedGroup 6 0x307c47b8b51167a12b40b280530cc6197c1318a7d04ce09a2012c3f5070a27d4131826904ce29f2004c8f7183e000400784ad16a2302c59e88fd001a316c02a8007001a316c012801111ee23bc60f800116a2302c0078b3d11fa1b444788af105ce29f4109809902860b7c51682a516f601241aa82250012145c0e3805100710156062826304da050c53782df145a0a94029c007071a0e240468b7b09a20b440d683550d8e00240678517038e2424028c1370115013e0d88c1f001e302c53e800d18b628b416f809915e1012e282839705d500fe003800f011a0384478401b8a0a0e5411480a314420a0a00cc2250125000647b88fd183e003c00d80b300322d4459e84ad02ca302c53e826704d2098c32f8ad911e2325c0ca803318de000447c8c5b08e2335c555888f08a2050c53782df145a00ac44e80fd003e00fc06a82f7139a2dec07f4001800202f2022c00100ad010e00080528083000406f403d8002029201bc001159500d6000824280670004042402f800201f2014c00102e5009e00084f4804b00040394015800203ca008c00100dd0036000806280170004025400387f2000600088f9015223f2000c7bd192e003460f8c0b11fa000c28f8b7b00c22cf400080c50f6227d44788a4b0016302c3a7800700c20b8407c400b8082227466b874f00be0d3c027888f01560044001800b11ee1fcc07288f111fa14644bb8513000e000447983410f8a088c23683bd0e82029c1e4801508d2297c01b815900b1005600088f311e20f2427c88fd11ee126c0ca82e10052247449880bb120a093407683e507d608240478a870522242407181e3027d0046001800b11ee1fcc0728c1f001a302c3a7877111fa147c5bd8061167a000406287b113ea292c479849b00be0d3c4788195000e0b8428c851319ae325c61a83bf0b72016c0808369111600440e68157111e01041af889d06a202ac23683c90e81002e60f800b11e223f40018977000223cc0ca88f709360d845458c1f1816080c578851f16f62c140308b3d14fa28bc00a850f01e212d41a084f9001a1d3c00088f311fa126c001851f16f6018459e80c50f6227d41b1877100be0d3c00388f105c225dc6378cd7192e01a4020804f113a223c0d280a10172084401280b3025a10044438c7700863164271808d006229643e98180802b000447e80c311e5002e47d850f19ce302c006874f11fa000c28f8b7b00c22cf400080c504da1ec44fa805f069e2bc466b8b05192e29f4517801518b2095c056812d001500964da803500ba3164470400d800223f4001851f16f6018459e826d01e9000e0008061167a000c5bd826d01ea018459e8001018a000c5bd88f311fa09b402f87b113ea302c1c288f104062bc42fd8cd7160a325c53e8a2f004e23f400680a918b1003603088fd11ee2a1c006835f06a202440008b0511e62bc40018b7b167a031413687b113ea017c605838514fa28bc478820319ae325c12b802f111e02ac44e8c1f0049009e253801518b2095c017888f0156227460f8024802b02a447e400d800223cc47e88f10866063a005ccd7192e00bc00580fa8007001c00688fd000223cc00182d112b9003600088f311ea08cc00388fd0a3e06b447b849b039e0b2c0068861018e14dc0368775002a1dc44f5803d00a201fc2f484dd09c21834478815b008a009c0ec81dd00ca170c019833b06e9005647a88fd0a3e00044798007035a003411981cf018e14dc00a88f880a3000447988fb0d2602ba027c07901ed011e59e8b51095a03aa000c8fd00021ef405488f8807702341c4838d036202cc060403580e2013a019c8f5033e2372018c0770075009616f8b3d037603741528040802325ac4bb8a8a800323dc00088fd00c202a447c8c5909fa08ac66b8007167a325c019802506be302c0f88537006a2bc453e8b7b100a0264008828901ea307c058808100610096000803302ea018459e8c1f11fa02a447c822b016a13f436c809f09c201d4215802516060d141318b51095a059453e8011028629bc19080b1008e03245178af0808f018459e834504c612b45a888fd015223e453e8011028629bc62c8cd7192e0964017888f015622746058040804b23f403080a911f21dc462c8b51167a12b40b284fd045631bc64b809b093617ec08188f115e225ac6058a7d009202640c083f5070a0b7c00880f5004a28b444e802f0cf202aa019c8fd015223e41158436806300bc02080fa800323f40008b5100c22cf425681650a3e0414134826316f627d419080a911f2316466b8c9714fa307c058801101ea0964017888f01562274605804080232bc4109400191fa147c5bd8061167a0414134826313ea25dc2898519015223e43f98c5909fa08ac66b8c9711e22bc447b8341092623bc53e8213183e032c07a8259005e223c000839f0146014451a80890fbe039420484750f2200c408781088003335c64b88fd00c202a447c8af111e2209c47b8a7d0426147c5bd8b3d020a09a43f988ef0196316413189f5183e03d412c802f111e124c4bb85130a321dc427e822b0b8601ac0008011073a150c043808909ca1f0c0238033082603942048a710062043c08340338022094401980b70ac20cac0f5805480d723f441385c3015223e424989770386068c0eb8a8b021201aa087ca8b0f2a06546058c351606) (ReplayFast.packedGroup 4 0x2d440a18a6f064202c400186190012307c66b8033192e002c2568001160629f406880e7167a1ec40a18a6f183e003462d8a2d18160b7a005c02b113a00d462d80f71816223c00f80d5139a1d3c0778a2f15e1002600688f8800723c40008b0300060c945784003800e335c64b803d18de00bc62d88f908e200040a88003167a0d1413188f71816197c2568b5111e611440a18a6f070a2aac4478c1f05be08b4170852b008e0c5c3a7802b113a03f400f804b005a0352000c0330002003447c400199ae325c000804f00110006015889d00020c6c010800d01ed000600388f711de23f424d8cd7011a325c00080ab003e05bc28280d50036004400388f7009a0d04282816f11fa126c007808d0002228c06d88c5001621b447882e1032a209c2a484890b86025c175832715161dcc0e3884109ca00c2008c04b004a008c1ee8029021a08144ec840f001a004400c88fd06be11d445187fb11d2231200cc379017e0e0c35188cb003a06a43fd83ff09ce29c448886ab00320112012c00f11ee23bc05580010a4a00645bd8a7d11fa126c6058b3d042e071c01f822d006e316c0218b0501a203d404e84b5145e2bbc0ca8716804300045a8800f167a12b40b28c0b11fa0094011802115b2197c131826904c900965a8800f167a12b40b28025001e)) (q (ReplayFast.packedGroup 3 0x98c4fa832118b60054637847100062aac60583848007325c00a8c1f00022df447a8017167a003453e826704d2098c4fa8c5b0006001c5a888f5095a00145be895501062bc2001c2590006302c3a74003800e00ac44e834905a2005c11280d719ae000c00f810b09d2035401d89cc8007001c66b888f05a2005c11280d70056227407e801f00260252000c0090016000c477800111e6010c06688f080170004479800b0cda19bc013400b800e0024477800111e6000c30c80d3011a0b44067822500160e241c681b101661494033807b09ca060c06c8566801700045818a7d01a203a407388f311de034c59e87b1095a) (ReplayFast.packedGroup 0 0x402088f88003000447a8017095a2cf45a8816516fa003453e826704d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000420080860000040100004000000000000100480100000a0000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000420080860000040100004000000000000100480100000a0000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000420080860000040100004000000000000100480100000a0000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 55, 76, 87, 90, 100, 154, 172, 182, 205, 206, 211, 219, 229, 234, 250] 0x4000420080860000040100004000000000000100480100000a0000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j8.mp hpred)

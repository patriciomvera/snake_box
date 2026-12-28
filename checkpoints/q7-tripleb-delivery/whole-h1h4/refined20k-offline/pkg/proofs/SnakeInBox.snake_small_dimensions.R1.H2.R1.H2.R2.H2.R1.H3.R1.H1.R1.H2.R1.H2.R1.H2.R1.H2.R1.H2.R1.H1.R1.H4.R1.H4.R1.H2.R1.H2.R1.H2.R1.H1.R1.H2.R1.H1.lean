import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0xd619431843) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xced96242)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1a433847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbfd782ee)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12689c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a23344684d)) (.fork (leaf 0xd219422825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x125643274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x20230440841)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x124818)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x11e23445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc758723e)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1141dd)) (.fork (leaf 0x1e61dc39833) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe45c124e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1121cb)) (.fork (leaf 0xe61ac31843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844f899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb2d5e2ba)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x12223c46889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c63867)) (.fork (leaf 0x18624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x108a0f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee35c5b897)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12781e)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e434859) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbbd702de)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023c4778d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233464851)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba15429845) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe6dc638a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x112a23)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d432835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb0d5a2b2)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2582b) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd0d9a244)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1bc33847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f636c6985b)) (.fork (leaf 0xde1ac2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdfdb824c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xda19422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646b859)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16625c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1722dc5a8b3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe5dc4250)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a23346288d)) (.fork (leaf 0xea1b434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2c45782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce38c63867)) (.fork (leaf 0x19224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da394568a5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe2dbe37a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de344678c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea394628a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbdd742e6)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda1ac32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b45282d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121892)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x129822)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e3346584b)) (.fork (leaf 0x1c61ac32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728e3)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c69853)) (.fork (leaf 0xde1b43582b) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1941a825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x122814)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ce1a433827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x20220438861) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239471865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda19426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c678af)) (.fork (leaf 0x13625449883) (leaf 0x142854))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc7d8830e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x128820)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822844f891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee35c63897)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3946686d)) (.fork (leaf 0x16224447889) (leaf 0x141852))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x13224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc4581300)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11462126a))) (.fork (.fork (leaf 0x107147) (leaf 0x1f636c5d89b)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x148689510))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe25bd24e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1b43282d) (leaf 0x134838))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a25449815) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d439855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c738c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c63897)) (.fork (leaf 0xde1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c244)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x79072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de33c5788f)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f63cc71873)) (.fork (leaf 0x110197) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe05b9370)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b432825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e43a869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb9d6c236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x114a27)) (.fork (leaf 0x16626c49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd9dac248)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe65c5388)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1a432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c66851)) (.fork (leaf 0xe21a433865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c63867)) (.fork (leaf 0x19226444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc658523e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10f1dd)) (.fork (leaf 0x1e61dc39863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2dc578a7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf37c)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea39452865)) (.fork (leaf 0x1021fc3785f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d88a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63746d85b)) (.fork (leaf 0xe21bc3582f) (leaf 0x110619430))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ba36c668cb)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe95cb252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e3346588b)) (.fork (leaf 0xd619431823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcf597242)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c658c7)) (.fork (leaf 0xde1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc05792f0)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdedb624c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x110a1f)) (.fork (leaf 0x16629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11b806)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xba15426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x124898)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce31c53867)) (.fork (leaf 0x13623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc758730c)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622bc568ab)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4d893) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe45c1380)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a32c6288d)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4c821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1942a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb355f2bc)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x14224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123816)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a453889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x18628c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x17e2ec4f89b)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12789e)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x20238460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbc5712e0)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba16c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcb58f240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21d439865) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da394668c5)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f89b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe75c7250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb155b2b4)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd159b244)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e88c)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63cc718d3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe05b924c)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ca1b432845) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43b859) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb956b236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a625c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd95ab248)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c728c9)) (.fork (leaf 0x15626c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x120890)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10815f) (leaf 0xe65c5250)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3345686d)) (.fork (leaf 0x16224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd55a3246)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c53867)) (.fork (leaf 0x15226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11f88e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc29833) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3945a8a5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe35bf24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63746d89b)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x143856))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdcdb224a)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2c45682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1a233c668cb)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1298a2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d432855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc738e3)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x122894)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220430841) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc157b2f4)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x107145) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a3144684d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023f46e8bd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb8569236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646b899)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c6786f)) (.fork (leaf 0x13625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd85a9248)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0xe21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec578ab)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224447889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x104159) (leaf 0xd45a1246)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x15224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc4d82302)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d4568a5)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbd5732e4)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1942682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0xe21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1541a815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121812)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de39c678c7)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc838e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xe619c31823) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb255d2b8)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c69897)) (.fork (leaf 0xd618c2582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc5388f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd259d338)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1dc33847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc53827) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0x14624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc357f23c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be35c4f897)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe0dba24c)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca19422825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xba56d236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12581a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45588b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4d897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe6dc6250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc39867) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b435865) (leaf 0x133836))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc558a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c53867)) (.fork (leaf 0x1922a444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc6d8623e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1121dd)) (.fork (leaf 0x1e61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c578a7)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3446784f)) (.fork (leaf 0xd219c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x4f01e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdd5b324a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21e434865) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xce595242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x138840))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be36c678cb)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9bc1b987db109d0f9e52484310872021c230826087c315dc360868887b7225c101889c876327fc38a43a584fa1ba43168626874728f412a806d01610e7e5218255035e09121cec6490d5d0e6e3f28896873328544f5899914510e5e0048a1b134227dc5154395949a279c4f9837c870f1e0c3c28a5886fb29344ef8b0313b50dde51e807904aa02c21bac91b123a096a1b9c85b10aa09ba1b8c36106ba225c1aac9fb14990d4e522857710b620ca1a8c4070697148c273434386ce0da4124433b8c92247431343398d722b7c359433781c603941304331880a2464524432f878628f2193ca45147a0c9c1e6824905620c6a196c2e106530d7c1ad8248864f28f41e6806f01590c661b2836304910c5e19e834304c10c3e75d8eca85a70b4c68c430d85a6345a185c2d31a290c261698d12860f0b4c6884299853230c2182c299185d0c0e14c8c2c86030a6461542ff853230a2151c2a318450bf61518c2085f70a8c60f42f98546307217bc2a318350a9e1538c0485eb0a9c60142f3854e3002178c2a717fd0bbe1538bfc858f0b1c5d542ed858e2ea2174c2c7174d0b9e1638ba4854b0a945c642af855e2df2172c2af16f50ace1598b6e85430acc5b6429d96be0a741508b5085c70a745a642e187760ea216fc6b9159a1ada16eca3d007e02b216dc6430d6d0b6635e86330d0d0b5e30a861714b1019e033824885ab036c51f42d39a1a000468742c98e461c94393872904de21cc43a8a5885870a1432687168557291418d802b06450a9e5fc827d17f50a8e60b8c190c9d0a7e6038a8318110a6e619866b18690a666128289184d002e5d7800b058a0b1c5f08299173a2eac5dd800b17c62f045e5429997a62f445c98a7b1729002e16482d3058e2eb41628b9f05862e441578b8305560a6c14f82a3054e0a640058ec91d8e2c4a005c00b16410a6614c8b2e854f0a9c59c42a385462d1a14fc29f16ad0a6e14d8b6685570aac5ba42d3975e2efa164cbc1179d0a7614e8b3b04e62cf214ec29d167d0b1e5d0828117450b1615282c3171d0a9616282c7054a0a8414e8b6116c62d6c5a78b5116962cfc0858b3c858f0acc5b842c5855e2dfa161c2c305660aac5b942c3855e2e02159cb6900062daa157cb7704ea2de2155c29b054a2d9214dc29f05362d5214fc2a3053e2d12151c2a705462cda153c2a705563b1c7628b108557002c58f42a785322cb2152c29b05422d4a14dc29f05362d0a14fc2a3053e2cd2151c2a3054a3b147618b0e854b002c58e42a385322caa150c29b053a2d0214dc29f05362cca14fc29f05423b0c7608b0c8543002c58d429f85322ca214ec29b16620a7414f8ebf1d7a2c2214fc00b162d0a7614c8b2485370a6c14e8ec11d7e2c2a14ec00b16310a6e593829994722c8a005ca35162900260048ac500150a5e0048ac300150a4e0048ac100150a460048abf00150a3e0048ab70015001e0048aa1001500160028a69000d0a260028a67000d0a060028a65000d000e0028a63000d00060008a61000509f60008a5f000509d60008a5d000509ce0008a5b000509be51d8a3714a9098651c8a3514a5096e51b8a3b14a1092651a8a39149d08ee0058a2d001108e6509800a845328440054223941e002a10bc9b5001508564d9800a8427242c00542119212002a107c7fd000d08363fd800684171fe400342098fee001a102c7f5000d080e3f7800684031fb400341fb8fd6001a0fbc7bb000507ce3db800283e31ed400141ef8f66000a0f5c7ad000507a63d4800a83cf1e9c00541e58cc2001a0ebc65f000d075632e800683a3196c00341cb8cb2001a0e4c657000d06fe32a8006837b194c00341a98c4a000a0cdc623000506663108002832f187c00141958bba001a0c8c5db000d06262ec8006830f175c00341858baa001a0bfc5d3000d05e62e8800682eb173c00341718b56000a0b7c5a7000505b62d2800282d3168400341598b3e001a0a9c59d000d053e2cd80068287166400341418b2e001a09fc595000d04f62c980068277164400341398ada000a09bc56b000504d62b480028267159c00141258aca000a090c5630005042e2b08002820f001c2af8004820b001c2ae80048207001c2ad80048203001c2ac800481ff001c2ab800481fb001c2aa800481f7000c2a9800081e3000c2a8800081df000c2a7800081db000c2a6800081bb000c2a5800081ab000c2a4800081a714ec00440cf8a560022064c4d3001103161f88008817f0fbc00440b985d20012054c2e700090296172800481470b8c002409d85c2001204dc2df0009026616d8004812f0b5c0024095854e0002049c2a10001024614e8000811f0a6c000408d852e0002045c143000902260a08004810f04fc0024085827a001203fc13b000901f609c800480d704dc0024069826a0012033c1070001018e082800080c30404000405f81fe000202ec09d0009016e04d800480b302640024057812e001202ac0950009012e0498004808f023c00240438116001201dc061000900ae02e800480530164002402780aa0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1bfe4ec8a4c81b3036451f44e989d2293237bc2451485091e1238a428c0f181c51f45b184ea16c2300c601147d18263048a3e8c07180c51f46058ee6290a2bcc605147d15063b68a4288db1da4521446780121502179c46708da295a174c6c3131a1a1201fc03f0af22912159c2f305d22fbc5f88be717ca2f0451e80eb17a22f5c5e28baf05650ba61748bc1178a2ebc15946e7834209e412546dd9b9e165c6e846db94861dac573876e8daf31943628c668dab100c124456f84e6200c2c5856e8da728f407480ae85b71af416d46d18932292a32dc65b16b913e627c8e8e8d9f13e474642e985d22f7203dc07b171119163228b968d9b20c452246cb835a18ea364c1df150a078a358cd7f068a360231dc27506be18ea356ccb50e5632da355ca4b095213141fb84988d53264c41b409b948a0c6c04d831c8d4f1e5c2c086b8833f1b2c0cf826f000a0982352ccf3050a33c2351ccc3196a32dc54f469d9afe21746c0431f863e291234cc0ad14791a4e3cb87688d1b17a43b4467d948a0c8c536831e865f0cbc16e4679868613c233bc4c3092116d62da8a47147a0efc056466194920af4289843086970d2c526465f947a02d453680b08cbb17141d843498aea20ba142c79b14860a143d18a3e8387290c12c82408383070c0e08248858b171430041f783ee2932153c64d0d5d0a961c68a46854729241ff84a708610a7e139856e853335fc1a48d8080170a7c32e829905460abc60a82a700162ebc1528bb717822f22005cbc1058a2f2c5ef800b17ed197614d8c3e853f3144627865d053e310232ec2af18220bf418282f5853630f2157c2f50cba0ba45ef82af058a2f3232ecbf505d22f6c5e88bd317e62f9c53e8be485d30abc5e08bc885670a745d942af853a0a945dc429d85d2197432f82af0566196c14e465f80f62e2a32ec6451731196e5ac858f16b5196667f80071a01195e69c80051a750f9632b8a3f1bfe0f9470046579bfe23f470045058a0a292472f89971cc1141672f84ab1cc113e627c8e8b0a0a3a2227cc4f914910bb675582971d590b1e75980091d690b161528bbd058e19141628b9c854b0bb432b807b0549195e3228b9a80f72e1451e807b170d195669587e91a59194e52483f707cd194632687910e3919165c985c9172918ee03880648c57100415a843a8c4b190c35a4623948a20c441b857703f609ba1abc35710ba2912235ce4308d639120b4c6b3037a05a41374359947e06140c88602837b1abc0de86b2869f0d641a782608c431e7c32386ae8c3f292c260849a8c2b141452444eb89d62932282c9ef0a0a29320d2c1a3034a0922155ca4506460aac5248439086202a430a461b866e00e40574615810e0982305c4a1095a295a2fec7e7114117ee53b81e08bdf086c08a81e28bbb0cdc1308039016d08fe52181b702c609e411f45db8a16087c0ef45d984d202c21a6ca4509420d3419145d7834a01922eac21b034604340f145d3949212a420084308ba310cc2e7c46108c609822e6c413082209222e5c4a3095e295a2e3c87110ee09ba0bcca3f0c0a05e430045af80d6022c22b4317862e0c722d6c4ff07fe13c22d5c9411491105e4508417112d16a610e82608b4f01e405645a59c8625bc72245a183ba29cc0f044ab8956292a08bc1170845167e52584928b3b29242318117086d136e26d83f086630cc424943ed91120fb22cdc80704b513e627c8a468b33290c3c986f10edd165e45988ad04dd1656289837a8b271cd452c459192e225dc52c457d888a275a017c02f147914ee479853a8af731ac6404573996a088465b456d91e2234a2b5c8a1159e226a06fc0df147d15a652186670ee5159e52584070acb13042ab45638fce269420a45619496101c2afc4c30aad15764508ad1113d122e3cf85bf0df2122a120c2411485156e31786268a771e9429d45599496124455c84948a6f292c26085368aaf1244525455582ea061c30345539ce60a4473a455195360902070ca3f04f2038220bc185082d14c63f389fb0a61153e0708a3e81b728fc53c80da8a9b276c57889e08a970eac55983a68887110c52545499b4636da2a3ce0b051e383229fce950a7d151655a84ec8a870ffc274429385263a7a29fc2931d3914b62968a468a7b199432483a48a77286c51541f789de2a64273419783ee065a299c5330c0d090e5218243152e0fc2299cac90c110b0616085328a6f0fdc2484535943a27dc3ce8a2a8a671f2452441cb8d06072c34044d393f6134a298c445112d14be28184ea89132814244452d86fe2a9c1c0452b8cce1e24294c6bf0d6d149635f86c314b1145672184651c8913e674485151d15137e4d5849089b32144566884e89a71f9c44b44d1948a20bc57d882c899f22bc52c42939d320a4c74d448f8dfa1bec12d448d86ea275a245c9fd0913193438a44459106111223fc76d15e21dca23cc87b076227fc1ed871b037e09ba23bc19504dd113637c86f504b51116440825a8887264c4cd8a4907fe124a220c6af15c61ac221fc85710b2296221ec19104dd10be3408ae30cfd065e0cb825a885327d44fc8a58884b1f844234423886a2a9c21b441b913e2c0444c4417841e09ba20ac84915f6211a202c24314850fce3e1882e87e308fc52143ef8f2e1db21f6c88704b50fae3788a4c823b047431d8a4887d3) (ReplayFast.packedGroup 6 0x19b412d40078322065400348658aea0a7a1fec3fd07f6092242fc0310b4d04b6087812d0ed90c8618e8aa50641213e33685388c6f29243a5874f0f8e18dc13748438e9e08242d548399222244c12d48378f861e6a41ac15d0ef619ac3024833894e20aa418c2550342092a417c96b12da09ba416c40d07ee101c52489ed0dfd20ae2498a8f0ea51b5620086d48b4f28f413185a690530ac415448278062052c0164825949a140c0da84ea902f293428081b309d100d65228035102d208615a82a8903f06340c78260903701e41bd4817948a0af425b831a8663243c1988815894e2922409c03302be00b21e9c3d3148d204651e803f079e02b403c8a46901f245448b825a8e5b10fc3968372900b24543f0879a879f20141e78a46900b236452247859486199c3bd872a8c3f290c33985ed08d90e662538a4b07ee187a14bc8d7052e1e141cc47fd947a02d453a80ae8ff728f407987b180ea1dda3d7cdab1b891eb66d58dbe8f5736146cd47a99ab635ba32ccd5b1ae9195e32c86568d8f32ec66846a59976335a32dc2ff194919566478ca48c8b323c65542f785ee320214dc29b18b9186e6228c5c8aa70a6c62b4307988a315a17cc2e50f62361a172c2e50d4a35c2172c55305ca0be41838d228aa719546ae42e58aa60b943d78ce88aa714143d68cd28a0b0c3c3d58cbc861f0bfc3d48ca685ff0bfc32d8c9085ff0bdc3228c8285ef0a8417f8c6c85430a6c17b8c5885370bbc14d8c46833f007400d861b1479019613a806f037201920cec6c7033a067a14ec29d17ae0a842a98bec85df0a74177830f17b113e628284f88f671ecc27c47f99c7e39423fbce411c9d1fd671f8e4e8fe7388471947f19c4238c23f7cdef06151fb66e58de08fd737346ef47d59b96377a3e9cda31b711f466bd8d908f9f35f46c847cd9afa364a3e5c3031acd0b4e66e82d28f93337c16947bf9966331a3deccb1198d1eee6598cc88f73322464d400b801631e23dbc00b18ed0a763db829d17691ede5d88bc6858f3a8c16343059d420b1a17ecea31d4d0bd67508ea6855f0abc63042e3855e317a005c2af0016318a159c2e318910abe3db82f5060a0bf415982af18251ede1718c4c8f6b0b8c62542c79d4a0b1a149ce97052513e674284f88d9f3a0436745059cba14123d9ce5b0a090c3672c830c8a8f395c186430b9bfa0c2a184cdfb06110f966fc854707ca38122a3c5471c211ec66b686a58caa3562181cd2906050c06693830085f7349417d46579a420be232ac3070d4a195c68f86551a5d195e32b8d3c8d4b351c6a542d399de0b4a178cced05e10b9e67582e68cb3339c17243078f5e0c1c32c8ce50d4a33d232cc6591a051ebe66787ad99721eae65187a9991a196e63f864598d20bfe62a82f78536310a177cbeb05410a6e2a9829b05fe0bdc6058be905dd0a6e14d8c368aa72f54187cbb1178501ee5a5807a85db2d2403d42c7861e0b1c1768eb0858f0b1c75c430f861e154c1768eae8aa70b1c75b45058aa639c42828e668aa7154c73d430d861a39bc2828e64861b154c73c430b86160f94704430b8a8e3852184c30907ca381a184c5471c250c0e18183090caa34da184c6571a890c0e6a38d5286030c0418186551a690c0e32b8d428603351c6a842fb85f60c0432a8d328603195c6a042fb9a8e353a17cc2f905f6195469842fb8cae34fa17ccd471a990b4e16982f90d4a33f217cc6591a150bc618682f10d4a33ea178c6591a110b9e18582e70d4a33e2173c6591a0d0b9618482e50d4a33da172c6591a090b8e17183030566303c17d42e3853630ea150c2a106020be41788c0c85430a6c61c407b85ce191403d82e505420b8c32d47a7807e28f23d2ce69098a39aa2ebc9170c621ba431344958a26291a033ca4b1442290c24a849b02ca019a095c2750106175a084c27d02b604ac08447a38002202c3f187bc8387290c0aa81c28c4b1af431245fb84ea01b4032455b94861e5c346453b843604542fd85ee836f06dc13c8163049514e613e855a822f292423181168a6b23ac47c83ae8013002429d44ed801214d2161c27905850cee13e833a86a30d4452644918922292a122ca4304822a3412243c187820a5c256853881bf13b452640db81b6037a2aac555147d108e2118a488a7b247429e447f88fe290a04fc281013d1e762768a4c89cf139c52644ef89de2932003c0070f550dee1bd8a468f3700043de478b928629223bec2970a711dde0588a3c8edf1dbc521476b8ed6290a2efc2810bbd0e5e47783968553000415445a38006168a147c28f12191dce41b8a448ee320d45224431886229223b6c27d02110de61bc8a4686ff0dfc52343838706291a1fac28f07e90e061c08a468cc70a2433144d584ea0192055c0ab147902d605a8a3c815b02b451e40af815e28f2059c0b314790c6e18d8a44805b09cc01642eb800a0baa21cc439149110d621a8a48886710cc5244437886e29220a2c28902890a4614884d48933126452544938926292a24bc49714951d6e24a8a4a8c4f09f43134295800e0a52191c32314890c861908a44863b0c7452247538936292a3a8c94514911d3e4a38a488e9725245244747905e29123a2c83314891cfe4ed8a4c8e7b277c526473b801228aa39cc9d714991cae3b88a428e1f24fc524470593c22932381c9dd1499))) (q (ReplayFast.packedGroup 6 0x35ac6c48d8b0d3a355c3d44a8f877e0d841d44a8d93fa1ce2543ca45057a129c18d408583b602140ef4a83948a0adc1914a7f8b1a15e253ec0e701d2295a091c10d02461db253dc7971121150e52684ff0a85209652484a70cc1123652689fd091913be52684ef082620942e644ef949a140c3ce84ef03660c62412c31910490bbe14e82ef14222f424b4c5011385259e194893290cb1794337858910c91f8e4d2839d0fc610523f7c50306f50fbe2f483ee8f6b267c42c896e8f4b259c3f743e592ce0f9232bc7a50f6914164a1865685f7250c17d407b8f4a01ec2828cd68603250c18047cb92861f2a171c7a505c50ace3d282b2853701ec3d2829a855f1e9415742e58f4a250c03d82e48cb71e9403d865a861f1e9403d830e85f301ec3d2894305f2366a2a9c07b0f4a154a3dcc07b0f4a141466842f78f4a01ec17b42a18f4a01ec15042ef8f4a01ec177429d8f4a01ec14e42ff8f4a01ec17f8caa8f67002c3dc42ed85da1eca27cc2ed09f10c36176830c8a8f0bb42a347f392d21fca3f8c9690fe10c264b383088617259c6f8830a94f325a470e4a7592d2387a160c2c1148d0a2e29384bf07c60a2c23340b5947a039401b80b4825f04bc3b64a73949209842e782bb08651a4e3498a4294e3058c0b2824894d702cc535877694df02741304a6d8d122b643414a69949613240af855694cf28f41e18033015929962c689a5108d298e65a8231196d298651e82550cbd297e52380790a260de252eca4d0de227fc39c4a5b93fe16f444d4245948609541224769948e0efc296459994861bc452185990f262b943b4427784de1f5c20b42479486057413b824694ab390c4c28e4494a7290c13c86f694a301ec3d282a10dae15ea527c4b102aa29062498abb0eb50d0613180ac867f0cfc1a08a569477203451cc8eb11a528de51e80af14e602ca51ac073043a078a25bc11b096d28ce51e803d079a169a0c3c513030d12de01e84b7030528c63588d731aaa357a517c71715d21c52516c7ff1006096a515c255048928a603c8a3c8f6f23e4475854a80171e943db8a2b18a6064c514800a94570b8c0054193832631024b4ca4b1c2e103470c47a5980e047460442ed8f4a292a03dc07b0f4e0bb24a1ca47128625a4522496792ce28f2514c2b3055d289e0aa84c1093928962f3858710c9261e2608450808b0114017802c930b261c4c2826e94470f241e88a56942728f442f89708fb31f643cd4a1197ce03ac5f24a0f809a23c451f4a0d877e0eca505c7c30b5505b60b6812104b528262f185e704b5280620b870e93ef013c4f741fb840a07ec45049f393fe281c27749f18416080445049ef806200b209fc13f02a6180a4f5c1210216180231bc607027a1802106ca49148a09bc31b87c7041a1dca4f0c4c30939277e3f3896493bb290c0ae827f048526564ca89d893b7264c31c842e93b312ac52449d7856a274e16782a88fc71f8c12d44f389e613c2307c6110c1e29624e8ca4304b2055420249cf949605542548492938f1af432086b8926329141b9893104dd271635e864105bd254e4a98772868f0d1c13049c38a4613c2041c08300c90b6635e863305b22b1c34449c1893e295a4dfc17f0312180a4dcc6bd04dd24fe44b893f1142061413749b593fe26ce2e28896830f01e44bd4175830e05d430149b19c72391a4d7ccb50e6632da4d6c50d0ef90a765e0829c934f00fc05649a39abe35ca4cece43130e3912014c777005202b20c9cc650326319a4cdc28f14b1264622a8aa908b1263e7148e3892ff01cc2e7495d854e19344ae46b79916324a0eac6410d6e075438f497d8c821c740ea86b692f7046c0ed497981ca28fa4bbccb50e6e32da4bac11b086d06fe38d81bf0e2925ce138840492e306ac0d682488103020404f496f90962bd4426496b8b06212a4b4cd1b058234724b3cdf307a637d248cc5bd113a065438d445f88be24624b1c8a1030a225a4afc6290c4d257609f86b692971c8c4a54953958e1dc24a8c58d147d253e5f38be501e703cc07c8260929b189c12d494b8e5229624a4cdb3128f371c6ed49458b86096a4a1cd1b057e34724a0ca4304fe05741f842d189821d4a0a1c2d1055104ee0a1813b0c0524fe3ed88a10416214249bc37304de1f6c4284933877e0ea2498c7c70e89053e340814f0d0d24be4c98352925b2b5c341492b8b8a28fa48fc2a504c1246622e8a56921b0cd41d3490b807e1342484c72704dd241e332866904b524166498ca8905720ac5254903948a216c07e80ff09b2161442589ab0ea6266c31149019496130c46e48fd8b1a158a21eca3f0b8a22741ed843d0c0d23ee39385bd0e3523be51f88f711dd23ce3ed88a091df28fc2e2858d0c0123961df83ac83cb1904392871c839307940e4871c91c7292c0aa859f949612a42cf48e1949a06bc46fc50309d1236e46d8a4a91bb292c0ae855691b70574264855691b3290c128826d0ded185632685c5140a1c5228bc5170c29231e524882f0c6d22be3bd8568912b13143ad42bf857e291a3e2c7c50f45224e52284b1007a0c6a448c77b0e63199c3ba455f829a157a396c3730e621cb2447c67502aa11b23b7c46d15ca1dba445c9a5054d221e339867104b521de33a849290eb05441244873933e1b0c359487184ee092a0b4c847109608040b448698cde) (q (ReplayFast.packedGroup 6 0xd3e6bf834f1b01250e1738cbf19a90e0e088843080af0dec02b838285cf250c173450592861412178c94305e11f264a187c885a7250c16942e592860b9217cc94305f1283e28b870480a3163c0288a0f10952e76026802c89f713ec3be45d78c8e175a5cdc4c90ab12e665268a2110f61ce2554ca490232118c21b46b799861a8c35686b688eb10142a88aa883b7144c0ed447388e611d4130440d881a292a35ac5850d692e5e52584b102aa124a0eac1d515a225f2599c80d16652e562c68797037921ae6bf886b1b012b7e23a8ade83af053c0eb868691df23bc3cf8a3e89fb13f43be4b93901a162c42344b38966265452248af8db2290c3c88a9915aa22ba1a3c01700220d0a14ccd7f1b020a641a34b9194960b445458566958f1a24563868697130cec5c486268ef31de43bf8a58971f161436086b294f728843728a7a95bf11cc56f4b8d80e602da4c3c987098201f603e845a8fe31fc41834b8b8b8218025c4c64f130d2dfe06e80ef0cca18bc3238b7e95b7288456d421f843e086452b46638dd21bac12d45c79afe171c6c046338c661c9435e86628cbf28f4071865e970f192c3134b85949a221439c4b838a2e13fc39e494399c609a467042af92860abc5498c5a855f0abc6394a9398ca319c5498c529703390c2328e4496ff203c4a64b7d86ba24ca5bdc25302aa1b9a5bcc51706fd2dde309861904dd04be0d1840b025d2dd603c826316e7076c54aca9503b12dc62e28b1296df171431b409994861e4433a846c812f025c04c838096db02e4051838095ef0f3c57b809d06f50b2e16582a896d7293418c88de85a3101c16849f782ae27da3c5ca3d079a00f434c474f94921e2c579874e96d317842f2825a96cf23341d4404380960174021809e96cb05741254b63948609642a8ca430aa210125b0c3df0a952d562c68b54914f22041cd44cf914e133a5afc6bd0c6a1a1a5aec8ed16b723e41d54b5980f2076a5abca4304aa09025aac79f054d29de0f08a7703c52d4e65a822d196d2a7e523838114ee0e0a3dfc5110ef91eee3df87bb196a32dc6568a9f193d29d652489ed0b551fce12a81af04951fc65e88baf05391e963d287f286170c2c3f942fb86161fc2173c2e705f50b8e1718c7292870abc63a47f394ea1fca181ca751c5d0c061808943060635a25a8c3011ac920161808d62861337b4184426984d228f20f5c1eb100902060108080951b29340d88a8c944b290c12a89710ded21c612a815d10e1275e1ad89d69037291c289881a8cd319a451244b784c612da4d5ca4b13560fdc3a94a4f949e292a3e2c9110f89157e2af8a4a969f22bc521414791022012096c147025920ce52588328937131424d46a98d522912238ca3d077e0dda0a5c04d02950fbe2ba83ee88d7390c722846b08e11dbe3b78a4286430c8452243998732292a30dc6570c351ec651e80e306ed12ae3d88a3c88bb2924255845c969b27ec3824b4b91f223ac1d64b4993fe1c0a5a3c75b0976295a5a2c409081609225a1c6e50dfd2d064dc8a6c967f29342e684e8967b17341544b3b894e124a4e9c40913a52ce66f583088d5f16343574b3784ae093452b4b35947a00cc059445d88ba10e2599c58b02d12cc632386310c4d1ad636086b48d73054c09e86b8965f18f44af49c38376270a596c25503bd2cae1ef83b295df1e943f8414b829627ba023caef148d010e021804703bd197e51e80730cbd29e66eb83e594f2379c1f24b29964a11b2593c9811c89017602b805d03bd012e025805903bd26e636089b8964b1bbc376825a83af075c1374aef9b9e0e4c6e8478194861e042a0c54115de1daa591c69d14892ac66bf8ab11b012c8652186670f221caa2cdc8090b352c7e478858d10952c7651f88f10c011cde2de87370e331c6c56e87189637118c094899094d729ac51e405583b601540f04b19993e1ab46548cbe85df28f45e082ee831f00dc0c7818281030cdc04045a9843616a258bca3d007a098c0554b1586ba140c278485f947a0efc42f8a3c962718dc0df843c8df3170c37c83b0962321e443e825a961f21f42e185b0961b0594006803316110c6e019831a8ca7292428982bb0ca52c2e07380e905e60cda4e0c4a513811a8e66286a3193e32a22edc1a10bb514ce2998a3e961300b41244aa3935e25dc137447188e2295a1f7c6690add0c7e134825507de290a18eca45063e2a8c18e4477837e1c6c23b889a95370dd454d4317948a129c18b4b0794ea38b257fc079148d1166261845895fb17b42f5825a95f727c426c4af98b92225a57bc3cf06fd2b6652185ed15b12bae475889685831bc44ff89e2857f0afc1608a4495b303b406a8ad914852ba63c987148e971d2c5244ae3895210c2570c04901b52b7e4c2800304c1187e30f8a4295b31dec434876a8e971e2c56c874a95b71bc44fe89e2862f291418b4acf821a086c2d04ac5807228da561c7e50f352b064f689e292f325e45594abf821e2aee13181da956f29141e68892956b0afc1bd4837900e20da559ca3d00720f3405946db94861b943bd86da955f09a40ed442f807e10ba556c3cd06f517f647585fc9417292412d880f14152aae1e7837a95332a645214aa9850a1c7214ac0e705292a9e2e188869543199c343461f8f22187a54dc9fb13c525e62f4897914792a663c88784952f) (ReplayFast.packedGroup 6 0x2a8e4008a4f14892546206873e88031004249450f92a22c7221dc4a90236144c21d43c59546000c0a942c78a1e0f12149c293058d31a644e8af51135317e3c886d915a1188651f858d11ee317c477862116d12c560d38b1491fb23dc47e4a658fce23dc5324c638d4a1ab2630c58d02f1317e3cb8671110e2da45c5456d8bd215b262ecdd7061131665a88d76929336344a444fb84d613ea568c6410e4a2b4262bc373126e16144b742a78f2219cc2c382a6929b221c4a64837907220dc12d452f93f6281c2974c5596f62f42097c151025d3146443825b0b161e4415343058db2224c38642f585ea0c12627ca430db21e44302413d827a09ba568c71f15a207924f5cbe716ee2f9227eca3f0b8a23dc4f584fc989b146c55e852e888f112c22384e6984b2af4274414984b205246124c4b853a0c1a624cd77188f36345cd4c459b761eb2621c35d187f0eec1d4434b86860d2a297c35d0a5d30ae6158dae97db28244774beb905e277a5e1c03d078602b25bfc50300f2077a27bc51909ed2c661e48a6a8c8b322c649864516312b7e07587768a0b322c18786c717d214120cec19d18c907c67218adf1c8907ae0f8888103d52c3652181af16ad242607d86f516fd1f26008800f16190c063e4830085a70b4c18047cb8f921f2a17ec2d30f950a4e14982fc85eb0a4c17a47d392121f4a5dfc9091b692e6e4848db285c70b8c5f642af855e2fb2178ccdb05e12cbe6388bea816309a4058468d8d1a290a18dc31b148929ee0dd8bc285a30b4452549e18bd229ea4ebcb9b1495020600f80808ca7008400e8652915f0fdc0a684a913c121c60d0887090cb2efc524484f8cca2cba376c8af14850fee1fd89d68c97200c432447d8dda244c325884e88f711ec23e8336987b0d745d846ef8dde170c3c8848895c328fc0728ae0975f2f9c5f28baf129d30ee1ae83bf07512ba62e28ae88f731404274412b80e204aa282c7b90a0912062408e4298731e4436c8774986f32fc35242e79b76370a03dc07b05cd04d609a825a986b0efc19483a89867216c2c2885292f714044bd4c318af61912617c8eb172530b62c08602945f28142e2879f0c9a28ba4a4c90912922ce25f7cd8b17dd30ae6af8c2098531ab465f4c2786e62c7a609cbe717ca304c4a74a81949210e45408432984b09fc1254c238b0a168a5d7c00516ed1a363c9868c95630c0c71d424f849e092a435cd7f1b0221ac5d74a9797de2ac454b4c219ae6305260fc27112e2092a58ccb190ae632fa60ec28904c1306e51e8463161625fa60cccd905e111ce72184731c89305e6378bea833b06746334c159b122fba609c28916ed3046183857a981f06cc0da8248981b00fc01e8746981736bc6e1448189023912604c57b1929301e2bd8654980b35846b94c039b8630066c48bef1b5d2f7e0a9800515452c6664a8c9f163232a45ef4bff9b8629e25feccd505cd120e2bd8c9519511206240848304c12fee3c889c492ff28dc51e803712fe29aa5f1ce4317c639125fcc6bd0c6a1a123cec04d102513f65b4825b0b120a7a1eac26707aa13f2373c2550dcd1ac63588d54878b0f143be44f789ee1e723d5c7a90f552fde292833897eb290c3788b20951b06bc546427984f20fc25f9c6f50c4f191c3134435886a292246fcc5311bd2fc60d886f10482094c52143b787b20edc1d548df8aa6237a5ebc58b053d2f56136824a979f016c13048df8dae15ea097c10f025d054e65a8231196d04f609e81530d65146e526835d11bd04a6094814489e7146c2794041805e0102565c84d159621425d7c86104dd25ce521824f12e51b3e1388a568a7f1b3c29f4a51979e2ebc52847ab97aa1eaa03dcbaf179e01ea3e9cbd50fa515265ea854885372ebc14d465b975e2f3c32d430f975e2f3c1874553975e154a3dccbaf179e1ee217bcbaf179e0bda150cbaf05410a765d7829c8af72f3c2bd42ff979e2ebc17f47b3979e1eca005cbcf0016322464e429397ae0a4a29fcbd70a7d2fbe5ea8d9e97db2f3c6434beb979e3212484cbd51b410106020802c91271c9448442f9948a0f0c44942e5979e2f545d782e50f562f6417c4be98ae6327a5f1c473050226125f0c00513712f7e6608c8b0ca92f7603c8a468d4b1a941734b43949a27b45a14bdb8226076a215c57704dd109e213842b06f52f665588d6a97af3a445038e9297ab365452383611b2d1a8e65786a292c3193c5038961132108c6118822d04c12f3e63d81b118f92f3652584b110551bce52684ff06ba13a20d8c1b114861bca5e5c3c30751150e526835d0a852a165de8a3e886b10e4542843497932c1c71d4bc79016203412d431b879a0c6a192c3cd06492f1652482bd054521d60ab88748a7714ec5e246c78d8e141218bca4504c200e418b432580720c925e2c5a904c201dc0f147dd8fba21325e1c27902aa09641254bbf87fe14044ba4183822a060a5dec3df07550ebe1ef83ae97772ebc51f8bd314220a825dcc4b30eb52ede12d8b110f350426089810885df2ebc1774bb58b1a23dc4294bb3900a35da4baca49095225d25d8c3bf07591b8e08d8b748dc31b84371825a975b01e451e4bab91f20f7c495841a8cd320243344ba989621d6a5d3c079148d2e960ad815f06852e8e1eb83b907552e860ab8151068518563cf8614973f292413082bb07cd)))) (q (q (ReplayFast.packedGroup 6 0x15045214a8b9906290a48fc91f1b9d231e5a68a4c8afb03b407d8a4d13f615f227ec4fd04b50d5e01f80ac85230d5c14847ad9496155c54587528783292448789ed118d095e12b83c086130c246ec8da70f59159652586ff081a15924a6cd31148d0e261c4894c939306c450389c909cd350e64685608d731ae41374ce999d22932370c6e1148526ce50289b29a830a2436e4a899512291a69fc9b905bd34f653885569a7727ec4504bcd90022f345224d39949a303c28d4a898a06069c523807906f60dfc042809d0085174e524851314920ad42e9445b88b62a2422b4d37895e1efa0ccc85b0b4504d60cc8134962b23e41d64a8185762a0221dc3f704c2173c15d843a9507148c58a491f9ba2011c48f48618fb6105442488610645029652382b71506029454f4d35948e0af440d4d33818602da03aca4900ea173c21a4d3185620dea697ca49147a291c1df847104aa01e428980290ed22aa402d8b9e9a5b28f4238825512e2031c1254177904229c20b9c17702e602b2695ca47077e01bc6958a6b06fe016c53744ab81c612aa513c3f7144d34ae52383bf00de0dea165c2ad059534a62de889898fb095463e4d27856a10ca692ca470a060d741bd43af877e0eba52eca5d1499348e5268b9910f62c1418b4aad948e0af45148aac9a431804075860c9a3f299c1244d1d8cce2d7a68dca490c7227b44214d19949a288443d8a5d862e2c1452e4d17901e293268ac6e51a2727b439f4d119496056c20984909a1f292c25383ff10552cf659e8248841723ac4fd87e710f6258a101c203041621224ecc5170a061cf24cbc99713b1343652584b30925342e36b8c16984f19ac2494c119002309a228cc5318821b5c608407d80fa1142684c4b9097e29f25acc2550a0606bc5ac48b1835e140c04248a9915222c452c4d07940e27fc2734ac38f862b0a682c6690a7a096a5dac9a51769340e4878a4886771bec19d4d018c5e20da3c2ca4904c20ae41f340af94861b943c24039947a00e407280ae99ff30a45fe4cfd91d6157266cc07914792be657c854e884b23ac2124ac18dca2b024a6c3910c15176619b85d88b570afc15a82b10b563364524455b948625342ad47a38bda17ac3d14a758c7229d23d1c37504b60fb43d1418d947a063440f8337195f01d4535494d8cea125a1c1c38314910a8e4f6880f13c50446524811105450aae0378a6a80af015c15546318dca096c4078631129921be52188870ab50d061a08a3c90db19244a645d39492046c2e944b587a212d2164c86f10da0b223b5cc93195e1ada11ac269036208d43b54cbd91f223b41d6412984c216a409445098a1232f2614c2ef0cae316c60b8c9505fe30a403d440194960534254840099f7199c16c4cf9877e2caa274ca4d0a020fe42744cf79496130c20386d08eb7128c3ad4c63949610242af430f861e318a67ac40d07fe1cfa5cec2491739154e51f8bd31422154a679ca4907ee173c4ba4cf194960fdc4804b498daa2d22397c72f0e5933be52583f709861262676cd5518dd1a2633385250d110f1e1e38a3c99d7003418c807109a931ae4768c6a8bff17242ff80d8950f29141dd8a8699d31bc439c4ce7949a27ec5cc49ad8362091225ac4b513592fa61ae8b848b7327f42dc872094a7290c12a81a114a51a964058afc8c8b2f0451e8a3f17a62844282457b836206bc590407b85de195c62d8c17060e15ec3228c8b061e01ec5f486a4944f12a45134ce594e21b9a671c57714d921be4a5886f0591338608c84630865337e325825a858f129413382c69577046c55d4cdd823207622d0c1130b412e1e1ba8b8699b7046411681d899b3264c5224cd791da10f2382ca4d0e0a27fa1e0c5110781248e72289211245335651e8263178518de2a487d4851b0a34233443d8c6e10f24fbc9f70491334e3bd86390d0d33464dc86ba999f0bbc64d480984d22022491ce4517c6248c0a74cc98d821a12344c7790d11331e60787b8998b12cc3a944f389e6270219fc33f0c160c8a021c5a900860982084c1a3021118263048ad30c052d2612481a502110c5e52686f11691087609884588437086c10e8316955f0f946018dd690132a545574349948a20241a44087810e076265fc127066d32f665981d898db23e41ef8b12906b05746368834936338d428a89b0997712cc3a94cb98db21e4c3024c8d82be32324a9c953148932ce117822b04c113de20384f6825b06cc09643f581d20fd22a3ce530a8d2c9e5938e42996306d42fd4cab8bda17ac41b4635949218d44b68750994f06c40d78604994b0f741d54ca3827604fc342404380e6010a650c5c1112d2ea60a68ba8993b09a405646e18ef61b843b543d5895a0f5264dc61b0dae305a648c7930589323e13480aa990f265c3a9495f8436321a31fc63f12bd29a62648a690aae32360ad824899130f5c3054c87823216823f9c15d04fe1fca642c6e50ef6320e3b58ad30e55320665f82f0989320146244c7385de31ca27eca3f0f2613f263fc5c50e3531f64b88b64898b13145254c7b947a2f045dd4c799b1a1f4a63ac5050cb631d263bc69d1aad31d635686c698e7186c60b4c71919623242364c6f9ad61a743d5419d92ee298c0ce4c6d95aa1caa2e3c3c307510a6614c82810b8d1b4e1dc86d298d7171444e4c3f865230fa58ec2850485) (q (ReplayFast.packedGroup 6 0x20bc4b2473d8de21cf23dfc51717ba0dea1e5c3cb0f7d193e523887b10fe2382103c64f040e2ba20a0c14110a12c2e51f87930b8a335a579ca4b0982155a576c5c511da0f6a572c26f112616f439040ab81f202aa551c87d19410d2e1a58a4c8223096c2cd8110951b291c03c850312991a2e31c868a95032934510887b105929d6262849894771dec5148bda94571bc4574413786ea04da387cb3b1495143e4c9870e88df1dec4ed4469961611a42378a7c827b2e5409e44bd947e1e5c2f4850e844f32cc1138cb3044a12f2113c4bd044e09822bcc66b0aad05e657986cc82b305e42bc815904dd189e4838626942718e467549c987ee1b424d6cae50cfd26561e88d36822f045c33e80210b6d01560898017181e140402a496b947e23dc5d448fb8f222ca2208cc0f082207da469c71d02fe1c5238fca4b02aa1aaa38bc71f13921c5a463c3bf134d228e4b88b5690a71b5441947df8fbe229445043398b021b0419c47a7951e291a3cdc8f70fce258c44b83730b8228b45da4615836206ec30a4607947e171447687930bd2181a3c0ca3f0b1a23dc3cf85c50c051d8e0d78a2a8eab0f8c53e447b88f629f212ec25d0ef916b612d87e1176d15c652584131055153636e8003123d10161428791080909ae25984c5093101d60db8966806b00d452687670b5a01d452e8885126628f203ac155098e292451386ab006a29342a687a70eba1d543b18a3d077e09ac2b88a3d077e29241fb84a9022e16dc01082bb173e01d42838a6b1a121b422b8c9ff147e18842c688f70b8a00043f088810d66228c38d8571027e080c44945ad806a29344ff87a70eba1d9c2f4887b1732348c51f8a3d062e103428b88ff150200841df85b68a9b15342f48b7b147d153651e885f025e259a2a2c03113de030c3fe436b8a9a2932193c80f168500d601a85ed147a2df201ac0350bd628f45be4035864e00d4203875d0ec628f42a2825b0fc216b43f087c3145a1e6c0a3836b11c116b65be8ab715460afc5db45458c4e2cc408e8b58864f101c52484a902aa124a01aca3d080e00d453d81bb0a4628fc2a285e50bc2203c524835d0b5900d65c884c70eba1d543b18155006a101c0aa832709bd00d652486ab03aa2df42038a4909fe1e9c254867d05020554355825911d62a8c62b8034864f096420384c70eba1d543b18b7d0f6e17ac2f68aa3101e293c52281af03aa315c07e8545140e1e0439b8b7e82232c445614035949213fc2548a45079a00f415e8111006a0c9a21dca6316a610ea406c07911611e9e51e8037077e169a2a6c80f13da15323c0c97d11f624da263c155098e12a4677467d822e2a02263ca47098e19f451e4771932a33da33ec8cb06c224ca195c993065517fe3668af30ee1131e51e84c70bfe0d7449945ff8bd228fc3f98a3c898f29243b38a5c897b12f42638a568aff19346684571947a284c0c3434590b625aa190c2bb054a0de216ec8f709b10a7e51e82550eed04862b8857f053d042e4758121101a21ec16e88d31442290c0858a4501da03542c58907053e28f45d38255065d0b7645e858b05ba04844068781053e1e9c33e42dd9496162c475880d021604841e78a450fce0c842ff8a4502ce0a7c51e8255068a0b722ffc87b151a17fc51e478181aa03b4483467d879e1e0434c8bad148d19be0d88a3a8bff2d5c12a866f053e0cbc1a2c079148d0cae53a8a4886432914406840d121e0cc45248167094e1d4c2c589a517260cac14f8a3d007e0c8209bc9fb118e2bb439c412190f623ac525810b148a048409b87e713f626b44d28345094e12cc2ff8a49121e2fe432689df0d6a105a1a2c10b148a04cc40688eb0fce292c2f689ad134a214c5c98345147a0f0c06e80ed141228fc595813704e619f4047888b050a28924d6c0dd01da282451f85ed13b925061f288db988a37621f8c1b107e1042e08588d107dd042e085887b11d633fc525880d01da03744698a09026604dc51e8a3f134a23ac52187e710a6211c42d88551282103446d8625041609ba4a0ca4313f621ec695894111b626b451d4d2b8c4a082c1374cff917e0fba51dc4e30e7120762c58562821717b467f856f144221ec2f68a3b101a1f9c475881d021626944294cff81da03544434c2583621b940c344eb949a30942754a81949209842e78a8099d721a43404ce18f2215a2657ca4b0816155a5d2cba50ac126861ae8cf8873b16344d2839c89db268427648ff949212a408b45b7947a0cdc657826089db23fc276418784c6061a2d9c5b30b6e16c2663ca4915522a945e147b98f722932648c4bf08bd319e0ca81850e2d31960828103142227ac51f4a9183220614304433591f20cd420a42e385c6319415782b318822a4463344f3957213ca60fcd2b14790c3e187807a90db0374436424d849a307a614c3df11f21f9c20a4969834e25a2541c407150502960528a4485ef0bdc6144b8781ba2e1a5cecc8d1739321617b8cfe962b331c5264a6994d2292a397c8eb162908ee11d872e990706d46754ac392222b0a626cc8514852f0e6708a4889ef13dc5264ba9992228fa5a6cba9149513ee1e884fa96032f0c51e46ff989a29322ffc4b114951516526854509cd1536526873d16021bfa25ac54d14990cee338833a84d709ac25a4403850a17fa084c403021118263048a3e8a83) (ReplayFast.packedGroup 6 0x2f4c508829a89e7327c00587bd0f761ab46458c9688cb291c1ae8d34881f0fdc207442b8fce34ea1e9c6710f2e0e721c1cced14890cee5f3861d17c904ae1af812a840b28f41e9877683a32ae46ba86d48273269435a40e781ce28f2099c0131905039e4d2820514960cec3f385f713f610ac23284a7148a167c0998c8d13ae039c09c88f9118a30f45234139912e18fc0b78a2c826727ec2fb8a4b0fce0cec1ff8205085611942538a450b3e04cc51f8001068e2bf41d388f9070630a2099c5e111ee2da45168897000217d453440e78cce190c35e87910d76163451f86bd0cce190c4fd85f714961f9c19d813908ca12cc2cf87910d761634099858f08560ffc35287430a021e8c0e881c90d0a0a1c08481a7007e0b543698b9d01ce00441a386790a4213ca3d1c3ff13be0dd43778ba512d11a96321868703a21fcc4ef89cd13aa1caa2cfc66717f6292c19d8465094e29143f38205085627ec3cd8a3f0b3e23e44628c3d148d167e44b896302de0dcc51688511a55119652587e7040a10ac19d83ff13f611942cf8a45148e0efc1ae872f12c620ac61986a50cce2fea352c9370f36268451f459f8676291c27f835d1559119610286a516fa291a215c87b0f4d0e0e44b813302de096a09cc59f070604e447c8c3d148d04e6525833b07fe167c1c189a5095208143f385f713f6225c0b781390fce27ec2cf889702de0e0c102833b149617dc51684648273291409c842a8c930f0c1d5459f840a221443d8881088a2da45238133134a28fc6218bb118522912232c3ff08ca0ffc2cf890d0f5911963f3889702de269425488470266096c215c00110ea124a1c1c33b149608141ff85f713f628842f485eb0bda23ac57e86a50f4628fc1ba8001070606c43728187148d0e0e54d84a910ea29d415f87e70a2e24ec1c18d6913ee190c31f4205840a2df4523420588ca292c19d83ff13f621ec10585fd119e22fc2158d0f040918fe0a0893e88571bec21581610ac110ae48e863e840b29141b9882b096635443668205085511964fd891d0df60cec49c8b83149603ec07783ff1ae226944368649147e04744ef8465126a074421b84a7148a291c5be89a10f6e082c6a7493994422df4523413996d2096c51f813902662d54423433b867628845be8a46921b2e8448647c1934a2e3c16d826e86770cec5248a4706ba0efc4c98079148a0b8443d8d251aee283a19dca49121e27ec52380791af617ac2f6887b041617f456083bf0a060cec4bc8d7715fa1a943d187c10f8a2ad41bc84e5054a0e4c1308adb0512021449c826f04d228cc333814e867721ec2f685eb14921f9c5228d01067632aa6bdca4716f935de317833a95f301e42818d7680af29245228a47057a0d7402b42d585aa23e457c4d7783662afa5c1cb83148d35d652282bd063517de52385f711d61f9c2fb887b001a004c18c89fb112e172465845f7801a004c4b345f58bee17d44234d7195a617845b48887073935a65248a751ad135be0ec8d6d845a1c726b4c96508ca10e2555c7450d9a0afc555457f934a1e442bf4c51934a3142693cd271491028e051843088cf149c2334d678042006412a85a900e60684364476d949a0c64470441382ba059c306411f9496130c5a6410d821a047c209876c9acb26e4333877b05b209bc2bb83e10d06047425984309ac7040407e87910c9a2caa6aec03f007a1a026adc5c511da225a6acc72b15aa18126a9c4a9029a1b426a8c4b3094e1dca46dcda70f5e236a155c2ab147905060a088469a9f200462b46d384d21b4c51e4a97952e30524e4c4c31391076e03c81da9a9b22145264d4b8026003419482e09a7b34f45254d498a062fbe20384f08f5330545f78bd90f5133466688a469a6b291c1e68d349a8f291c6688c0e9a8b292c0b285669a8300bc1244bab8b2e2eaa69bc2cf14e134c63cf86470cb934ae4d08a469a4729344418a5c9a4328fc47682c4935b0efc1bd477d93f634522caca45132624c2038ca4700e216523a5c9ad0d090ef6524862f0e961f0c12d42658a2209941de877c99ff1b542cf4cf786ea2932677c9ff089a1ce256ecb8f15ba1ad2673c2690ef61bda66bc3df06ba0eca1d2c64707491d6e25d875a99a30f345464ca187da123263fc079188b039401b80b68ec71d8c52145938b1a1e7c2c94bb993fe31fa5c6c40d0abd2d561e18bbc95d7038c5c6409b948a00f425883c3013521be521848f10dd29fe0aa855091bf314c36b8bb68c231dac60c45df8c22177a444c6b7195a21663738c9e90af12e425f8a568b6722242d947cf91be195226ec40d140e137425a47cd9772292a396cd41123d11863f38aea881f0b34230845a825b103c09646a9877e0ea20fec7cd0f9e2f646bb41f594fe28fa06cc1f503fa0362306c9a516a90c1e17783068b27171447b860c8477216442b823b0b261cb2103ca07040d05e60bc86a8984306bc5214bb798b6305a507c7c515f9077e03c81df16fe283a5dac90f19cd257e289895e8e631e443984bad8bd617b435285ac974f01bc26a417f82fe06242994b95947a34843bb4b93898a130c33386b284db09b413d8a5696b30a5c21f4b4394861e5c2b447d791d61f8444b47178f3e171438b47c18fae1f045db4b3b995a330a319c6410c652cc66b5869d18410b1651f879f05892cae3338cd09653))) (q (q (ReplayFast.packedGroup 6 0x1a6e34d8aa086972934203834a93870d744e14b019b4e311a4e1c4ff13852b8600b8c3e8a0f30544bc44398a0e10e2146c51f07c60a3246dcc5911b52b6e6e783911ba12b566af88c680af29241ff8a45094e015a561cc0918610a3e267828e918f25a446349119abe2ce44b489108cef292c2038676828f1ffc0a3473b91ea1cea0fac79703e92b0652485cf09cd1a9e36086a6957b1dac3768c8a91b7311c51889948de71b5c60488da8af72ad452483ff02ca290c012866b157a28f452386f3077e1e4466c8c9d0af62b5465348db8dae332c46d86ec8ae715cc4a148db9916112a1f2c8db07c92af60b28a43144200945fa8a47147a28a41df8c9c956b05945218ab5149a28845fa4ab993262d7c4dc8ce304dd103e260840e956b009451e8a4714520efc64e480795522e7a3f7c0790fdd05465258013001e05444034327864e2932556c61d19161daa49fcd5f127d2a965268c0f0dfd2a8e0a6818e9537332c36b8c410c8a1bb254cc9b904de15dc3a5450f8a1e2922549c4a91525104e2098a469527055c5204a7f8cce2fea53ac77b19f529a647b89b480af29145248a4709fe0eec02b49b391ee26ca32ccd610cb1294631a859694770f0c1d44a39850a1bda519ca430dca2d3a229c453157a115a509ca3f11da17a43c98b6e810f022c04341478f86051a4adce43130639124acc4b10939255626087528cc329342228a5c869f0d3c59143fd949209241fe81130cc1244e36b8c4b180d24466ed8dc7118f311c4ca8bd91ae522e651f83df15c1222e4f08a3e907309a43bd82408edb0594022464f823a18e452484ff178917ee33885d689ef28f41df85a689cf29241fb8434815302e405442ef85de305c5978a93060d136e5b6809708a5131e36c8a98889f01e4463444b9862250c49c84478ae6275a209c3bf10350f1e1bf802914dd0e9e60b819305390c462898b74846b130422d41679496130c68840df9326131a05fc64f0b8602fc525895912aa20e406f84c1185d037e4888913017e292c487840d062224045218afd0aae056c41c80df147e059c643857904e6193c52381f71a722dac1d3844f055220a416583cf117a22e415f8a4506a616f411a857519b2165401484ab18390e9e13981f71a72113c1548829057e0d22188c8391496243c20685570622058c52382730ed90c46489891118a2290a0b3c90f149a0d7452340df8c9e171205fc64f02ce02fc52189131222035406f8c5082cf170c41c40df84e6292c4878a4d0c9e17242068ba50ac220ac1d4815b09660f1c0fb844f01be0aa459e8c0f0bf628f206fc2bf062229142ba84d0817f243c525864f0b8620e41398a4d081a24044898955122231442c580df02ce104c0b1888b147e0d0c14283a9074e02fc1f18c29148a06bc27b84470dee28cc3a940df881a243c5268557089624040d7890f149a193c4ad891312aa244420684e701be170c41c8c5109b6162c5094a3389422cda509c28508810fd618c895681530bcc05483f492af148c0d38d488c9f243c526864f148e0d741d483bf1479193e5098a4312ae103432784609427243c52689571426118443f8a470a0613aa263c575098d1dce11d87729427243c526895712b606c40d389d4941f21f423049f791d6353a4ebcc9f180d27563c88714939b10dc552843281cf290c07386f108d90a7614e8c17165e2a4c62549c98cf2237a4e3cc410dae31ca4d7c6d7181105263d98148853719e414d49959b1e2e6a4bccd8f177d1f4e6c787d283fb2d440fe496996a235e2402c80503f924fe4028d7885e33304178493999822ff2171c2e3192d24d61718c9880170b8c00542af855e325a486c2af193123ee157800a8cab294432a461b94a23252177c2ef0c35195e1778656853b0a7430d4835896613143a9433f867e29122bfc6670afd05860b0883490db33bc5264137826e2932403ccff14950ef61de874e86430c8452345ad978e16b2208c8fb14850c3e2088a4c85ef0bdc187410d82b604323ebcd5314950e9633283a48eb71d6c52547a79392292a3d1c8790fad05e60bc8a448b67178c2d94743976a2932369c269147512ae2558a3c8d7721ec3d3432b8656292235bc26713291ad668a8a4c8d4b1bd45c3466f91da2a8a308c40d0cdd01560078054866b131419a45f18fce18fa17fca3f17a6284417f459f8cce26e43454521900e21e456144f3900228e2263c77b14251146362868285a717c44e341498f7605220e3c25914fd052630882d2823f047c15782ef0cad047e0058149023e322c27982fd0f9633340e384f30f96047c525887108a1071e64f859f098e292a0a4cc970f760bf43e58ccb0ed60bbc32b8c9b1a16237c620825916022f0417786570a4205244388a4a8293327c6568cc3196a26bc5a981c7175e0a6c0a48bd08cf30a7432b45f5948e0ca469a44c78bea19e43ce827f0d4a1fcc5268a2105de131a352cc7d17960254480467997a20a74263876711dd17d646f82b3149e3102263c77b1936310433384c71871114633c8c990d4632542fa8b7b05de11422facbd1053a293c22844f3823e17d42798a4b0cf321c446f86790cae310462a829c823f332c17e85f505de195c64d88df1882047a33cc2b311bd187664f86ad167517de36c80ef0cda18b45c345f5801632643dd459f993232b435b4521947e) (ReplayFast.packedGroup 6 0x1f52351c7d30fa9186e30d86a292f3302435147a98f5225e2593c7a91b6126be60a8db086af0d5c51e493b8a2e24ec59344998932292a0cec9af033917462e88a4898731b6461c43239956292a10dc3230435260e2038982994f32bc52546c58d8a29325dfcca714952b865df8a4285ff0bfc51f8bd31422186a266c01115c10a36266828c81bf03b406f49af832626ba685c3011891340660c81491891330e661825a99bf051c66f4cff949612c443a84ae9067292c1fb883299f7293444089150969066636081988cc7198c4274cef949a1b7c68942c58b0e0b12676cadd0c6609ba671ca4d13fe1b7c5824ce18562274a0c9c1931361260e52683f7105a260c5244cd9949a27b4407837c965327fc3f389a5121e19346058b289987191c29c4b05949a2c1439c46b98322191c35c4caf89820fdc3d64b6584fe2d92650c15b195d2c16582870293a70d6c4e947af994229322dccda70f5d041608286df0b712d565aa86dc97df16f4393871889eb13d428c8bee98732814326879115c916e6326879f0b7112ee2d28a4884db12ec24f8752849f09b41278a569283145471147af8f5e2502173c2e7187133064438c70995b23e41ef863e992720cc1fb8a4a98870ca41dd83b2966323dc4408b309583291c15e8cac910729241fb88248d8b1bf4441873889d327fc2228477188506662c18198876b0f641da438f89d22932117c87b13fe31aa094c0230d8a04a204fc077045e0e3c04f444b9492129c56042a1991631041778c930542322c36b844a8a1b28ec28646f58de21a3219eca2107be152a191ca45094e0ae419e8322891b03bc37a848c996f06bc37f4cad877601c2655ca710ab1296e6338a5a8423084452c4b1d87be152a1dac3b507652ba60d881a715d10da61b483671a792636292898d14b1231e6b088c6888f1bd469842f19902111c1784a97952e36ba09cc5850c9a04e4654866b163932a64d2864d0881329e0b18cae965f290c0b28242861b292471285150619172e0ca87208933172c42b8498833b067436b8b2e95eb2c1c3fc85a51c6911de08280fd13fe11142de891915ea11da64dc3d9075501c6523835f00e1326632689a50b1a1e7c2204c9793fe26943f3864d06ea2592605c5850ac61eda5cdc23b0b861c620cecc9f1952250c0ce844a9363195c46f49379736302a233c8f7126d0f761ee8466861b38a472589b109f20c3464ac53f05e9321e5d189c08ba31b740018dcf008e0db42e84bb593fe2ed2641cc35148d19be16b826e8287050c3374c7d92961c625fdc8b303e12c4e0b087628cff0e345fd413f93e62c4a07bc47301ee11aa09dc13f027619fa1c4cdcf07123742639c16d0e192ace1c2838b14ad26ce0728ab282c3292c0b08a491366130c1fb88dc936731cc376429b8fce26ca0c9c29d03260a6a639ca4b02c229245238c7306b60d7c64684c30ab131ce4998a4698b714fc17a4c558a2a2c1a61ece29187931266b587d118ee2012621c3db04dd2cc63f089b48fef29146aa8b3086070c0c3fb4b07960e1fda61ecb071c7930e66e48ddc8fdb371c3f648fb9b8e37723dec8fb0f791ece3d987bc8f7723ec3dd400b80161eea176ce7d05d913e673e84f88a7f39f429f4c339cfe0bb244ace7f0a7d1d865108a4c80a300440068c8d112a014401647598eb21d822cfc77b0b3d256e4ad8a429863350c5254c2f8026259a614cce114852a4e5498a4a83eb07d451f47ef8fde291a06fc0d501bd09e613c8a4292ab2554525462781de03ec3134ba5974a292a520c35b105127366ac8a42898f273452444af9482292a0d9c4c7148504360d9810c84cb12bc13245b38dd616ca352c0ef0d49236e46d87d68c370bbc30d4c178966108a606c255089d020e1af808297fb1b5c64244e9835e13a20b0c16114950a6e14d8c1697f722b460947138e261c4463447eb8a921faa304ca3f0b8a18225cdca451aaa2e6a49bc345126d276e47b84148fe7269c4ed416790020ea20b0c167148e0efc0b083a916fa0d8452e41619a321b643bd879102c215820b3ca470fe629344f689ff0986059c442835f06b612d4646840d0aad059e523816712651fce0b38a4716f9059e68c88c302ce1fcc376416782ce12923f9c7f31a312f162c784a49663357c5988dae977f17a43c9876e8dc32bf43704bb58b86225a286cb550e59129651f85e917510c6e52282bd06350f46252850d04bb0f4412e4b27857e10ca2dcc8930b71256e44386928cef2c9c4ad82d70ced2ec66aa8a451ad61a746244b9f9782154a5cdcd5f166113ee25784fa8fbb28b43ee4b2b8c862caa3eec3730fba09ba3ebcd6b18b21f5a5c3c2bf18192a5e6b08d73152d2e0e524850115512dbe65b873319692db60118021069d2d5607e80ff10d52d46082810710d528ee00c801b069d1df6526890f0ef9260e526888306d51f5e6238c7715a91a6e52584c307ee1f5a18cca4703660c646a346779c8639145938a551306183a0b3ca4b0d36291433b8a4702be059c18c8a3d1476292c33b815d0dd92d3e261814d03152566261840712b1283e50285c3141d270e3f4841a8d37270c3bd863913261a6a4e1ca4b0986101c3d64959829a25621fcc3f913852cde526890f088a1df2597cc310ae52c8e3d48dae874f316c1d347618ec215f4434498d931a1a0a550c6e51499)) (q (ReplayFast.packedGroup 6 0x64413788391a1a04ea214c3bf19ae222c61d442793722b1a191cc0311f505fe0bf8a4b09822efc52686e5163a01bc5408ab515e505fe3338a4d14961aec2608bbf0dca28fc3cb89e1185e30d42a5801102ca23e41918af30f9a2924206882d19a627b468d84b50ece287450b86c30d7e26e421484cf0b7605fc2aa85de87f7103426f4175937e05d438643d78fce27ec4d2881d0783111431f439b94921dec12a8391877e01e43f9426d84da292a1b5cd2b14950a7e4a38b5518f10836522820d149503862a889330a9630bc442835b11f2158c26988fd0b1e172451f80e1047e34ea106c1d10e1d06e60b1816512cd050e3c6872681f7291c47689fb10f619ac0a1816302ca0ca407d827503722e9c1cd8d04828729244c789930b661e0c1e040fb82ca1b540a1406f865233e2032ca4b094212e43a940079496071c5228297148e21ec2608bbf147e23b433480071496130413d8a4707a20fdc1fd83230ea60d7c0dc806f00ca283446c87690b920f5c22f89c10722270c11a4007949227b431c8993130a19ac07d8783117e234446785e3053e282c40785230dd2213c4f1874f000e083214fc66910f627b431c8993053e264c3348a4b09822efc52383bf0cd605943c1832906d60fdc1fd83230ea601bc213436b932618e44f6887b149620841b589d308120b3c2d982bf0a650a7e2b285370dd60daa07dca49132628fc33488ed0cd61e0c07d8409149218e44f689d3059e0afc2d582350a1e263440740fb9492264c31c89ed14e20a7c13a80fa930b09542a84533846a261428744f584f6292c0dd835d05a2236427a8c8914190a7e51f8a49077e0594538832904ea01bc032880f0cc60a7c2e48d1b16ee14ca410ca4913da292c1b582750dd629c42b2436b949227b41b540c5818a295a20aca4b106a343420a816514e21fa419488208cdf183c33749f98dbe27fc5f78a3f0f3e23b4651847893172ecc4d1898a931f148468245e78e5a29e2162ca3f0dbe27fc4768cd90bce0b1207dc0fb141526362d989849317141c63c86571a852606684877692c3294c64f400993f226a4004492d93fe23ac43d87db08362ed45e34921881a18e44dc8685106a2484676491393161b0c342443997da28fa10aca49192210e442b4211842a084220dc7db15f50d662dd83590835227e2628adc86731e7c69883388fe31b7c4498bb88f1b24543c6478f809e1f2232dcc411225169651f8bd31422196a2a3cc150a8e169471a898e8c3b24d430e897914a61fc23c1c5770d8224b42784731989615ca29cca490cce1b742a685770d8204643418463182d0a8e3bd86e510f627fc39885eb0545001e2dd89f90dd2199429c8639080e2e244b087e91302227c26787830d7e1e3c003467d81ca038c33e459f8aee167a0f2c1e504aa28e2391c72314951e6e51f88f118c11d7e0d8875f03850fc632083f081ff041c08180ff0f3e30ca393c9930e4e198a3c6c993101e1c9e483857517f1198e331825a8e4713042ab44ff93fe2bb2278c57719910d963cf89c4868f13041fb81bb09fe148c278834706ca0c8a19cc33904dd14a63c685288b032f4c6a443f18e4a095423a414394e2000415a81431a090b6e4d282db0f350b0e5178a3f0e4e16f45f782c307e10ba608e8a9885931b7c5f7879f0b8a23b45dc8aed08f21c8c39482c9137216042bb85a30c2e0b5c4c68ad705d122ee36f8a1b142a2c0c5228a3f0b8a23b45dc8d5b087a0b2445d86229a9327246298c410dae312c2414d439672345657784ba91bb237452348fb91f63452589ca0f02160dd246ecd4f1a92292c2618b13126623741b08d429a9f29246784d499a9e2c4c6a44d4f9492292c0ae84c30ab10dae1b586e914153526526887b1a7a10344804d47949a21ec6714d43881a34f209bca4d10f6283c08581369a8326e42bb85a29a7b29344ff8cee94e701e40e6802914e534ee0538b089a2b317468a4d3192da18ca695c3ff0e1d0da6203835109820da2129ca4304a605541204d2594e2154268ac2fb09772f2458384ba992b35045ce4c5b995e1b1a3d0cb391802316a27cc5491b86251c5778a7918ba0c0e61e83028977305427c8c9486070c0c28a84ba872f1e841cb429395621fe41768d150525316e6e18a7906163492181c30318b5349655887f905da0bd468ac53f128330542a38941131d316e1768c1518b5344636b85729a1f2ce4661cbc91829002e171800a93af24d40054939874e24d2094c119003e006c2e781288ae72b0c2b989d7127132be5b68a3b02a5015602a8260861336ec1844c7998f20b9a184c9af05ce370c1844c779ad61a8c3ea8b2398ee268a564cd6b180a32ba162c2c5147d2a5e32c8b22873717241cd46259ad62a5a16dc62515920b6a1fac12f07e932be2838c770f5132ae4d78c77164d31e66d38c009867224c13786410e41195e6dd87d28c37195c0c9890d0c36306456a82e718021b5c282865897fb2b0c17846f5964a330a265c657032624343dd861b0f963064402854917fa2b520cecc8b033a0a82094c01b003e04a2082c0fd020912365218a210de90f7652680dd091909ee265827b07b930be0068c2e874f272433c83a68a8f39342a344f99c9613e260ace4b0a8d25a66b089689813394c61942ed9ca60bb23f6cc790fd91f4e3e987ec8a9315243f647d598f2) (ReplayFast.packedGroup 6 0x4f41448725138a0b6438c828504d2172467384ab03820b2c19b82610a9e009c3fe413791ba03443358137138a0a141cf413791ba292c0688a450c9e101c02b8909125a04dc13789b915ba20d4342825500f20cba09ec66b080e04ee4fb826f106a1e0a09bc9ff0dbe2a0c5f740d191ba314c62082b30dae2edc49a813d19322f4c625897913ae1ab451f8137032232041808c4901a2199c3c88ca90b1626944ae8a4d0bee29fc6b58dbb18721b7459b8b51125a38946f181b91aaa2ecc3ea8aef178204ec4d1850718f22ce41818a791b86369c600414391ce1f7a09bca47027a04dc0bb413d948e03440a181cd029e35546b588dd18a6310415986d7176e292c49a8a4d148a073c44486ad027a2f4c0c88c810d3a275c3e587d11bc638d41cd851503ca1dec12a839083cb38944c58bc10275064642c8d48827b27fc36f8a4b11ba2cc41cd83f7027a2214499413d91ee171453f86670f220f6c63481f90cce1e440c88c3303ca04f20fcc59316d2191c3538ae483cb09ac3c141cf8dbe28fc4778b310c961d9c310898309bd053e52689ff11ba29fc3bd86670dbe292c5e58649095e221447c84b3094e292452e863913da1d9c0a784d311de1b9c5f741cd948e292c0b1816512ce050e46e80d114fe1e4452686df18a6310415986d7176e275c49a8d6b0d5a292c4f08a2118f622445e089790bda17ac46582ff064e20b46408a49060231240a180d1046e292c0b181650f22293436f8a21112217ac46585ed064e1dec4168667062e291c194844f0e1634bc259868082871c3c5228d550d3a2ecc09d89a30a0e292428a8e251c6a1dec5258dbb0fa6291c6d385390645050652286df13fe2fbc1b989f709b209ac311413b85fe28fc61b88590b49038652484a7057a067c1f340d191ba314c62082b30dae2edc4eb86ad199a04ec60c83011892034464c8a3f17a6050c0a080e1028205dc52340e1948e35ac62c81b9148a1a746aa89a30a0e36ec3e98de30c9a29344fe86df1496302c63c8b39061603841618b291c4a0c0c522869d1b4e30046e18a790dba1c9412a8474837329345258331179622142578d3d102905de52581b8828303440bb8a4d0a7a269432689fd0dbe283c3f388eb125a2f1c0a0889304aa11d20bbca47026f237432689a50cd614a4525816302ca29341cb853d077e0ca452689fd0dbe283c09b87e70e5e21ec5898bc7142a259467e8851072a08420a1cccd128625846a440d181a2291a09dc2b3176e1872090ca3f11de04ec59886651411034646e8c5318820acc36b8bb713ae333452580d107ee050c3878d5505fa35ac522869d0fa2048471283bf0a2a38d449a86ad09be05dc4448c19039a23746668e3501a214540908e2514960fdc0a1870f148a355426f81770f6e29344ff86df10f6073c525855907a20fdc140896317de1fa411f82790aa207fc0fc825108aa32442e783b500820ca20e7c9f70e4a190412a8474839b378c1d4854b13160d6c4a188a3165e294c06b8c9f0b0105de6298c4105661b5c5db89d705fa35ac34e87d1149a27fc36f8935147e2f44598879f0b1a17146258bc10882276c07f89790c8e1f6c60c843913d6378c642898a8287292c1df816502c60ca439788dd0cd6048452689ff01a20fdc36f896710f604ec0a18a4502ce106c0bb808313721c2c3848ac682ef237452583bf02ca058c194872f149a259c43d89ff0cd604ec0688121028629140b3841b07ee1b7c38188bd120609542898a5317de09bc3d8828914e60792041c16502c60ca44b18bef0fd2020c0bb4143949605940b1832911ba2934335896702760ed41e883f7094e0af43a9821504a209c437b81cd110504ee43d89ff147e1e044778b310f3e08bc1b28aed0d722822090ca4b01a20fdc090870f0276291452689ed077e27fc36f84df0f6e12844928633028629340a388dd14a6133a0a1c3a90a960d6c4518b2f018e0dda09dc0d10242292c1fb870f147e2934598890911de282436f89ff0b8a03fc2c68781148a15642a583350fb62ddc2384121949a24241df89ff01a21b7c525816502c60ca409d8121149a04ec52583bf02ca058c194872f13da27fc36f88dd1796129c25089ab122a24945298633099d0486522816702420ad4209413b9496058c0b28909147e23bc5988a0912cd04861df8147132619ac0b18a710f060ca413a80830e5e050c12d8bef0b160fa2060c0c1016d034652588dd0276048452689ff149227b431c86df148e1edc0688a47077e29344ff89ed11ba242436f8a4b0cd605940b1823312ce0df44968a53039e2fbc4d3892081a312bc2598a5317de0fc4250840d122a137c267854b12660d841ad84d315ba241c2e18719048625c438080d1085e00b2269c26f0fb607ec50044cf949a1b7c4ff8bef1212351c4968a1514362334137858515ba212c483886310ce170c63e44a1949a1cfc1be845f910a24ca09dca4d147e2cc4524890911de282436f89ff0b8a03fc47b8781148e24cc1b083db16ee11c2090ca49027629344ff86df148e294c0f28bef16ae0efc52689ff13da237448486df149619ac0b2816312ce0ca41be8d47125a2d9c468826f1242048401f8cd9161e09542da413b948e293436f8a3f13fe171407f8b31121223bc50488f70f3e1e0431c8a4b126630bc1b0835b19de31a41ed8a71081a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc214bc8a314850a5652382b50825022604481d8850303a41e480b684f32dbc4bb8bdf06e615dc3608c2284d706ac5ed425199161b5c178423f8cce2b7211bcc8b0cf20abc4e4876b18a6310436b8c4b17f908ce33c82af0f762924712851511f618dc685876b13920a7434d8c40810735ac041422f926628f210ac6d70ae507a60f485a284271ef43dd86ad19160aba055c0370155020e6aa87d1010508465218a170efe2c820fac8e9042607d2106c07301c61dda0fcc65f089505e61b9817883cb0efc3bb419d947e28445dd8bd3033a32140698c5283a30a143c886f682c3291c1df87ee81a7001c0b08a42818b033c06980c4839f291c0e08b7c839b04044c9859e838f15dc23741c38a2a30520e0c0070dd90646602819083771b8452141b991b62f6462341918a0e1ac43d4417f8faa28c4351417798a6196a047c08f02ee0e64522417782fe293452489ed148e023c0bb8885000e290c372877b13fe0c5c2fd8c2919f60cf45b48a3e811f2914525808f094e291c18d819102ee0d7c19481d1041a017c4124191800e290c0bf8177149a221431c877b0cce023c5258a45148e2a1c6ae89271a79023e0c88a47149629140bb8ab7011e0d7c67f419182fe293452489ed1ad605dc442800714861b946ab816118a6332c62086d70ef60acc5db89350d5a27fc2fd8d3d14fe30a467d8b69178231ec51f8bd305fe25e46408943134628445e08007148605840bf8177149a221452481911bc61dec3338c410efa38d47118dbb1aae29146298ccb148e369c03c8ad509960a7c5778b3917922bd417682f50a7e30544d989228323290c52686e514422b6419385eb0db505fe0bb835d148d05de522817707860ea20bbc0070dd9059e3398b32827b281409e414f84e20a520a0cc05152e1ac4600413d947e17a45854105877e30d45b0803113de0eac51f858f11f2171430183db16ee1ff207fc87b15fa13ca07dc25117a903463f388470b1614f44fd83c080af21ec22f403591f223ac3244007806a001c02b8a4d1342291a003c057149a001c5258035147e28bc30a836880af034402b80350d76001c524890f1a7a268452340d1947e23740038a2f149600d435d84c1177e034465383990ab229140b280fb190503460828a4b149202fc69e82d10ace12cc3358d1b0671001e00386410e4a292c01a84c1177e03440038a4b006a13045df80ff147e04f42ac816500de291a09ec9ff006a1aec36f8a4913da04f401a800701fe28fc52584c1177e05940378a46827b159c4a88af281a329342038d450686034438b8a3f1342291a07fc9ff0dbe171407f4007806a001c09e8007006a015c0a089a1148d050652580350d76001c2608bbf149234f42068af302ca01bc523413d949a26845234057806a292c2608bbf0ab205940378a46800f292c01a84c1177e015c2ac8165027a292c01a84c100ae156433583f7194e0e645228cbb0f06059451f879f0d76291c0038347187613fc3f8400793fe292c01a86bb0dbe28fc2e2879f09822efc52383bf02fe0ca44b38cbd000e04da09eca4d06860e3a09bc91908f1015e01a8a49026e292c01a84c1177e059402b8a4d0686101c4708a46826f159c5798a4d081a1b7c35d89ff1a25034652681bb0695015e5248a4b02aa18e433581371492034402b8a46826f292c01a82d1096628fc2e28a47187610a44fc84f5000d015e36f89ff17de292c01a86bb1a7a10342608ce3198a059451f879f177e0efc194896700ae2d9c45d40d19492292c0b28155006a13045df8a4702fe259c003805782ca33841968a7104ea0b1201aca47026e292c0048057006a03444778a7b18bd04de52580d106ba101c47083bf01a20d745258b4b0012293c522815500ae00d4477816714f6101c36c89ff17de315c26f40d1948e034402b813718bd04ee4978a4481a3291c06880091496055425484ae81a300245278a45026e292c0aa8a4d00ae292401a86d913fe2fbc4f685fb04b2101409d80d1126628b444285c30b621c1c38d413b8db2292c5408d1911c6292209bca4b0012015c01a88ef02aa096425784a91492346403a85450a95015e52580090386308402b40d18f6e12841fd8c5680af015c52340839346034202bca4d149600240e181b113a2071c5278a4502aa09641df8057010620041d584af018e060403c80b68107292c0048259149e29140e381c30362293402b89ff17de05542028ad101061eda068ca450d3a18dc5d889470f41020e1df8a4506e6292c62b84d9098a2b343ed83e9137215dc2d180eb05561ff40188181168a1b4202bc9ff17de292c0aa840515a228fc3c088f70cba111c2e28bb90e52015c40184af09d2060430c87fc80af23dc2c684670f6a0fa44d4871f0d3e1a442bb8617070e0b5c52489990d150026523800901a20d744994009948e034465b8057148a200447588dd001229fc3c886d901a2292c2038a2110f627fc1cd889108360fe445f8919027a050202bca47026e292c47588dd001229fc33387910db203442038a21024221ec4ff88910bda233c151841b1492015c1b58083027504de65b80d0801300245234027913e1d4a004c009196e0342004c0d1161a291c0688b7d01a2292c0b1816506860efc5a588dd0cd627fc36f840710f6048409b88010836294c5f78027052e21ec00482c8804f) (q (ReplayFast.packedGroup 6 0x291c37f835d0a0606c409f422d947a17a451f814b00e6291c5528c628307098c0a68a45013612c41e1803d0cbe00e440f818304c104de1ab874680e7053451e887b144227fc378813700e622fc46785eb0bda08b40a684a90f4d08b65248d19101e291c1608be9077e13dc3df8771170d01ce51e8073147e04dc06982630462291c51e80d3008621ec510813700e628fc68c8aff080e1bc44ff826306ba140c27981e515ee0cdc1518127010e08b422c42319492046c25483f7092a2a8c0518975144221ec13184f3079e291c2db8079010d01ce510804300e6292468c86f100b227fc51586a10d1901ce02186f10f262ee4510887b147a034c131811b09520fdc24a8aa300e6346457f897b03b22f34272823115ee15b2039c0d304c612a408d8aa307ee028c11881d900e633ca09bc0430de227fc1918a3f142623b43c981368647291451e83c3007a026c131814d15d6207c25b8a4912b23462021c043149222ba021c0430362069c526887b14422c144ff4043808628f40698263029a0c8c193814d0ac20cb2191c12f098604c42af8561149a21ec57f85ef0646291a196c7e7147a29343a1887b02161bec37e848f106e1f1417c43278d362922191c263077e217c014832904c2136c17884dc808728f406980190042098c00f80430a2e0c8c0a685608647293443d8a21171a1c1218dca3d077e291a051ca490952046c051897485ff28fc5e98a11032500ae015803b016d0bc65bc809d0f7d06be0d78a4d036227fc58242d98b7a27fc63442d793ca293212cc3570e89062612a8a47031217d211dc87b1499079e2538784832b1bc44ff8702831301e4135417b8cd6199c1204015947a024400a8a4d06ce33445264015948e004400a8091149a17343d6801709de2dac2e981b1153a130400080910022005452685cd02f6290c3d68a45140e09642628a43143e28642598989105621dc3c881d5139a13044fb88eb0b7a1c6448c8735031208ec0f38195116a266a12cc363098a005c3c88c6308922cf415f82590f22291440088eb143e28642de89190e3222d43b9425993ee25f455381be82f7024402c8a4c812328f45238a21148605545818017002201645b183bf13a22344194875f050a27fc04883bf002e004419483b300de24ac636409182f6103404887bf06f905ee3d684c51442290c5cb8a4502aa2d8c4ff89d1050a1d7c46188cd02f60d1409b417b94861adc003807904b2055400b8011147e27444b98283077e0ca41d983b5188a031c20484af0596126405b850b196605ec0ec4077948e01dc1c9837e826f21ec2e2813680bb0dfc014805d14dd0b4656a8c47195e30da164c5c518d62d6c44e4059947a001c0d78255148e0d7428183bf16fe01e4406847102c201641e34027984e009a162c0650ea90b0e32087330e390946561825081530bcc1ec80a8840f13142ab41eb943a26a4501873a83bb29344ff8ce880fb01f452641b7988e26545ec8b22832f09540db8a3f02c620c4142887103562d5c526827d121e065c3ae87670afa2da20cbca4d02c606ac5ab8a3f09da243c2c68a4711ee27ec3f38057114212d411181f513d2199c5fb41518ed6340203ec9ff0e7901ae144806b00fa28f4003807904aa22c40828a4a80fb01f451e4105947a1e4437889ff0a962c744998c2f0d7623e451f835b0b8a29c421e8767160a292429b407d949601f4442806b077e0ea2044cb450f5901f6035893313fe1bc4035807d0112065c51f85c504c60efc3c8828906be0d6c43a83ab020a054447c827d149210f444b81eb16d1065e131807913420ebc19e888517d22c14162840d010e25d2044c06b077e0b0c03583bf177a01ac3c8828913fe0b2403e866700d627fc2f085e516fa022403585e50bc2199c03c83bf0de20a242068375101e292423181190a26108c26384b3148a081c3f481dd110a065c1d6837f09e22eaa0eec6f1081a17842f28375101e292423182070fd229a2044c6bb096a145c04483f714922cc437a408980d60efc1d588f900f21e4437889ff15e602242e283db051200940598b770f0102264b3805f00c62b3c04481dc8593171435d843d11f2152a161cbbd147d081e2608207130d01f603583bf13fe01f42068a4b058606cc4e5833d075628fc47c85e10bca171444b8375101e1fa40f98a4904b61304231845b088d0b0e3c88a3280fb01ac5be806b077e1e4437889ff14962ef451f85c514660ea41d285e5110a2da41d582c311f2292444b88a70fd213041fb846300fa081e1038456858727fc67785fb088901ae51086f113fe0b240358a3d00f2001c12a880d010a145c43d870280d70b2403586f11442187c3c886ed0ede2fd451485eb04d2203c16142c980d6292c51087910de20b2433a823d00c611b4246861f0bd628f451f880f0af601ba164c06b081a292c2608556856b09a4590406b947a27fc37881c100d609544068b9880d7199c3788a210c3e070403c89ff13b21e444e68269010a021c034806b19d20fb43238bf3023a07644048d6c81cf27fc32382b517e501ae45880e7059101a6035806903b10b2627184e11321034e0698a3c845b098c08a81d9045a1942162c5170e0628f444283ae858729242898084856b04746b742ab8a26340c4ec42a389ae13840424089845a2ee203fc07f01110a7e14e8c530dae) (ReplayFast.packedGroup 6 0x24d446888cb00862c147128a490e7229346aa8c8b0ed61f2c3e880af009235ac522869d1aaa005446888cb00862c141df8739081a1c0c28b8a4d119e22fc6068b131c6a010412a8a4900f209ac5228c0d077e103428b88cf117e23142f4858d08e200a40258747057e07bc0488a0900e20d6c6928446808328fc5e982371766141c0678255149201e41358c8b077e145c15f80911786369c038835b065230046dd8a711b86010448f8232819f1d1c2598aa90ca60cdc1bb40af9486332c2f485eb0bda30641ba8a9b176638d43d483830a2a195c65582e705f61fd417682f50a7e30541848bc880e71b5c6298c4100e633342f48a3f17a62f0450882f6801329345228009015e2b644f38a430f122b9c3cc874116b213640f981bb0c5a2b1c34b869512dd012e52484b3082a201c0d6804a81230afc40d404991a2232c0218b0514921ce420687030092001c12a8a47077e01e4606826b0a2e233c45f84c115e632ec55a874706520afc1bd40738dae310415988df18a60c1c2b94049802a310452185e917a61b5c51f8a1118a6332c5e08c850566237c49a8abd18322a6c4b48d550cb21ea44eb82fd100a010c32b8a450d3a23444658b05149217ac39c8a4d0bda0dd428a8d550cb238d42f48a3f07be199c712840d0e06145c46788bf118a36ec63c82fb0fea0bb417a853f182a2f246d38a971b8631746e78dd1115a22cc4dc807310b620ec41f88410e5a225c3598049080501ce4a982bf1786153453f4043948e0d740b083bf0a0601e41bf809d148a233c45f82bf12a6215402c8a430bd228fc42d88cb11a223142038043077e00fc51b8337051209bc2cb85bd1139010e3a384b313262e0c19b82b503c900e65248039198e079a01bc20d00f2038409b4015802a290c02c8a4d10f600545218a3d02aa016452689ff17e212bc2548a49160a024414b885f148d005602180150982033c5268a21006e28fc51e8073149212a4513855b184a291a039c0cf149a1bc40678a4d144203fc58289fe8087033c07f8a4d144210340ee40158086291c205885f06520052021c037147e01cc2e08043006e28fc3cb85e90f3623c40738167019e2934510810d01ce00dc51f80430b1a1e5c0de8671110e2f1c212410d98222914086880b172e21ba086ca3f0b1a23c458f884704020562073c4c50f59033e0218037147e1e5c2f4807300b22e443cd84070b8201542c688f10f2e17a4067858d0ce2221c5e38424819f05a435788cd178e066c2364055898a1eb201ec1570089005607f803d006e28fc2f480730b9228f402c81c119622be428182490002005402a8059006e28fc2f48073019d015659f81b100a900f65268a21007a10340ee403d806e28fc07f80e68077291417c809b096200f4158831d034a092401d810f0a75039e5268a210f2e17a437889ff111e2c1452484a90925033e37880558b7e256a01bc0730b9228f401b8a4d04c6291c1df835d09f62834281807902660dfc01885cd09de033c08681e48063055c0188d3313dd00de5108a3d00e6291c1df803700b207041ae84fb025a058402a826300f2140c15f8c4506fe1bc42e1861f013a039c4078a4918362192073c6f11442187c3c885ad0ce2039c2db4037948e28f408b803709ed045e07f86f1144227fc5828a4909521c0c28b8ce9081a28f41df8116825b0f8c50640ff90f603fc0d886ff148d03fe039817110f6293402c8879110e1e44638407380e612f2055c11b062101ce0398a4d10f628840ee8d19149212a418b8517081a167451e80a312ea0cdc524831b12fd01ce09a815700e603fc05586ff148d03fe09a805901fe026403981b10dfe291a07fc073026a2e840ab85ed025a03fc3d18b2481ff01cc09a8ba101fe275432387a315f904b6503830f025901ce09a81570cd628f402c848d147e2f745238cd500e6291209ac135096212ba09ac135147a12f43c88059148a291c1ae85031342283447c840712ae081c4f987a3037e27dc48c887d198104d609a81b10dfe291a09ac135147a0efc5234135897a28f409a8aff04c61a640188a4700e728f443d89ff0de2098c1ae89a1141a23e41ed83f500e504d651e8a45078600f45ee8340821b34243d640ff834e0d4202ac263148e01541df8c7e80e727fc3d1887b18d21e440f58a210e3606fc1d889190472191c57e80ff13ee0dcc13788d511ae20444cf8acd0d3e1a4452c81e90ee9015652383bf1511010e51e80d304c605340398a4d0086292408d84a90a020ffc0c780a311d604d409f8343021a015209fc073149a010c52488eb026a0ffc2008b14808701cc5268043118604d405586ff148d04d651e814b178a209a096c4071a0d02ae00a8c0e808701cc51e80d304c6010c43f887d118221e45238079077e02ac0398043147a22dc43f818301a6291c526814b077e098c03c8c4502c2140c1bf809d057e09940968b4d06320ed41138b7e825b264c09640ab947e181c25280ab10be291c5268059147a13bc503813f03622ba409a868c827f2934523850300f2098c59f8085183d04b6131844f09a1010e0398a4d008628f40a6822d025a101c4ac8a450ee204fc0a5834303ee1464279812d147a052c1a1828d12b2101c5e684c304c60f3c4088a4700f2099428181e515ee11a453e8aab031a128c148413f949a28fc47687930b8a))) (q (ReplayFast.packedGroup 6 0x2fe321896d017e277a058caef0161043e3fa810e81631fd4058410f99860432076cda7036d02c6687810c80c326940308335054d01865258a3d062a19cc3cb85e5148a09cc08580ed021e065c0da8269011e291c03c8c2f00c22914523810b134a0c5413980ed021e065c33987970bca06d42c486b3045a0d543f38183148a01e41dd864900ae02c42b584b5019607d40b882d70a49018652486d50bea2f6c0308824832f291c0c48967032e292218ac10b148a291c1398a431a9628f4499835b14e20a5a176cc150219017602e837a80eb095403a41cd811e03f40e641cf839e28f2003ca3d000e290a086c10d062a0bb21b4c2690eed093e0d0824e86cf3594047436587ae29321acca3f06b2293207bc0f7147903a60748a3c8087010c51e42f197ba0bc2155c503055629320c4c31b031107d60fa8a3e841b083451e41e583ca28f20bfc17f18ed03ee0d080fa86c7095405b42f586360bd20a7c255029d071e0e3808e86c3268451e43518f06023a160c31b05810d2e237808e8657023c1958a4c86930c6c6268a4c868f0c6c627434586362cb21a1c1ad09a90d0618d85da8323064456441418282189219eca75011d037e06f808e83670c6c0d943398636359a19ac05914850cc652484a90cfa29aa196c5851ac509466458250864f0d6c523429f98820a7a17aca430ef632e2086c10d05e90c8e47c88c307550c765218a7116ad0c6e0038a3c811f023c51e410d8a7e043444a412d825a2932087c10f149901ae0358a4c80a304340284195832a293216cc2d91499033e0678a4c820b0414526431993fe2932108c2111499015e02b8a4c862b0434604431399be2932188c33d14990c3e2748a4c85f72cc452642f988ee293217bc44714990b965da8a4c858b29a45264147828e2932160ca3314990ad62fd8a4c85473094526429188562932146ca2b149909ae3088a4c8473175c5264233821a13aa118c6bb149908b62768a4c8217042c52642278d4a2932103c631149908065fa8a4c83ef242452641f3941629320f7c6f9149907ae2cc8a4c83d326d452641e7821a07da0e5c9ff149907062988a4c837f14f452641bd888a29320ddc44d149906d623f8a4c834f27d452641a3910229320cdc9151499064e48d8a4c831b26ec5264183921e29320b8c9e9149905a648b8a4c82cf27b45264161942e29320adc9b71499056650e8a4c82af2bc4526414b943629320a1ca15149904fe48e8a4c827b310417241378206041c595410d821a292a09aca3f16e104ce5e08192825b111c5b4411782861642087c3d309163142074c0e91631043651e8a47187628f402c8a430cce288400480ce81ff199c349405d810a0172050ca3d1492029c05080e901cf087c36440e1999e314c66583070ae5033e52186f10f2211b2064c1c1147903164dc8b92815f2da45c5825a813b04ec49840398cbe00e204cc0071ace173a03bc4ad079501460288a45149a1d8c4758077148e0c6437f407790261e745e24051948e29342b080af149a058402883bf0a0601e41bf809d057e101c2618cbb0dfe06d403b80cf011a06c43b1866703ee01640048a0d013222f441584d1007e113c51b8c9d04ce097c30280c50f26032451f8cbf08a5026652686ff036201640048098819f293437f81b5186101de0b08a8d0626323424e4051819e29343b1801500ee29244c98801015e291c0b083bf0a0601e415f837f013a039c5468313062a20ac2b8840d0c6a01440da8b9d0279014629780e108c2216c2e480510c762cfa073c079077e29244c985210fce23ac4008353141e11f42ae811110d213f42cb8575051217640e540e1949a146c297840d14a217f2067c0af149a05845238079077e1d8c03b8a49119222dc02c8009057e148443e8869132611f42a08b11193a0c541a44077815e293402c83ff102e1ee40d881b500ee22dc4648ae108ca0a542098a3f191a2e7415f8443121501de52680af07fe1ee40da8817140a14043f388010bfa0a6c51f8a47052a104c1df8a0d134a325415d8077183a32b2057ca4d1749002600481b1015e033c3788543148d033e5218009036209140578059149a2d5c12a86f7156a291c0b183290242283406682950d9629c2057c009036202bc37f8a46815f292400481b11196233c45f86f11486095402c8b57048a1bdc3358ab502c60a144e280af0242291c1948377019e031c62140cf80f20954522844f13261b34268885b06e60afc16c8597070102be1df8a468123297c15288a0801300244ff8a4d080e012c523407383461682025c50306ba27ca004c8d10012291c0258a4315c217ac2f68a3f00e60d7466883d508ca058452482bf012201e41e1835d076610344078d3903ee2cd428c82c481232eb4317862680e7291c00488cb11a21c0c39c8b050a2e103452484a7057a10c43878ab500be17d2025c0091196234400380590e722c142068a490e1e2ad40c4404381ca2b1201bc2550569002646888cb00862c145248739001233c452185e9147e103438188cf117e291c025815b02be00dc1348b208097130c5248558806f292428b83bf00f212ac1948029100e0244259803680930ca414a40418576104a004c8d11196010c39c87031aaa233c4628015009235ac0048c8b00e6268c5238a4500921a746b5801518820acc46f8c5313ae) (q (ReplayFast.packedGroup 6 0x12c38143358362068438a419193462ecc0c882ec865b201449f81c685db36ec176432586160b42182cb9f14790c0e333828917f2347419b803f191d0bbe489868885db31e4286894685c32c9c2dc42d195621fe44a0810c858b18dc2a4891f15aa2d4c4a142b591be0acc1298c4081e335ac5228d550d3a268c06840d581aa03c42f584108323322c2b989a30322316c0684247987a2bd42a3810c847335546d38a96846726942f8421d97fe070a025c04b1495079e62082ef060e079c35689430dae120a0f3cc8b066902d651f8b6912d502a65248e2507322bbc6aa89110169012e0258a4680b302a41dc82f280a300fc059404b843a08e410e8059148628f40f38a45100201e428180510cce00241ae83bf06c2255c2038233009606c453f87910a6a074c63889a7123227dc1b98835155508e651f858d147a0024690421d947a2df20f3ca3d07aa01e4281835d077e01644ab84070466079c0d887910a6a27cc28c851f0cce087463889cd001204d413481e500ca29f210ecb7d1479086e52181a1048e292a108c21b00e5070e7128a49187a31540e1810c8403269419641d384d230a2070c6d701c1073e56a87ea82ff071c5ec817e838f36ec040418f8236098c54a8aba830328fc3cb858d07a623dc32580ae80f71b5c03d416f928e04a2001c003148d04a659c812882db2134565858f01b104a63d280b48007000c27b818102d612ba07fc1e50196152a069c3f703fd02be0578a3e81a3141c63c408196021fb200ac0151bc5000e18d8a430cce1dec1a381cf0636290c00185e1011e020418982b48103034c18d8a43067a000c3338ad30b1a17a447b85e1011e17943f18de31496332c6298c4105661b5c5db890d060e25e460c877b0d3a35ac5248e2507ee14e40408a3d00f229241708d4b104a0d6c08981d31a3d02066aa8bb31b7603fc5778da7129202d2001ca4b147a002451e8a3f14222f4c52583bf02de0eb40b680030636034c6208c530dae332c5e08c848007000c524831b1486373c6e8836f06da22b445983f706cd000e0b68e2501a20c6c069816f1b76378c6298c4105661b5c5db89d7121a0c1c4bc8ccb1832342c6b58c5902fe2bbc0c78bc1149228f41df808f01a6292c1d68d4d147e28445e9831b14862a843bd86670dae31046658c5300f2144c63a8c9f02520c643c880fd0202000c1f083511a7e1c2c4cb871119ea194c4038c690b520e4c0404129949228f404780d3147e378c18d8a430cce0cf434e8d6b193e1e443248d551346141c63c8b39016a32a461c864d0b1e001416f80db02520cda0c7ce25011e1a746b58ac9180a31e459c80b5031e023c34e8a3d135e00d41c1418f9b8629e4181416d81a223d4473831b1486023c550877b0cce059c0a3834b132618e466986c3042208e44a58c7281a30c6c5218a3d077e023c0b783ad1a9a03440a3834b038e037c0b640d1947a0c6c521808f01a6292c068816f1b76378c6658c5318820acc36b8bb7121a0c1c4bc8c190ef60cf45248e2507ee14e407f8aef016a2ce44a386491b4e2ec20b7c31b1486023c47c866702de051c1a581c701be08e40de816c82df0c6c521808f01a6292c51f88f901a20f8c6dd8de318a63104183877b067a292471283f70a7203fc57780b51672251c0698a4b14920fdc51e83bf0636332c6298c4105661b5c5db890d060e25e460c8da717620af42538079058e209421a8ac10e1e0194266847b03a6063c1fe416d8c72059c18d8a430ef6199c18c823904b605b40b783db060907fe2538752831f009405b40ff9b76034c18d8c5318820acc36b8bb713ae24344bc8ccb1832342c6d3863681a30c6c521833d011e26940df80d1145a05bc40e81c081a3034452640b59c4a292471a8515021d028e58382ec813329242898a3d00f20fdc1df8a6b014623fc079878080b7369c6dd8548805728f4523802b0132016c62980ff0056026402d8c5314960fdc51e8a47060e310415184a9016903fe0a682a3178203fc2a9414d98820c1a05acc53060e199c6208a4b148e2f042a98ad30b1a2a2c33d84f7172605ac368405b829a332c06983eb148e144c51e8079149602d45238a3d077e17842f2879701a6144c03c8a4b07ee0c641f582fb0b8a00dc100825b025a00a43bb864710121c8411086c903fe087421085cf00b6297a05aca3f18f6310401b86e3016a327c162414d99960b44525814d031d0b4662081eb18f5063e52380d30a2628f452586e3023612a41318c9f031e0b16482843b128502660158a4b07ee026462989cf18820c1a04cca4b02ba130c2ac402b9b760d3c71282d11aaa0ce451e8d351a9a291c289834f14960fdc66384a7057a139c3298079079a1b5c12a8ac3058a28f412a8a4b094e291c15e83cd013200ac19242c5993e07d453183c50bba1f6c1628a3e8673332c36b857285a335ac5d98a4b0672327c1fb82d11a22332c48042d18a2a38d46d389050dae29fc60382d1186e15245a98aef0a9a251c59c84ba869f28f45238d1914ba353449943398a2a28f471a8a4b1b4e291c1b5831b10e2068419c895f069e29fc623854d0a92251c5778b3909750dae66586d70ae50cd662082ef060e344218aca47054f0d6c14a429985321534557422d8b8a23dc5ca41f5986e1b5c603405d834a01720dbc3731555065e13482551685) (ReplayFast.packedGroup 6 0x546dd8de3199604a4078894316a615344a38da7176108360fb80b7825a2f4c33c8a3f14860054188800319160abc6b58c9f0426378c66582771c6a02dc5248e23041a29146aa869d05fa1f44151812d147e083452280b7149228f442d857700f2290c1df85850d820b0c2d180eb14d50a8e1518aad120a30641748bb316de26744a182a685d335ac522869d0fa236ec52180151bc61b746d3863715de043a153c9a301610a8e51e8bc105fd043e522869d148600546f18ccb0106043c4bb8942821f291434e8a43002a378c6658bb10106251c4a18b3914c6043a106ca3d016e388c52482771c6a290c00a812d147e07245e986790622000c64582af1ad636ec6f1836119960c6464f803504b2015c6178cff18a626c453f8c41046e05dc14f814d0dae1e440a88c59123221ac0408aef02d60b0c6ab86450322268c3d58cab019d05ae4358d6b0632295413780b10fb6106c4d182e5145a355a05bca3d14860efc1b0831907ee02dc01a870f1066129c15e8057093619ac53f8add0f22246452f826f0b2e23ca05bca3d04ee38d40968bd30cf228fc52180150622000c64582af00f236ec1df8c9f0426378c6658a451aaa1a7417e80b7025a28fc5218015062235ac522869d193e2f4c33c82131996355417e87d104ee000c64582af1b76378c34d8c41053a2ab460c8bb3010205ac15380f1058604a20b5c12d147e290c188800319162f4c13b869b18820a7466582a318f6344205bcc53136229fc55689051832083451e8ccb025a2f4c33c800319160abc52189b1155a30643338079077e28fc64f8add0aee216c2c286c10b4603ac17482630d5605ac05b42e99ad61a7433c821319960bf43e88dbb1766020436b8a431362314c0018c8b002a378c0bb829f029a0b0c174420d841a1b746d3808285d3064409442c3947a216c2bb810101fa01e433385850d822ae42d1826901d60792153cbd3053a000c6458ccb18f63442151ca3d1ad6291434e8c9f025a2f4c33c82131996355417e87d11b76000c64582af18820a745568c191766020471a8079148600541df8a3f1bc603c409489931b4e020c6e78dd10dba0e341814277825a28fc5218311026d096651e84c30f3a328461f422d913622641bd872e841b28f41d38ccb128634445ef8c4b1882098c62241fb947a1e740fd41c9947a004400b8966826f0d8418c87910dde193410088d3026e162c0de825b06d60e5c0e4827704de211410487d8826f28f44d282010f2215fc09b87dd148a00d402b8203052107ee51e8015185e214a096ca3d1486291c1df82fb00f228f447b85c50f260d842c6812d03e3065c5ca41998aee0662087c1f1021d071e28989d906ea29220c7c0f10251046e524811b15c503462ff8a44802b005452483868163071c06880b081ab339451e40cf9c46292459c85b9048d032651e851300f212ac014839904c100e61d88128802b28f41928667045a28fc5238513068e292c11d801501920c641b08791006e0e0418b83f711d60efc4e28919019e28f411d83bf11d6144c03c8a4b10020834014803906e6201c2e784b304b207ec174893a819f00e452240c9947a199c1168a3f068e292c00480cf011728f4523812b054e339200aca3d148e144c03c8015031e032200aca3d1496291c15183f70236098c00a823b1b760c9436b8c53045a2f4c1d389d71272144c03c8da7068e2ab418c81b30f220e040ec878b060a25d41618d5504a2022c2a687cb100a18dc471823b068e0e046dd86670de6035449f81b902dd08b651e83470cce0c7c52383bf00f217a43cb858d04590e662d48cdc864b28f452580090f220d1c1b0838714921dbc678407b988201ea15cc021003a292415c844a81ab0d841cc80d50c3e0e92184ca3d068e294a0a0cda70282301417383e506120c921aac04b06a90eee02584f8825b012c096402b809600aa09fc04b027d01ae025806a80fb012c03e41958096065216cc04b05b1033e02580ce8633012c18c40838096020a02bc04b00ad0d66025835886cb012c1b243b9809624b452641218096048452643b5809634521d9c04b11f50a4e02582928627012c18943b180962c121d2c04b0f5d0e7e0258a5b14990c460258310861f012c18742fb80960bea1cdc04b0d890e6602583dc85f3012c17c42f780960bda1cbc04b192e2932172c04b05c90e560258ab4828f012c0a342c180960b021c9c04b0cc10a8e02582a28523012c1484391809621b21c7c04b1a450a36025828c84d7012c135438780963462118c04b04610cae025832a8217012c085438380961ad20eec04b03b90e060258a5c86ff012c25a420b8096082c52642278096089a103c04b040d0d260258348862f012c18b437d80962e120fbc04b03ed07ce02581f283df012c0f7437b809635320f5c04b03d507a602581e886eb012c68b41cb8096072a0e0c04b038106fe02581be837b012c0de41bb809606ea0dac04b0369069e02581a68347012c0d1419b8096066a0c9c04b03250dae0258cf6831b012c0c6423b809608ea1b3c04b137a29321b0c04b07d50b5e02582d68307012c0c14171809605c20b4c04b02d1059e025816680cf012c0338a4c86bb012c39f4161809605820adc04b02b50566025815882af012c0ab414b8096052a0a1c04b02850d3e0258b0314990d1e02587608673)))) (q (q (ReplayFast.packedGroup 6 0x2afc28580e9093102fe00f81c901020c643db89191572217c05eca3d00f20ca412488e5019a0d0a04bc94718a6369c04b80bd126e0eca04bcde316720ed2037ca3d148e01ba048ca3d003e0c6c52382551492076c08e8187057601e428980051496020418c83bf00e2104c190832706460c7444e874d0eca16f42134059947a001404d801f148e01e4525808104aa0c640d88059002a08f43a687650eae07241df89710f6e0eac48c8031157229242ac84c509862e3c0ea826e80b328f400f81b1003a247c6dd8b6d013a355404d831b148e01e45258da71916095436b8c9f199a2774629800b05fa025c139816504861014048801f1496025c0b2824304e202fc51e801f1496025c0b2824304e209540718273013a026c523807901020c644c981f7077e233445e88c3089e1d1c06882bf0f86217412d85c305ca22743f482a505d60de42888058817f292451e8a470576292c00f83d1077e297c2ac83850716215a048cde3163a0efc6b583ab06461f4401880d70c6e31045e9829d053e05dc11b8c4b0fee06446e18b3914f20c2c048814703ee096c2e184891c6a020a048ca3d004200745238081063229247128481057602445838c3d0fce012c1864097947a007c4b88a47035601e451e8a47055a292c1df8329012e102415440a58632082c4d28139017e09ba04ec09b006728f452383cd003e01e45258255013a005405287c90066030459740a5947a007c525809d002a005c5238189188602945244017947a004c00b81ab0639029651e801f002a07dc004808111f20e841f7814704b609d41728b450fd220a44b8831c813b007c5258a47099a152c04e809f947a291c1e6807914960954072409b947a007c52380791496095452283cd014a152c04f80050136039451e801f1496291c2668d4b14e2062414b8a49147a007c523831906c2152c47c808107021d5c48c87650e9a01e412a89b9065e29b204fca3d1496007c5228a47014a13346a58a710a960f8c1e68c9b04ae01e412a83370bba0d8c0198971049a092c0668b4500ca027c52b40e58f9200cc69940a5947a007c5228a4700f2039451e8a4b003e00545228a4704ae0f3415b834d01da0e540b1832918862a7c05283e31566121c1658271144903b651e8a47056e007c5258257079a01e412a8b5701c6090c0d5827115662a7c1bc83290a1600cc1408a5681cb0cdc53040e38506090a05ec015199a327c0f340b78216283c1cb4077947a292c523825500ed02065238080813b11c469680bd0d9629c2040c23b151e28f203eca3d069e2a3a028cd6b18b2378c5228d550d3a268c283805b05da04a200fc01f148d00ae0c98c50803f292c51e8a43002a0efc0968bd30cf228fc1b08ccb063236ec04081b3191601e415780b7155a3064076838f07620dec0d183af1b4e21a40a880ef148a35545d889930d3a00ac071807d05ae05c43df82bf00a228f40408a4306c20c6407683b106f600541df80e300fa1efc15f807916f203bc1d688f903460e3c144809d147a04b451f8a43002a36ec0408361063203b41d8837b075e332c5e986790366322c15780b7155a30646b580ef1aaa2ecc64f890516a6250c07881511b4e2ec402d8de316720c2c522869d134630046e1801b003e11cc14483bf01c601f43df82bf13260e3c71a80b105a2388c53c893d0dba0d4c3138a2c80a30cdc02883690e561e1c3ca843f14d61d14675862f145902765228993063211f43f3825b145a15d409d809d0b2e34a2071ca3d148600541df812d147e36ec04081b3191602dc6658bd30cf20abc5568c1901da0d8418c83b106f60ebc0a880ef1aaa369c5d88a450d3a00ac02d8d6b17660e3c64f89051bc6060c0b48e35145a04cc07280e3066e054c23982891286268c0788c0101622ce46e18e2306160a4c4948a7902761b72099ca3d00f2290c1b0803703c900ae51e836106320ec402d8d6b1b4e0dec00a8de3003a008c01082f1123e11cc03e894703062ce471a830b05261fd453c810d1b8630546008bc9134600ac71140ef947a02045218361063203b41d8837b002a171a076ca3d149203b415e8081025a28fc52183bf06c200dc0cf81f881db28f4522869d193e04b45e986790426332c6aa82fd010206cc64582af016e2ab460c8a490a2638944828079147e290c00a83bf1422378c1b086d7006e2f0401481e501d609e44a1893f065a2bbc07780ed147a290c524812d147e28445e98ccb193e04cc36386550d363102099ce25002a378c5778d551b76196411c82ed1b862ce409481c30402179a077cc530f9e1b1c32c850705da2ce40e183f7066204f417040b7947a2f0417f4081947a04b451f8a4314222f4c05b820d1492020451e87b70cda05640b083bf06c20c6425382bd03f6015c3c886471356246469f82df0a521f6c36188a11152297a040c133199604b45e98679147e290c00a83110006322c1578aad1832054464f8905041a02dc3368d6b1b76378c5228d550d3a2ecc04080ef16de18a44a18227031d03be51e812d147e290c00a83110006322c6658bd30cf20abc0a88a450d3a36ec6b58aad183235545d98081193e24141068a490a26389405b87b70cda03bc06e8079077e378c13b8227023a369c5d883f700ae24cc14885d106420eec6158ccb12860f14107839684ef35ac6aa8bb31486) (q (ReplayFast.packedGroup 6 0x594004840503ee38d409b8066801328f400f80011496291c2a5809f148a1a7458e8d6b193e0c6c645800b16a61ecc6aa807904aa0efc0188c4105660abc59d87cb0fa2051c3db8da700220034010816504e6378c14486d718a6237c20281f7120a096c64085c317620c3c02d82c3060e333460381f50d8e31bc0a04001948e28f4525801f002a00cc00482550dee0a140138a450002002c1448079077e144c52481f707de20040a381bb05f20232019ca3d004e291400f8a4b06320204000851703620ce400483ef117a20040a1814b04aa291c289844f149201645cd80d080472d140118248804f28f400a8027006606c45ab4033947a292c00f80270002291c288850b079a01e428b808104aa0c641ae840d13021242013ca3d003e292c0008a470a2629241e680790a2e020412a83190cd607dc01381b106ba00cc5e3837506ae00245eb40339496007c0b2802712e223ac0d68b4501020b943f48a40804f28f4000801f0a22142c00a82550dee0a0c1e68027003e0e8c05d863a804f28f45258165079a2d140328a7d06ed008e0d581630245000651e801f0636002c0008a4904aa291c03c8085035a009c0118087036201a40198a3d003e002c12a831b148e01e404280811496009c00a809100d2021c14483190f1e0f344b8894d012a024c47584c108ae04e43f38417016d00ce51e8a451002292c0fb800b0512007c0408255063223ac019807f090e2d14202804f123200b4046803f079e00e2046ca3d148a0dcc4d385950202161456f8d4080ff292c26087231a6e115a019c10b141e0442013ca3d0046007c005831b04aa291c03c807f0172327c6458b530f66005452580011492024462982e31676333460c8301010a388c0438e430362369c36b8d6b1892009c2588c4105662edc48289430fae00cc51e801f0016095418d8a4700f202140d680870002292400a8a4b0122008c01381f7079a01a45388487090a253404983b9014a115a019c0e3080a0e2402d8015199a007c18d800b16a6327c6458a4b0122314c36b84b118820acc5db8905128623ac0338e351b4e002c1448081063236ec48c83b310d6370c60089a30066355a033c3190c9a060c09c89a511a62faa013c8eb147a00045248a4b03ee2914400801f0636002c01184b304aa291c03c8085010206b40d88069010e0a2418c83b90466009c51e801f148e01e45258a71090e121422b808d012626b2013c405123209bc1b985770b0a350436680eb0409008e51e801f00160c6c12a8a4700f201fc05c8c9f19162d4c3d9801514960004524809118a60b8c59d8ccd18320c040428081035e388c0438e431b4e0a2436b809d004608ac56d81d9022a31040fb82b3176e24144a181fd00ce1f5c02d8097147a007c00582550636291c03c8085035a0004524808100ce00545258091017a07dc14484af02ca29c45a282b1004e0de41dc859705b209ba04bca451002230c1b28dbb1c6a025a033ca3d148e002c00f8255063601e404281ad0002292404081af00cd02f61df8a3c80cf292c260806708121d4a05cca3d044a053a04ec25d1479008e51e801f0636002c5258255148e01e404281ad095e05945a28a3d1496007c3a984bf0972342451183768003291c52583f70002124c51e801f0016095418d8a4700f2292c00a800101c6021c03f806902320514112801b004614241e8849f14fa288c3bb4001947a007c525800b04aa0c6c03c808519b602741fb81f7063206c438c808700fe01a408c8145035a0a2453880010c56265c2538485148a1cdc2e1859b04b615d408585af012606da04eca3d003e0c6c005825500f2021c03f806902320514112801b0046142404281ad14960fdc51e8a4b07a201e400a8255086e349c24f8a7101c629f45118776813728f41938bca8123007c0ae827f048501c651e8a4b148e007c0e4825503620d8401086f7001a0102037ca3d003e09544b8817b0ade07dc12d405983ee264c1f9825a807320040bc4021947a06c41b0831c801728f40058337148e11c400f400b803a027404d891f001628f46dd8d55003e0c6c52380791496369c0408c8b0632327c1df8021036206ac0d681af04d60ce4524851707a20aec190811b14be104c1648c41070a0e2c05c832706522f4c1598433086a29c414e8213055e071424f8905155a32d43e58c81100a18dc02c80151bc62c741d58bb111f20a444a38038804328f400f8a4b148e0954010806f147a007c010827f050609c45258a47077e001418d80790102095418c8361070206540ee8a490a2e10341e881db0d920aec0c38a7f023a1cdc52f8a9908ba2aca037c017048205941948471018e283202ccb2f01c61b3a020ca47039202f2010ca3d003e292c52383bf0102095437b824b002a0e040b281630392292412482bb00e1002e51e801d123e027404d8a4b003e095402c8b65147a02440028a4b148e007c12a81d1001600541b0874d0ece1d940108081003e0c640aa8ab90f6e2462010c24b017e09f40608ab907de0be2005ca3d003e0c6c6458c5305c6002c52383bf004200746aa809108e636ec5258da70102095418c8c9f199a005c129824105fa19ac0b28993056a113c1948905155a2fe45b38c19100a0b1403787b7176208cc71a80970082388a060ca3d0816007c12a824b050609c418d80790d6e) (ReplayFast.packedGroup 6 0x722012c00f147a00041df8a4b194a0014524818309820084521802d033605a45b4840d0f2e07245d18af30af206d41348a290ef602b401281a5186a017c2ea8a3514ee00ac13082190a220bcc16682348043003c0008a3d1496291c0d082550392014c6178015000a29240bd80211326113c5fc804b0209014e0078a3d000207240338ba3077e329403c8255068209943ad824e80432914525800f000228f41e18ca517460954523807700f207241a0806701f6182c5a3401f947e00145248be30cee30b2002ca4b147a003c00080131b76001401c8c53081e0fdc2608a471b4e0efc0108a43199600b4019866717a20e9c49c89d712aa07fc66287ad1aaa053417e86d712f22f0460c8805003e0cf41d4835106f61b7402981cf0152107c02c8234803f00040078a3d000a0fdc5238021148613040ff8d550072314c0198bd1074e275c66582fd12721eb436b814d12f230644028bc1148a33144aa86670a2601e46d3840f003e2b5402d805d02322c6c015851d0a4e097c643405d802628f400080390dae31046dd80051c6a314c4a785050cb20bb459c812906160b44216829910122d7a029cc41074e007c02982f480b3003c19983aa80a728f46428be718260c642e285f307b500860078a3d00022e8c002827b0342095418d82c709820fdc13687530ab2087c010806d14e20b3c22d841d08320782002c001001e28f452580051486005c0d08b5702ca30d45234005948e01640008a3d077e00b401c87970cce292c29b8067000a09f403186d3036a014c2f28513042206f41aa82da800b28f4000802d149614dc03383bf0cce1e5c03c851300a60174016803907a600b42f283550f2e2da40de80050fca23dc4b1405d836a09a464e802506520172033c00f147a24cc1af8a7080a700e401683550cce023c1a481bf00fa0b6a01cca4b00a6132401c4059862a28f201cc001001e28f40848a47185e00e42ac4053947a00045258871148600cc0168a4900a316340fb82fb0169013e33f8a3c809b290c0f585e5072501066dd817e8067003c52383df0a9500b6523800f147e0f7c2a5402b96e6000200aca3d0002290c0d0831c800b28f4000800f002a290c1b08a4b148e0efc0118041081a060c0c9813f0066013c02c876f16d228fc095800b194a001451e8001147e0f7c16384c900a62d246468497005a036406d849f014100163338037019200143e0400b947a000400a8a431496291c1b080590ede01040c9813f16d228fc1df80330256008c027851300f20c643f3800b02122d241438b9d04e6013412d81bd0b860b5463480a706420322005ca3d000200545218a4706c201640208193027e1f9c1df803300f2008c18c8ca90056014432689a5006e170c47c8845107a1c840b6800a80b3000451e800f148e010401183bf0326013c09f8a4b064630bc0288b4904e625140e04051808204fc00a8a43195200ac2c585c30381013e51e8327052900ce007800300662a12024ca3d01560002020c00f147a00545218a47063201041bf837b0d51010651e8001002a008c28b8a47077e290c1b08319009e00041b38015148605640b08023148e292c18c8041147e1f9c09580490c9a199c4d2852b1a7e045c4b2404f86fa06cc3b7839b009e012c3ac404f80f2206c395852d057609a44048777005204645e74049801e072464684c30ab101061b3829a8073057c0248c8c8067290c1b08033009617dc52640338ef62da42b44031801e28f40e483bf049200c42a5402380462922013ca3d001e0efc1d44023934a19340c1801514860c644ef8201105d00860738000803f322c10a4015800228f40d08319002a19ac5ab883106c21d940f68a4700f20aac1a24015800228f4525801510e2183200aca3d001e000451f86e702ca01d452340139bc6003e0008a3d002a290c12a800f04360c24090400f948e08ec51e8001002a290c18d81a104aa003c52486f703da294c51f831903be0ec40b4819b141206ec2c38d20801f28f4000801514860c6c03c81a104aa1b240f68001147a0054521825503421bda005c2210d91002659c821c8003000451f82f7000228fc18c88f70b8a02040048c6907b6002c3208081000228fc2e2831911ee0f6c17d879f001e2ddc30185830b1206ec187400f803e11c4523400b947a007c0008a3f0f3e0c6419a8c67048a2d5c3358d3e8013007c0008a3f0f3e020418c8361051a23dc17d81350ece17945b481a90721000600f800b0012292c000800f0136008c6a58a46801f003c5248a3d148a051c004801f1496000400580810636095418c8a4700f2072422789710046021400982750a2e0104038806f0dee1d9c19c400f947a007c18d800b0012095408c800f147a0c9c14a400f92e2076c5234009947a007c5258001193e0c6c645800b16a61ecc1448255001a09cc007801102ca002452484af19e22a4c29b84b3094e314c6208d6b148a355420282e305661a7459d88df0f9624143e88c81004228f4522808106321f9c3268ca9073e07bc2c7858506e60e5c584826f0412105c01f88450e890086028830703e9002651e80111496000400680210016007c040825506320ec45238079077e152c018809f148a264c4d3800902ca09fc4ee84c3024e01343a6876508a2062a004ca3d003e291c525800104aa2c74008800d0042))) (q (q (ReplayFast.packedGroup 6 0xc4a00dc7f705ce004c0088005148a192c3cb858d11ee23f40948147015e07da00cc00f002228f400b87970b1a291c03c83bf02ae23dc00c8a490036096452281470b8a07dc5b481f0803700440028013001a003c0008a3d0032388c523812b03920354665801f18820acc36b8ccf121a05446d380210ed63064011801b00020014003800f001a04ac0e480d51762236c12c80e08037016c5778a491c6a052400b8dbb11ee01e41df815718a603841838ac30066192407f8057019609a40cb8a37039617e401f803107b62d0200cc005001a000c51e8001001e008c1458e35148e04ac0e480d51996007c62082b3199e24343b58c190292054400b80791b4e0b1c289801b0002003c52381c90256006200dc0e107ee00b41db864900ca087c00d8073187d008e0088005001e28f400b8a4711ee01e41df815714ca1f9c5b3837101fe17e40cb4017801e28f40008a47147e04ac0e480d51996007c62086d7002e2f040ce4017801a28f40078001002200140118a47147e04ac0e480d519962f4c33c82af003e3104667876b183205240a883bf1b4e055c00b8a3d002200045238a3f004600841df8035094e0af40fd80571356297c18c8791138a08fc2cb8713114231a416f87db0b7a26e200bc02d1c6a1f9c1aa8791002e0094005402d800e00140098d551346291434e8c591b76020c0168e25170202c2016c011147a373c6e882a500f20efc4c982c306061b72011c00d147a003c0008011000a001c0098a471b4e28fc5e9801f0256072406a8ccb0cf20abc6208ccf0ed630646dd802d004638d47118a49029205441df802f18b200c401c800d0002003c51e80110006001c00980051b4e291c1df8a3f1b7604ac0e480d5003e332c5e98679055e310436b8ccf02a205243b58c191492388c0118e35005a1e440fb802f0062316402d8aef1422008401a825900ae314c4e2816b10d60b0c6ab8bc10c8a186c31287ab019d00e65228d550d3a0b0c4d18a55016100ce0028007002631646dd8a451aaa043c34e89a31b9e37440238bfb016100c60028013020603f436e863715de251c59c8bc901462f8c51d8043010500be0008a3d001e28fc00f8a470256072406a8ccb18821b5c5e0819c805b00040028007001e003409581c901aa332c5d888db04b20a7a011ca3d0022291c1df81570fce0d540118017004b16f4116401f8002291c097801e8043199c008401f947a00041318079025600c200dca3d0786032c59a4019898632342ac4017802200143c88319001619340c285ca802b00143f087ff05b90046525800f000228f45238a430342005c5ab816512cd00366458003800a000a003cd6b000b291c0078a3d1266000451e800f003e22e40028025149630bc1ad801502ae065c1df8079005100160078a3d002600e40128a4b077e2ef45e880071916003411b8c4100f230bc00f86d7000a388c5d181c91266329400a86670ece1d240708bc10052019c027825f04ce2bbc034846b00d900360078a3d185e0042003c00f147a30bc0088001147a003c00f88b9000e1e5c0028a4902ce023c1df800d01be0ea431c82c113260ca42f0827d03e500460068a4b09820222006c001147a0094525801f11720014524800d04e600440178015007a0114118816102b2055c33a8a47077e01e45ae8029016632740cb80f90bc20dd400c808f02ce18e4195834b0706264c1de86871086075c4118819034e085c35f828f0a4900660078a3d002600145258011001a005400f8039007a291c1df876d00f200a401780b301ea327465289331996314c01089350dae05344bc8c191882006c00e894f00662f445e08c85008a19d45d180191c461414027826715de01a407b806c804b291c51e8059003e09541df80790051008601c89b0803f291c0078a3d0042290c333805d077e2ef4617815700a600940168797000a2924191801f011e059c160877b065618e40e689930bca17843e187c703e60104025866314990106103826f04fa05d4124868f10be334a00fc00f147a017403e8021148600b401c8bc1000a292403c86670dae0efc5de8bd102ae05640b08053004a332c629805f1882010408e801f0a0a019c18c81d306760d741ab82d705dd007e009800f147a0084521805300ba00e402f8c8b077e2ef45e88ccb053e01ac0028e230dae2f040278aef18a624e41d3876b18320c8c6dd80630042290c016815902c21e5c00f85c480c7369c031406b8042290c48f806a809f332c01c8c53074e24e4645876b1832052414f81fd188200b40378dcf1ba2013c6d3805b0a0a231a037cdbb1b4e18da020c00f000228f40098021004a290c02e815714960efc5de8bd1007200b4652807d1266322c029805f18a6332c14f80410a2e0d7418c404192720e9c0a4876b183207f45d1800500f2199c3cb8e23101200ac0da825f04ce11ac033896900d20104577806d9b76369c0314069947a0efc0028a491b9e374456d88b3115a0db455c833e80cf28f46208a43005a00e45e086670dae1e5c6658c530a0a01ac5f382d3175d018e00980051c46292401c89690372251c59c8247160e29e40868dc3182a2a5c5e48d571c6a051c0c0405f801e28f40008a4b17460efc6528079185e21d4132826310be169c3ad821f034a05f40f1405d804201660168005149207dc0264053801e) (ReplayFast.packedGroup 5 0x36ec52480170036007415c891f0fee03c40044017947a000c0008a4b0116291c28980790232202400b401b802228f400080031496291c1b083bf001600dc06440198006004451e8a4914960fdc51f8a470092144c1b08079077e002c3c080370ff60d5c01487770056201c309811d023212cc3a58be101e5005e008836100162c8200ac01106320d841d8400b801a003c0088007000a004c0008003147a369c010801917a2002c4e48679055e1dac00f8e35002a1eec6aa87cb148a36ec34e87d1148e24cc00b87670e92332c60c8bb11766016c00d808301e2373c6e8812906de22cc4568ab909ee05f45ba40178022005c00c858d11ee2ea200dc00d00221d9c665801700322f440058a47053e014404c4015802228f400b80210b1a1e5c00588730032291c0ac8161002a00b40d380570045005651e80110036005400880170c9623dc00580190f2e16340108103020e1af469f8b930c7a02bc0a380d31491005600b864b11ee00643cb858d148e01e41df8373002a02bc0128a3d000a004400b88f70f2e163452383bf07ee129c15e81ff1356218406240259492264c0b4862f004a04043ed87c710861d440ad8367082d0096008826f1532066430c8b168037009400d8318805b23dc2dd860f0c05009651e8057148d006e008800b0032005c3cb858d0042008c0178025001e28f40088003000e004c016837f081a005c2c680190046355c08f8a47185e007c71a800b18a62f443cb886b0fa200c411488ab1c8a26e44f58b931782006c0ff807b046e388c62c82a680630044016837f002e163400c88f700421e5c005887302b2058401880050022103400b88f7004216343cb800b10e605640b0841b07b600cc45285c1098a015441a87790a4a07fc3418a49024a0dd2019c00511ee080c3ed856a806319bc30440258ad61f6c69f8024805f00440058a7e805b005c47b8367005a1f6c0f4402d8022005c2c6801906ce008c0c688f700421e5c005887302ae05640b08d3f004a088c0f4801111ee1e5c2c687e1111a180c300866f109e2da2012c0010e25008e00888f70b762a4444e401f800a00440058019002e1e5c2c68021134a0e7447b88fd0fce0d540308849037a0d644f887c08017004400580170032324c5248050803700040018a3d00f20efc1318b1710be00ea005c001001e291c005885f025e0ca4117400b801a00140038a3d0002291434e801917a219e415787bb10e2332c6aa82fd0fa2005c6d389c70ed630645d8805b003600440018005000228f400b879710e22f04665801917a20a845f38be518ca03e430c800b1b76004c00888ef0e5a17844a3812903ee)) (q (ReplayFast.packedGroup 3 0x31ec0148009183229146dd8bb111fa006c48f805b02dd00560008a3d1496292400f8a491496002c0008011149600545bd8051147d00560078a3d002a291c1df8a4b06f60eb403c801d002200040018a3d071e0d8418c8a47009a13dc06e817d038e2dd200eca3f060a29ac0b98c530186031c00e401f9882002c00b8c5310e2006a00ec00102622d3a00dc011002a1e441b081a3071e221c2368c7b03ee2da200bcc41060d002651e8a4700f2299c2fa4007800a00340018a47000e291c525800b002a0dec01340079492012462082b3055e0064667876b02a215cc1288007000a004c7128da711b6016c5778c591496) (ReplayFast.packedGroup 2 0x6332c0008011147e014400c4001801e000451e8a4b148e07240958ce480071b5c0018001147a0034008800500260d845238079077e292c6d38007002a144c0248c410566002c01b82af0056005c08c811318a621c4667876b02a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400009080000080a0001000000004000080084004000020000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400009080000080a0001000000004000080084004000020000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400009080000080a0001000000004000080084004000020000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 74, 86, 91, 103, 122, 156, 173, 175, 183, 207, 212, 215, 234] 0x400009080000080a0001000000004000080084004000020000004000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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

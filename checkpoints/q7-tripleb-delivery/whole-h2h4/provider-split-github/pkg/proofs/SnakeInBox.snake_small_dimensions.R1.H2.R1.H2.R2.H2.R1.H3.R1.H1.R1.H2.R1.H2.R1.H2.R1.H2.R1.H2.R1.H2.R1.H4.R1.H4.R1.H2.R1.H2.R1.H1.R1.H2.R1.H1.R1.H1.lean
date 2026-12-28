import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1776e75cc)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xbe16c2781f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16224446889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437869) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x1622b454831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bd)) (leaf 0x17a2d45689d)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x111195) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b43584d) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3a472865)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c629451883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043c871) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x202304588a1)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722844c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1151df)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc5a899) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e6f52a6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1021842e821) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16625449883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21a432829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1c22844e891) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ca1d432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x110197) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d432835) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc4782f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x10f1cb)) (.fork (leaf 0x1da1b43284d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1161a5) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xea1941a825)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2744c895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xe21b43584d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x19222424809)) (.fork (leaf 0x10f1b3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43a869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ce394718c3)) (.fork (leaf 0x11018f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba15426845)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17aeee2a4)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1be17c2781f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c428831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e899) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5602c)) (.fork (leaf 0x1161b1) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1da1c43684d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da394668ad)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x16e2cc4b837) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1887092ac)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2744a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61cc31833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1141f5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123816))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4688b1)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x11718d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc54839) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x181efc2a8)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16626c49883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1181c5)) (.fork (leaf 0xde1b43582b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d638c6586b)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x118a2f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da334658c5)) (.fork (leaf 0x10716d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b5)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xca18c22825) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1aa324628c3)) (.fork (leaf 0xee19c23827) (leaf 0x11b806))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17a2744a81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107151) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc54831) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344668c9)) (.fork (leaf 0x10716f) (leaf 0x124818))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d6394718a3)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10c15d) (leaf 0xa213c2684b)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1528f4)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d639c718a3)) (.fork (leaf 0x16228448889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466851)) (.fork (leaf 0x1021c437831) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219c32829) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x1e22c456891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x63e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1a432825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d63346584b)) (.fork (leaf 0xe21b43282d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1541a815)) (.fork (leaf 0x1ea2d452835) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(finish h)⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619431843) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe618c29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1da2b45582d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18e31461883)) (.fork (leaf 0xee1a433847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x105177) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3346288d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023846f8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722dc5a839) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1548f8)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da39471865)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc31853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x10e1c5)) (.fork (leaf 0x1d21a432849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e821) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021f43685d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1942a835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346588d)) (.fork (leaf 0x1da1b42682d) (leaf 0xce595242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b435865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746d89d)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1722d459895) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4578a9) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11718f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xea1942a845)) (.fork (leaf 0x1722d454839) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1538f6)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1021842f851) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x12e25449883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1181d1)) (.fork (leaf 0xee1d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21c434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1422744c821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfa1b43282d) (leaf 0x121812))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3945686d)) (.fork (leaf 0x10f1a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xda19416825)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15787e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da39462865)) (.fork (leaf 0x1aa25449815) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c61853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2c45688d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1322240c809)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x110a1f)) (.fork (leaf 0x1822c4578ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d479873)) (.fork (leaf 0x1722a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1d639c728e3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xce19431823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3a472865)) (.fork (leaf 0x1a62cc49883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14e29451883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc3384f) (leaf 0x122894))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2b9)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10e195) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d439855) (leaf 0x128820))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233464851)) (.fork (leaf 0x10a16f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x152874)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e234466891)) (.fork (leaf 0x1021c437851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1822c456891) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2bf)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c718c7)) (.fork (leaf 0x16e2644b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619431823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239462865)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2c4568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15629c51883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc34867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c69897)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x116a2b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x154878)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10218428821) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da394718c5)) (.fork (leaf 0x1a625449883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d21e434865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227448821) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021f43d86d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x6b056)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d42a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1131ed)) (.fork (leaf 0x1171a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45282d) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1141b3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c634c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e434839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622bc56831) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ce394718a3)) (.fork (leaf 0x11518f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xda19426845)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x153876)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x10aa13) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1121d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a433829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c22844e899) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646a899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3946686d)) (.fork (leaf 0x10e1a5) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2dc4b837) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1181f5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f636c6585b)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19631c61883)) (.fork (leaf 0xde19c31827) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b875) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0x123896))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e2444788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45b899) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1cc31853) (leaf 0x12689c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10e1a1) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045f8b1)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc3584f) (leaf 0x122814))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b7)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca19431845) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea35469895)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52895) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x108a0f) (leaf 0x124898))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d639471863)) (.fork (leaf 0x16224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xba16c2684b)) (.fork (leaf 0x1101b9) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d639c71863)) (.fork (leaf 0x1a228448889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436869) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xd219422825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea35462895)) (.fork (leaf 0xea1cc32835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x112a23)) (.fork (leaf 0x1622bc5388f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1568fc)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16a2744a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x10e1f5)) (.fork (leaf 0x1622b45288d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1662ac51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6989b)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c63897)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x10e18d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45b899) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1816fb2a8)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ca38c52865)) (.fork (leaf 0x16625c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844e821) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f63746d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba334658c5)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b3)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2744a815) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d236464889)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a29451825) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x17a2d459895) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1101e9)) (.fork (leaf 0x13a2544681d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023fc70881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x10616f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1d6394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10815d) (leaf 0xde19c27847)) (.fork (leaf 0x1722d44c839) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17def42a6)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1021842e851) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13625449883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1822844e891) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6704e)) (.fork (leaf 0x16e2d459893) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1b432825) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10d197) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45788f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x10d1cb)) (.fork (leaf 0xda1942682d) (leaf 0x121892))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1131a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1578fe)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619c31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39462865)) (.fork (leaf 0x16a2744c895) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0xe21b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x10d1b3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce19c31847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b839) (leaf 0x12b826))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc56891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d22a453889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e639c728e3)) (.fork (leaf 0x10d18f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b839) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac32863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61b43582b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d632c5586b)) (.fork (leaf 0x16629451883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1101df)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bb)) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b434865) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10f195) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x120810))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2cc52835) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234466891)) (.fork (leaf 0x1021c43786d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718a3)) (.fork (leaf 0x14224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e52052c0a51716192c5c942fd971220dc38782f485f721f447642f9970e26fc338867c85ef2e2c5c9864b014d0bd65c485db157e1cea179cb890bb21dbc3a142f197162ce43e742ef83621e6435986aa85db09b40e9825c85d71b843ae42e983621acc38586aa85cf25c4624896e85cb2824505819e85c71a045c342e188520b762af852c85a327644ed8ba0858f25e416342cf870e0e240ce42cd965e227c5358a5085930ac44a782c792fa0692161c685170d0b063708a0b0d550aee3b38c310ec10ae607780f103450ade5918b130a690ad64888915033d0ace0518b8b16722e4a158cb911296060c4a742af870a0e0c0ce42ada06a4112106c20d1ce50aae1068e70854708347374291841a39b2146c20d1cd5070e0e18d888517070c6c3428983863612141c1c31b050a060e18d8083d307a46bd427f83d235e213ec1e91aed09ee0f48d7484eb07a46b941eb83d63572139c1eb1ab509c60f58d5884d707ac6ab426783d63552130c00b1a9907d60fa8d0284bf07d4680425383ea33fa128c1f519f9078e0f18ce283db07b4669424b83da33420f7c1ef198907760f78cc2839b32d40e681dd194d09260e68ca2848b2e04363424197021b1211fcb850bd908f65c182dc814f2e0c053404996fe012211dc913172508ae27382298db61d92112c76b0d761d02109c88514c222e2108ce851d0e083e4518b92841b399c0008e6884131f743ef87e10fc6069447f8903174108165c5829f0dca1f420fcca0d141e067a0fbcb890e82306439f41f199b6337404cc63701322e420f5cd510362354a0f4cd6f0dce35c20f0cd8b1b1a076e3838b88838735f40da8d7e838334fc69e8d191792346a005c00b1a5e34ea005c1f703f207d468281f319ee07c467381ed19b207ac0e181db03c207a40e0800b20864104634400b801631da0e0c1c1190907a60f48c8e83c3078464e41db83b632b20e1c1c3197907ae0f58cca83f3341c68b41f783ea07cc0f18d2b1a5a346468d8d071a26340c67a8ce319b62f0c66e41cd839a32440d38c92839b073464a41f599f206cc67d41f383c607c467241e383e607d40f181dd039a32dc65c8cb1194a329c6508c9501a6324a0fac1ef198d07ce0f68cd483e307c40f781eb199107c60f68cd683df32fc0018cc083db33340d78cce83d7070c0f18cba8387076c0e18caa83b707840ed8c9a83c307a40f08c8c83d307a40f59041207e319a0f5c00b18e907a60e08c8283c7070c0ee8ca88387076c0e18c9883b707840ed8c8a83c307840f1903f207a31920f1c00b18e507860e08c8083bb070c0e68c968387076c0e18c8883b7076c0ee903d2076318a0eec00b18e1076e0e08c7e839b070c64381cd03b640e481b8c5e83b7002c63641cd838231ea0e1c1c3039a40ec81c8c60839b002c63741c398fa07065c18c7880172dfc63540098012305c00541bf8012305400541bd8012304c00541bb8012304400541b98012301c005400780122fbc0054005800a2ec400341b5800a2ebc00341b3800a2eb40034003800a2eac003400180022ea400141b180022e9c00141af80022e9400141a780022e8c00141a5970a2e045ce41a397062dfc5cd419f97022e145cc419d96fe2e0c5cb419b96e6002a0cccb710015065e5a6800a832b2d24005419395d2002a0c8cae70015063e572800a831b2794005418b916e001a0c4c8b5000d061e4598006830b22c40034183915e001a0c0c8ad000d05fe455800682fb22a4003417b914e001a0bac8a5000d05a6438800282cf21bc001416590d2000a0b1c8650005058642f800a82bf1bec003415d8df2001a0adc6f7000d056637a800682af1bcc00341538de2001a0a8c6ef000d053e3768006829b1a8c001414b8d42000a0a4c69d0005051e3328006828b198c003413f8cc2001a099c65f000d04be32e8006825b196c00341298cb2001a093c657000d048e32a80068243194c003411d8c36000a08dc615000504663098002822b183c00141118c1a000a087c609000d043630380068217181400341098c06001a083c601000d04162ff8006820717f400340ff8bf6001a07ec5f7000d03e62e3800281bf16f400140d38b76000a068c0070b720012067c0070b6e0012063c0070b6a0012061c0070b66001205fc0070b62001205ec0070b5e001205dc0030b5a000205cc0030b52000205bc0030b4e000205ac0030b4a0002059c0030b460002058c0090b42002a057c595001102b62b98008813b15c4004409b8ade002204bc507001102462808008811f1044004408985de0012042c2e9000901fe173800480fb0b8c002407b85c2001203cc2bb000101de15b800080eb0ad4000407385660022038c153000901be0a5800480db051c002406b821e0002034c10b0001019e05f800480cb02f4002406381760012027c0b90009011e05b8004808b02d4002404381660012020c0b1000900fe0578004807b02b4002403b80fe000201cc07d000100de03c8000806b01cc002403180de0012017c06b000900b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x5063738b8302810af600082bc8a27253c5c841b9837227aa288c8f5171914364798b8c88af115c5ca450b8362044a1d3c3a7172114260d7808081bb03745c340d581aa2e1a06bc0d7170d036e06d8b868067069c019445f88be2e5222dc45b1729116622c8b9488bb11745ca4155836a0552283c1b10d55089e1138b8a86930d245c74505947a2e52281c73f1711140639c8b8889ff1d045c444fd91d62e3227cc73b171113de51f8b9489eb23b45c644f3837e2dba278c8f117190d461a88b8e89db0d1c5c744e792de2e4a26ec969172513560048b7489a728d45ca42e785ce2e4a268c1af0c3d133e004859e899b2e243828abf0e7d09c65c48771158a1cfa129cb8d0bc22e220f7c27104a6351c0e08d491a5e34cc68f8d0703dd094e697825289970714264c29704c50eb679783ad1e610c2618483110339131e5c388330c6a0b8a262c3e9136e0f2a261cdbf0ee6370218fc31f1729130600485850b3d08a63b58228897f2b6c25ecaa9189a2a82233c4671965094e1298d3688a7114c80444bb88a6401a0f8c1f119bd113e2278cec89732e4444489cf129512de4778b8c89670744224420383fe2f4410144b189d213745cf44ab97220fa45c6888912a5129e7f28add1fcd11260d7837f0891129670887e51c25128e797897f1e61128600281a2893b393414f8e4a8927387c7108e111c2638145f58dfc891b1f3c5c5448b89ce2e3a244c2cf0a71121e2c5826289072c345848ba088f325ec4bb8ba085bb244c48b82dc88eb230c239c5d311d911c63858711033d079e0f381e5033911be372875c88db04ac1dc446b971a041408688ea869b0d345c744698e3e1c840cf4261834e17220f9c71b0e2a067a095c12b171107ae5c586dd0fbe1f4a0f4c91d1232067a0f1cab713f610ca0e1cedb06da3b72005c46908d6070c0f481ed1ada07ac0058d0703c6343c13081c11a45002e13081c103e6349c69c800b1a9d11ae0f08d9688d336a46cc427383c236520f6c27308d2094c69c81ed03e634a2234cd4b04a634bc69b425383da349468381ef839a342a0f6c1cd03c634420e6c25308d211ac0f681ef08ce0732235c1f119c111a62278cee88cf32bc0308cb0800f39640038e5a88c73a4c0028e9488c32e3c750830f1d4510167b384051ed111567ed83b71fb9114e802854b2005097e81281bf204d07d68168009205d07ce0f18d1503ea113c0f98cf283c7097c22981f103c5114e2278cf083e3336c0f88b87012a3372111c223171511465c586e510a61f5a227cce9014a33aa226cd3d1a7e112e349868d03490c5e5c586e510a60c5a224c08b0101111e5c688c1137e174447644458366068a220c5d50e8510f636d87628877272c4e28ba085d70bac0cf4439821e069221bcb951476311c51e443592922e42219caa318762aaa215c9f713f2067a211c73d1711108602d8346882b10041e54413838e07240ce44118d062e1a207c1c90101103624184850345102e219843103390ff647e890703490fce5c88889136e246c58783ec87df2e444a78c4712a10fb64a58b9087d7151420f853887cb28dc5ca43e38446089c03683e18462068a1eecfbb14ca3ef21edc98d132206921ebcb91034a1894163895087831dec5d043b983fa2efc10043b795822e32030c061171d0ed634a869717410ece314867c87631e143c18ba0875f22ec0cf43ad931226140d24397917a2834551402794ce29ac5d0401f805e009c00f839701d50eae4b68b9287532814501819e874b22f4476434b86962e3a1d1cdc51bb50e6e70882351c250e6643e8950872f10045c7439592a62e420b2cb9310ee05940d2864712d10ca65c3813f025e19ea0a6c14d06510e4e35a86aa8457139411543919fde06ec7f8438f852a0cb21a7cfbb1f7a29c453981a4803f007c013802f069e0e12193c837064d0e360d2888312a50e165e380e6814f0f2c60083c680571c14553401f814a0d3c018801f003600ac0138011001a029a1c1ceff1e290dce7ba81b91eed02ae8078372814f02ac05343798536039a16fc7d9171508f620f852e815708f405584fb05bd0dde5c784e506950dd64928931078d0cee19d901886e70cec80b437194be29745d042ef8dfe1b84177436f96b62dd21aecb33165a2e821adc8bf11d90d1620c8344830b2e340c2818911d50d6612d8be304ad05d65c6817502f623aa1abcb89106e0d62169c2d306ad0d66387815286af22345ca415397121cf40a9873a830704cc0c143558e1e2d8c55441838306069219ac3351715060e5c68183030e23aa1a9c5490a650d3e2008b8e868b157c18e4333967e0cca0a1c4fb0285060e099818286871db43b24341954e3174552433f8eda1dc45d0433d9f76121c7de433ba02606f480a43398dca293a19bc7a90f4e067a19acb3706671b943e743318f4a1e8c0cf432f8e1e2aa2054c66b0cf9006600c80a8823b04740cf432d83be095a191c9bf06450cae3828aac8653052439d43279096074c12c423d86060c14107823c864b2e2439d8c350e710c760e5831c864727344eb8b9106fa0f220c1c18303490c860a2818b03490c7e4448b0f146d0b261648b90863b151c29a431b926a1e94335861e8633059c0cf431797161e8459b87ce860b2e3c1818bf706950c0e1a78b8e860306f42ba42ff88022e3a095c12b0d86)) (q (ReplayFast.packedGroup 6 0x11fe240847e8cc7145c09484dc8cc32224520426984ee09a45cf465f8d5a141a32ec6e515b611bc07fc0ff0ec9195e3ee86568be32e2c3ef85f08cb7141c0cf46598536038a32bc7e3174119567938f3a8ca7043c08187668ca30a6c327c17104ad0b6e16d82bc865b0a5c196409181222e7a083c4f9020e13fa326c4cd0c9730a4211464195b611ba31fcfb31f8918f620083c68c771604204833b0b060924055827e88ff11fc5cf46398fc2069231bc30d060e079a316cabf0e0a2b6c5524625879a2ff41e446218dfe1c0c0cf461f9bde381230ecabf096d186e25b8c4509e1186631989548c2f1f8432385648c2b189c268461387ca056427b46118bb212dc08784228c1f2afc55245cd8b9a0982306c15f02a215aa305cb8d156e1826444860789ea0424288438d97220b2416386330719181616381a511061472301c1d30c03152429745ff9722222459083ec8bfb2e342ed8ac909e917ee26d84ac8bf32e1c4e685db170e18d442085288bef1c145c445ed906e17b22fac6e7149d17ce14b80e28be31b742b545ed8e0220aa2f4c5d104c1179e14a82628bcb1c34384819e8bc7174c13045e1883a106c0ce4505972a13dc28288850d7e06922eec9f113e6067a209c87f0a9d044e0ce84130225172e5308a630349026604c8b868b93151c0eb852e885f10bc216819c8b8f151429c43f187e2273c5c8431586260c540ce45c593fa27fc0cf45c393822e322e0c88b171916fe5c889b707d916f647e8b8c8b773e647d845b99f323eaa148cf891eba0a422bdcf351e8d15e67848f248aef3c2478f45759dc23bda27dceb51d95118675a8ed0851b0a3423044d99c2e38aa24ece171c61119e1338e0088c737ac700427b9bd6381a0f0c1e11bb5092e6cf8db68423367c6d84007800e12747714007800e118c76640078422092c13d80071cf908461088eb684971154125857b1c85115614085791c590a0613a85771c3109d613385751c05099e13384671bd9099e0f084551bb907860f082811b8d07860f082751b65078613381e11b41114e1e089dc889f278c4f042ad96d62c9a154cb6b0d950136154804c851713ec26c41cd839a0a2a0f8c1cd1a6607c42278d4484cf073413382ad1a690e461c884528b0b0e442c245818b0216122dbcfb71f9516d67dc8fc88b673edc7e445b19f223e9a2d7cf911f4916b67a982aa8b573cac7a045a99e5a3cfa2d3cf2b1e7d169677f8f168b473b5c77645a19db23bba2cfc2891d81083671b820c8b3b38e4106459b9c1e388a2ccce0d1c45165e7078e248b2b378c6fb400b8016374a145cd3304cd073614581cd1a190a2e6848d2083eb40740fa427fa03607d2139d01d2041092680d902083db07b46dd400b83da002c6de41ef8492368a0f6c59504e60a2c13f81ef03da35aa2cac2491b4d164e1248da483eb407c0fa433ba0220cea229d00108a516167ff845289773ff425d45839ff612ea1c8cfd9072116067eb8390881f3f5420744099fa6103a202cfcf08110aae7b282aa85473d8c15143739ec20dcc2028f6e86e70dcc7be449d9d92118e1088eb285133a0c14442839d020a0a13ece7f04f9118673d827a8423001c23084631cf20844744446388c63a5a230c4611d490836724820c84d7391c13542519c8a0942146ce410495001e2bd828d000e38fc24e8e4e800f001c72e457b9c5215e670a85779bfe15d66f484679bb211566e182819b5e09d60f08d9c84cf350c0f841e1889e078414082751ac6350413341e183c2363a227cd31055b342468e41dd9942077212fcc9f03b907d615681f504be40aa0fac1f520650ab6156844f04be40a2227c1f520610e461c88fed08aa3f8a1c8c3911fed103e2078feb08aa3f82207c3911fe910262048fe908aa3f7a204c3911fe50aae15584051ee50aae1b98f8085470a8c2028f7085470dcc7bf4291852210147b6429186e63dea144c28905220844748429188c63a7a144c4611d590a0e141828904223a3a144c4631d390a0e2308eaa84fb09f414182111d190a0e2318e9a84fb1184754427b84f609f41088e8a84fb118c74c427b88c23a9a106c20d04f6127472b427b800e3992135c2ab04d6127472a426b800e398a128c2a304a212747294251800e3982125c29104961274728424b800e397a124c249051207bc6b3827c849307846c941f183e20a0c13d826b1ac907c60f08d9083bb094422781f1049607741248466878310245c7416592f625dc1e082c682c7058c0b242ff917e231417f83c687c70f8c5c54139835e028c2074113836205b409c811289570f7c5c88b0f095515ce0d786250c3d10f63b5843c810306bc043808088832e243b784408ae306bc0518080872706c41c943b3836205ac09d811286df2e1c33483b2863706bc18d400980120dba112c2251711081614b82048427001410942c183620b022b7c4e300120ffc2c1859e85872e1c33f8c21058515b612c8bd904b914c629a8c050a6105360a68b88870b0e1407542ef94160bba060c1b3018115ae3eb8b8a8acf1f4c5c545658faa2e2a2b0c7d11715154e3a18b888a9f000443a41bb83762baa2a0ca39172906f60de8b4e8a7b001445c41bf837e165a06cc0d9170d14a633e8b868a4f19ec5c345258cfe2e1a290c1b30ccd14764a88b908a3725ac5c9451792e62e4a28ac94d1721) (ReplayFast.packedGroup 6 0x11d45c648358a962c92365c0bb0d951d0649987408eaf125c3ab472d8e5a2e42321c78f0c46190c268461b8c362e32125c25f04950c6e314864906351bce3798b8a905f2afc357481d91122adc27a48178b1214ba40ac40b0579204e4448b2112a9204633885ed90a61e842f6480791122e32400cf4f05451ff65038a010a5d01760b7805d00651fee1378265173d1fe65c68abf0bb613d23fbc6af03491fd60bf81a48fe7162c29947f180b603aa3f7cb1f09e51f9644f865d03491f8e29785090fad1f7622c845f02560edc27c469f83be1a7a3ecc1d304da07fa3ebc425084e06723eac40107a51f4e14b840101d11b2e05c80b50f1a1b2a3e8c8890bf91cee2158432880b10142d743bb917e2e321bcc3bb1726128c5c840ed81d22eec0764041807a01040ff428d9e721cec7a5828c80cf017c1bc404f809e019c0ff407780ee0672031c04500c607fa1f1c02300362e2c14b83e28f9f2e1c1718c1908211a763b7869c8af71e7c3ce819e87773cbc1dd8f3086d734fc07d8d3c86cf0d9c1b58b9e852315ec14843af91820eba3e6c9bb13611f2607b868d170d1efe5c586470fda1eee2b28c2f0acd18563c786490c291ede33586270f1e1e62187c30f171d1ed65c485db109613e2044c08903451ece206804783f6011c10047b1971637ec2528e051c351c1e5c485db0e0d1ebe7e2840887c308bc1f0453986fa152429c47ad8ed61b643b247ab8abe072c298433386662e2a178cb8b0c921e94178479b9246249c0cf4799924e1924268464f896a193a249ce21092637ec7024789806606722e7c7030b9e09823c3c1cd0d0a06923c2cb87137e176c292472f9c221cbc709416785ca059a3abc495034629c43ab47838e723e823c0c63103491dfe33a8673033d16fe04980950b7d1dee3d08b3916090b4e1698b8c86ef017c1bb45418a822e523bcca591862294a3b0c0550709026641986350a51025604a80988ebf1e5c5898b048a83150461584f68eb70ae402a80ea87332e444db83988eb3047c0fd4757800606923aac0a5062d1d0e450854e8e8327f4209473f823e115a209c8bb08251b1e56d8667917e0caa332c28703f517ee4f78167966a2c1201fc0e7007e038a08ec0f902ce04720c3c3df07021892098c5110c0e061c0d240f5895e17ea037c1fb00de07fa079c0f301ea2e7a08bc1170262142a11ec545047918ee2a3869e8b5b27244ea8ba08b272e443638514894f129c31d44058cca16b2148c6670cca0a421b9c4a708090a36332837284bf097c2c9428189020a3213ec48104f9077612f81dd050238c2141c4810505167e240859e83df097c0f741ed84be07b2233c25f03ba119a13ac25f03ba09d2003c1dd04be12040038ef688ab097c0ee84548e7b077412f82811c55078612f81dd03c1070612f81dd0381099e12f81dd04ce381a2cac00b0b29160625385808723129c1c84585894e1612207c4a7081d102625384088b63199c2d845af8cce16ba151c66505450aae3328f5505551cee3338f8c8e73199c7c747378cd219b40cf45c193aa13ca169c5c105a62e4239ac6690cda07e209ec13d0a150b2e5ca81a3081a0b2c22c473382d605bc0ce473182ee05e40ce47218736387a220cb89088217543b787208e5f1fdc3fa81a48e5b145462285128e4b2e242a987219856108a38fcadb15511c6e2c88b630ad91c5e5c98b390e2b191c1d5471197162cdc372856a8e172e4c4be812309cd1c1e42084f88dfb0a5c12e40db812602541f640d7970e035c5df80da8df73b3c37cceaf1d711bde7738eaf09f51bd62a381d307711bce2b08c3f0919063e0c7819114ad1bc6136858b0ad91bb655b8aaa8017097c6cc86ed0015199e7c18a071f09097e6af812b1ac107760ee825304bd12062408b910cce2e32332cf591eae1bbc3328b8c8ddf1a945c346ed83de07b2302c6051721014e1fe8304803f014c00f80328dd705c40b98aa28dd32cdc5008b048daf21dc44e854e8dab34fc07b8d3c82ff05fc52b46d3822a1b3e06f819e8d9b2e243b7864d8e0a1932365c19f07521b8c174467d971a26dc33e46178c2e2e2a282cb95171a0694282888503121442364cc1f0a491b1e610839480a3007c0288032815f2e5422c8457015e11fa195cabf06551b160b886c385360d6235fcb8915921b0419246b79712176c55f847102a51ac616286a88d5f12dc0c084f48d572e2438282248d530b6415e46a7830e05ec1d546a593ae2e32084c10d0212149a0bfc17f149d1a8e3b586d90ecd1a861b181a28d3f157c29c422597121dac35d8225183a154a327c4af173d0a5614a864e8d3b1dac0d241f19f8a3f1c19e8fa91f5d073670887e91c2507060e681c103e1035612985db01a9036675c8ece805f036401780d482cb05940dc8ba08d371b6c52b815d0ec91a667ce8fae8d2f1fb40d24695957e2e22349c2030402021c034867a8c97192c281446f849209fa07fc46f0dca03fa348cde71bdd1a3e5c586d90eca056c16f468997161b642b5815b0ec91a1e2a385388cff283433f46859c221fb470943db9e5e0f6c7984683828e04bc289414f8aca053c2464681957e2a8a099c39502660fb233fc87d0a9d19f62e0860684f309e45c48abf044919ee1868307033919e60e781d10339199e73a82d31ced19967ab83f11eb1120673a85c11ced))) (q (q (ReplayFast.packedGroup 6 0x30f4555492d956e27b43768c3d154d24ae1d18df089030e8c23142eb9db63b742408901174107ce0f982ea92533b944738f0c86c73b6c1b18edc8def1bdc4734601961e18021aec35d160913de44484f68feb03fc3fa49278b0600143c348d59be237ec3d88e0511a9248e5878b04923738bc1284919874637c4702408381061422376c9ed0dd92436107830288ab115414047f58d361fd231fc5b30f06129e31f84a69217125424b81a292131dac35e850285270a4c07344cb84da132a42dc5eb10b51cfe5ca85470e7d240e58f8b19174123d65c588530e3228043d088f491ff0f9c0df475f94022d8c59a875e8a7f14fc29a457589f615d23a1c87d0e8523de2e984f891eb2e2c19986470f1f2cfc3f2883a8f1b1e343c7819e909725f439646e1814e212a174c6e105d1237644f88dc91e7047c28548f1852e095a477c123040923b6314847091d72e242ed8abf02a523a65c48705157220f222fc45f172923765388a50886b222421a4715972625f438a40c18f3e0302462c18b0a7917565c4876f0baa108a171c10505c5030632480c08fbf19c446e45ff8c6a17fa25dc9cd111213d2055c391097602aa2fdc9130bf51bde7638ebb1d9e1bda300c88907d9160e70882471c2505561be8600826f04dc0aa41818302067a2acc66f0ba214a229dc7e10fbe1812237ca71034902ae19d80ab08dd14362c180aa870314ec2ac8534841b0e04286820c894f14342534575870215d20eecd07118a07722d2c3810b490e0e1c0838288cf341c462846684eb341c462827488ab341c46284548e7b341c462873c83c3341c46281e08383341c0e043a3918a0e8a133c8c51a0e099a2cac8c50b29002e462800b1bc637e219dc50d067502ae28680aa91cf0e0477d48e3918a3782470c8c51bbd237e1c08efc8bff27342ff418187521b8c527410982120b1c0d281810a3914de29b8be90a5d0be617c83c691bb10041e3463988020f1a22dc6db02be2252050c7df0c71027605080e48123116c0488457013a116a003c8c50702341c763800691af0e6c6fd48d59c3a379c23148d195721c3c55148cf940212fa24ec49d04a1233655b89f51545022603280350111232e2ec81a48a1b2e4c8058b4120190e0677883811de22e4c48b8ef287032e441c08ef28927382c249437786ee2e3a235c401014d04365c6846b021a31342864247848e090c0d148c79722220c45548c59baa07546eb4721971637f47048720914b15141be852e847b161c1be823c8b7b3b6c2de8edc8a5b2294296445f88be2f4422d48c18f063eca015cabf005522ee38c84be9173136414048b7972a29842a0418b82f606243bc417d82fa062c3bc48b582d605bc16748b388020f2a2a7c19f0f36153a458c38b078d22be5c784e5061613b21e8c9bf0d4a0f4244ecd07113921de6f88e0510ed22b62218ed291572e444e68635086922a61ef83cc9047208c71348a7917a230c0cf44f7972a2adc27b48a5981614ca451c7930f2a067a44ecd2f0381226e5548c4f154d226656d89ed154d1ce62c58738912f235c46d8528912b29546248a56912704bc1f743fb87f60f641e5489180c203aa426c2511c3638ba2e1c1d30b1609622d8cb8701ae03742e180da84d71b9452d42518b620942106c5b10b2e382c1068e1f0b3e38cc2d1826b0706110c2d38ed3080a3ba42d98efd109a129a140c5b10501223e2d8826a8b3b16c42ce488d8b620832003c5b1000d222e07b80e880b30164019487b970e27342ed852890f3017c32c46919c3e124c25286908d1f15540fd406397262cfc32480628d132e2c3478c250d1121de1cd8e1a8cb73eec7de8a730cb521d676d8edd03861a822fdcb0f0bf5122e3b3876500c2122c27648738aa6307427f48718186033c302486f905a20e45d042c985922e423b8c76d0ee20b423c0c0050349089e5c58297044e01b411145c597260b1c3d9864705cd0b263c082c887c702d405c86ff0d6a1b7c2e2423381420f8a116c233045a2e7a008c01700220b3a076c0a101d921b63828b888ae719142b9471f89c21c7a1a6cb8f06a22eec1a6486b893e115a434cab115ae2ab2433cedb07fa3b72432cb8f09d6017c2764863853e214c17645078dc6141a374c7910dd108c6118808d0fb116c671e82871c7507b62d881ed0eae36d20f6c1ed1b991d5e6df8dc117be36b232dcfbb0eae3ef22e2c5c50cb521865ca86c11112217e2698c5707c9217608581a490b723042e6451b917e27b456d8ab7155913765c7805f080213b2060c62909a1018e5c984dd18a2146a027c063009e0104060485983ce1f5c285484d9e223f147938fb31e7620043c1484b8e5a2e32423c4010cf6029a2f3c1c50bcd20f65c4876b0d7a13fa41dc6e515b6293a3fbc93117251ece5c982c7034a227c28b473984da09622cdc12d0fed165e2cd85971c22384c7048dfd17d637ea096c525025a14a2131c26d03a6098a2d7c1df0df90ece08f83b289033b6c76e890517190aae155848084fb0aac2d7425184a209f22d8c1ed1b9d120639c85b085131ce47d14283850612041448ec28d630a0c75f444385063af2151cf5105450a1e5c4828710962e1a1cccb8d172226dc43e88bb02620e621a3cb8f14ae294c570820f068d10fe21f84430f650cae56d8a0106550dee183837b0d6119fe45e867e88eb) (ReplayFast.packedGroup 6 0x17c23a88b308020e1c03380c9019600cc0f3404d970e20dc2ed8587170e01641be838707120e2c20084e5083e12b45c682fd0256273425a83b702261004272841f0b0e12b425a813b136622dc1be804c822726f40898b93171a27344e0837713aa230c45e8a910301044e5c5804d0225016620083c6809b019c1e5801f00b2023c1fa8049009a0fe20f3c29b03cd0ffe1ff855d098101f61a5807d09d923f610784ec916f0b3c4d94887972a221c45b47eb8706169a3a2c47b1f51134e3f581a488e72e5435a89f307c910de15384ce85f311745c98b8d170e27345ca8ac91112176c27e82f9106e0dbc200858706ee1c3c26983fd0d7a1d140ae8473086d134e5c3812d08d6256a17ccb87139a20dc2ed836f172a2b24444891712221794200858706ee0be447e89070c6224ec26981a493b70f841b2822c90731ad41d744f3907213ca27fc8310d8213fa4ebcb950d7a298c21b41e983d204c2308c6111719118649e846106c6070c2c188b893ab2e340a983fd096d274e34e876893a31a7421149c98ede140a4e3cb13071921be43785528c1318245c64785970e2e3443d85db0f0a18c40a984230d5e21721d8c97b0761270e49a82808fa32e344e687d1171927065c98b3f0e2926f610784dc82032c840804861822e0b5c0d14101972a2b24430404f87c2013c0d1409d813a04024b9cb8d02a625ca18fcb9515921ad44ff831e8437086c10a83b889e7272c27943b192ee0b1c2ec83b089a72e5435e84d302ba1d12279cb53161613ca4dac0cb00dd237e1c682c711bd26964828ba08303030459f818087630ec4211499b8ac2159c6208b8a81030764040491d811a0372209c6750ce6104a23ac30b0c7911ce23a842a809f0234027415f89fa043c281415182a2057c2b041e9971a314c48e81e9075e11ca22ec589133505b65ca8125077201c422e413b82da075c09d88f281db03bc076422f845e269203dc07b010a0d324d9c401078d26ae5c685db157e229c27a49a5824a0ee24cdc1710536098a4a8ce1b10e11e064618950848f1fa43c0824692a311a44a8496b970e19b44b541018202068a4c9c89d132512f657f8afb0979266662888aa91c322e425288e0932b238423384a51171264e125893e900f201c27a498f94021c424c6cb8b0dca03fc2a8c48d0aa215aa388cb8b166e1b9419a871101fe15460938550931721d40d9886688ff0f6423f48ff8a8e074c297485791fe0b223bec2c70efa11e226ac9db167a215c26a46a9860e1aa247fc8830b2502ae0f880aa8aa3295c0bf860d034909ce2a888fe83eb09cc0fa4989917e2d9c55249858a962c4c29b4539839614e24c0cb21109718cc4254131826604c41ca42a39e720a8a0e6c1cd0899224e3588ed28e5f1cbc433461992fa18622eec8930ac10b7e61282de88271774209819e92ff1b642b5495b8c62256a4bac63112fa25524b9c3fd09f9118675d84611d5d25c62a58b0f0a5d09fe372817e8493092413f496f8db629423d8c62907d91dde3d8891a8eeb1dd43bb8ba092db3abc2ba496b970e27342e8809892d3216c163494d82aa30341a9491f981a14ba484c1c10421238e774888e890f028c284435386fa0d4a0f3c1e7090d024e2a4809303fd14fe2ab853e908b3abc230427b9bce37bc13d894c89f73ca479d446188c2211476384fa8f5710642a387aa91c3379c13a88b911ae03ea46fcc230a39216603080e68e73031c05e82c8818319a406046a9870e1aa22cec017002621621f1c1d30e710ece05d87a307c5073e20e81cf07650a0e2ce8282911b2234141459f8b3a167a19dc88d0b3d09ce19d827284930cec12445a591be169246ac8df1e25223e46f8f1083db07b447148719c6a223a33fcdcb11c104260848b908c0318045c845ff92122e222acc559170d11ae338846a88370344438410d8bfe2e42082c10502190dee20d837a89b3247c33f423f80c208fa122c12b0489090609582408923136446a448f891e124415c495d87522572454c37d115101fe03f82b8852703cc1498b9e92c703cc074483597161e7c324885306651d8607887608b9b17ac2e6473d810e15c225ccb3f12c5112e2a5854709722e52224c37d07be189216acb870a4e21c422542bd8892211a140c5470a5d06560ca883482730b5415e409f811604e2041c09f010503ee39e8280813b03ec04e46f397162cfc42986f291cf214c3c5882a90ef386c24e44d989b221da224c0a30891094616385cb11ce06920eec1dd04a1259e0ef8297090d026604c8b8692cb151c3eb852e92c71a6c3c7495f9f7a0d3c521871483cb162c0f28637059e0f1a253c5b3094d25764538743033d256e4be851c86e70e8c13d40cd819a0e12055cfc108120dcc055483b967e2284501883a91cf227c443853c8de71b9437948459dce239a26cc4d91c3517065a88abb108a17024a9cd3f020234f24a8c3a909791cbe0da887489b312946fe44a1956e27b444d449589b20a02222cfbb1f7a0d3c24b849508890a8655b889884730a8407142379c22384c3978239046e12824a7c2891f65136624084d885c70b8c294494d91aa0e6c70d494b8a9614c24a4ce33111d250621787aa927f3724470493d9dca239a448c0a5112124c670d8930926f08441d1493583ae07640ce493383b219ea498cecf1c5e094475c492f954e)) (q (ReplayFast.packedGroup 6 0x28b618584148ccf2d843334a2b8716244c29749b3971a2734417481d86160df44d948078b423abc2214433861e10cc5c6436186c20d7a395c81d171915265c685470a922e5455b880717211b162c786c485b32e3c20082d88e471cac3918aa2945336b42618a14944f010c4a443a5956e21fc1d248cd919a108a510c3e90c4923660d888a688c723642314a1f971a2e1c2ed88370fa215f44534a1d8e322b6c556451b8e322d9c28d454f9142153a50dc547083214d22d0c5a11d8e3b4a10cc0c100b1085e10b821901c5084644e82109433017c20080e28c7b0c3c45f863d171d1f3648787cc942b36d449f4a138b1222da105c7f7124a24ea103c20b040e06b2508c30b171a283e5b1885f940222ea23fc85f17290a161f3847e816302c41168284941b2e4448783949417294c62d8a50905f2e342ed882e8b372e3445f8b89171a2afc2cd4a099c12387a0b4cabf02d1254e4a989268b372e1c5c689bf0bb623ac308859a93a727b456d8a5691a31c044e9410f821e1da2464c30b119121965b188d084d72b6c13546ed917e1bb2197cab9065d084e31483ae82fb227c0be818b042508ce1198b8a85b32e3c16c8864857f0afc5c44a03834a028432387da8dbb1b7453189ed14a520f641e8b88897712ec5c648c9861e232224ec8bf156e0e9a233c46707361272347c12b0d1d0bee4e682fa8e0f2b24360870693ff18440d249df957e277a4bac12b05f91c265c4870912e90afe2ed84f882730afc09c49fd90de2ce429a47939226245c14042e98f26281417449fb8ba22072464c92d171909864648260827b047c09e49f3822615321b6c05506da0d2a4f8c7f71275140661b8500808f047c00b89350a8e011a093c56b024e12324f5c12b064927a64378b350a5910e60ae84fd030a10e22e3c37d0b8d1afe5c485db0d7d0ffe06180bd17121a7421185d917190a6614c84e307fd232e5c488cb0c9525be539896e852b013414a473d94061cf24efc8bf13bd279e18788bf082a2e3a4f2c29f053619724f1c86f167e14d40ef8b8a93c3072c1dc49df8e1e2d9c1d349dd88e20ea444d46f183a61bc24e8c7051303280456d8aa8891f123c07941bf84ee06fa325cb890e0a1a74325425b853e214c12d495b97162cfc4c64937971a26dc403492395b608a21c7c733071d247e0ea8256920f161c18586fc8e1b1c342f14533923e14ca47ec91313ea248a022c705008917965c485e509f12176161812d10b9237e0268b888bc3178447946fd86fa1bf246dc0510339236644e890690df2d045c94129828e04a42b04515972202f406382c712261452342c39b0d0a2e2a2efc1ed03de36622b1cb8b1686158a1facb9110de0fd226bc3b709ad01265c38b8d0bbe01220f4c1e917210ec61d88b8886ef0ddc5c748d791b2220c46d89d090af2e444e688568c77237c5c84539839618ea133c4290a7107860f082668d67078446b46118c222e22230c461171d052e0a58b88817702ec359484b883e281c56d802a89230c2c24842f985f22e523ddc95b17211d7e4258b908e8726045c84739819e1ce2225c54908951cf648887428e27244c3af459d801e1672354c7bb17151706187893685831c4c16042df97160b7c2b544ad853e12b2279cacf09e50f061e088fc848f1fb412341c983921cf2241cb0d0b8110b621686a881832454060435d89060d724eacabf0e0a0d024e7c9f5086526f60ea854b15e614ba41ec83710792696143883704b90d5e5c48abf0bb60d5a359cb8908e22afc35945398b0e157c29c44e5971e0c2c27284dc92eb2e24359c6b30e0d24ee2c7893a92bb100402f803e92770c2c31c43a7874e2a92468c9f511a111065c488370e02110241ecb890e0220f240ac815033924de10784ec8d031c3c3404433956e10ca483cdad171236642618936920305740ac81f691f316345b0852e808b27b402241cd932a073445c466795b6280433342c18f4e0b0246bc26712352336096869c86bf0d7c1164691812a01ba1fccb8d11120d6e5c68ab706b50e9e62d8aa2841305ec0c48a5280cb0fe447c8208808b2b6c44d40439bde1c847058690807b00f40758065008a0e9a01ec03d00860e9a43cc30f117e029a437c9cf171904de20681a307c204da3cac03b078d13de27b8b9489230c3c4668b8c84cf227412f8db5127e37c4133849103b91e165c4870104491bf61ef87d489a31e5426846ef8a8e106429746a1880221e232bc9cd12e918c609081290e5903ee6fe80fa8473028c11c457d970e27341b74301970e18c4180455d96c60caa2a6cb8f06922ffc18144c197121c0419f886e87d30fa437744b589862e22256c0a501c506de0db842287470c2c235427b84da071437e41dd913a097c6da893f04220e8c13d8de704ea077446b849c890b1cc4265404d86160132080c10117290fe632b88fb04110eee5c68ac9100d0dde07782b905af044c16b834886032e1c4e685db0a4d0be6092848508b10a162a6830084e718a443d41e792022692027c22f009d060625a857d050a09ca0b4c5db0845052e5c689cd0bb6052c43e8168829719a441b85e50e6e052c27c416982d213d209dc58708e9044e1b686a080b30ad44ae404d85f2013422e8b87106e19c40b8870f170e26ec20f84e50b1212b41db83bb0f09013617c870f02e22e34026858702e2) (q (ReplayFast.packedGroup 6 0x119e5c685db137e12da149c3d90525115e5c58dfd073638144a841c1838224fc33f87571211110e07d8db50cfe28a46cd8908886b10d45c8443f971236642618992886b22245908999021905662ca815888673bac44744139dd62352208ceeb0b490f4e35885a087771ac476a43a5888616821bfce1d10e10dd670e891a86db177c6f943178bbe37d2005c5df001507b60f68df285f707b46fa42d583da002a125c89d0495097e44e825e8383070412541f3959207ca0f0c1e108cd0b0646b8b888577162c1e940138026178214acb65102109d621a8b90849b0c2c21941c785f62e3209ec1c70279091e59a89e2845f106429c422d922a15ca112c6470a4108061d28b8c83ef10445c34047801e011a05dc8bd0e7902e605c80ba83e71b042e58889164229020b3c70f157e0e9a0aec2b7071905662cb8a27111904ee382811b957e2d8445f8aa281f7070412f40f9971637ec2528a0881a314045c440b192262e4a056c27501f5025e5c48b8d170e18741ab882f034902261bf809e81032e1c4e6885c80ff21cc5c44071861622ca034c401147d00365c7858b104a00345c386710cd219b4508846b00d2016c45b8b91172606c402c8b8c80d32e4c0068b87142211ac5c88b630ce21004038838501020fa41ba80690cd219b461387c3171201fc5c680590bb62afc3d382d502ce251c4a2808912e624341d54089814a17ca03fcb91170e1a341808b8c80e300345c38a110fbe14ac28c840108d62e4403487c300e201fc052831680ff03ac5c587a117261c4c14d89e5049a23d42288305006a2e341238975040101c620080e3014a0c5a034c00d170e19a43368c2717261f0c034815d02b22e242a985db171901a636d80d1018e0b945c4869d00d22afc5c6406983ee1ab40cf88a115b6296a006cb930ae2161c5c78069172a01c4006844917222d8c2fd400d80d22e545c78571001a2e4c492808906122e340d8807e811315c42c3807100d22e545c98b650bf62e4437e8b8e80ff1dfc450841280e32c0c3d387a900d22e545c785710b0e2e2403f87a117162bcc40d880f100607540348b95171e15c42c38b930f86228403884490e822e3203fc19f0efe03e4224830b08022e445c684c5077501c65c988a117122e544f78b91052a221c440854114c614543b7872501fa0aea034c06900e22e3c2b8858702760044006848480e32e2433a867305ca2d943638b8c80d301a45c48667171901a63e18b8b0f42114418b80a51726191c42986e500d215c45c78587089204ec4f8830b0a3214ac0388b8d080211245c884c51166034406180050c7626d4075875b00b60ee408f88b680e32e4446f8b890e021a7456d876480d315c420f8b8f0b0e00345c982d30da6112409d89f1061610045c88519171a222444188df17121c04034820f091e02245c583170dca214c323848a80d32e3c36985710b0e003409d8011016215c42c3841f171e1b4c18584491722237c169813b171a222428c8b890e0222cc1f3888310fa14ac28f840113e21f0c05281f300d204ac22c8071148e2e42038c69d044a2e3c200830b025611b422c845700e202b404b849900fe018415d829f0ade258a034c11b0ae22e3c20f813b0a322e242c3830b08922e445c6852b08021f0c160819f034e03e406f88b700d2116422b83b709321b3c192861b0d3a0a1c418836d036618c421f890b15de1de20f9c11b0ae22e3c20f86d302762e342c3844917222e24185888310fa14ac4f887c315b62afc11685710b0e107c5c786d308922e445c688890276146420089f105a61f0c0958459148e15c45c786d3027614641698b8d0b0e11245c88889083e04ac22b84590616237c56d811b014a2e24380888310fa14ac200822508da126c2ae807100fe03e446b80610ffe07ca116c2c10d9e067c34e81a7138218c445b8b8b15de047c285813d0be902c6242831681132e3c2c3830b11660f9c1fd813b0a3e107c0588089045e1cfc257822c891f2e44589875f044908be5c7813b0a32022408f89e081630a942b74089971e04ec2958519045e161c18588b307ce0fec28f8401116e180402d84e309b60e142a6848f01e602240584a47836627043188b8b15de1d84485840d0ef11b3e5c4870105821b3c2814815839608ba300cb8f09da016c30046d3971a19cc33a82e516ca1b1c5c4407f81d601fc2764601833a004440a43bb97222e341dd86d30c0114565c98913034a0b1c28a8121075523863408b8c81f7238407d49b5857203144da457196c6280445d8b8c879f162c2244081879e148c1e5400d802a003449a808701020e242b84a3f80be08e251ec0c7017a1712040c317014a0e240404a3b85a6205251cc121025e15923adc243018600143ad824689171a7424547c3966a2e4a332c12b012a1f0c33240ed852e03b251bc2af0c0510d65908434844b2e2434e8701106208940d285d905e628d6211812b076e115a4c7c0c3017a214c37288d08a632e2c3f486a30db201842b080a501d50c660e985308233046418c45218c661f844be85208c3b2e1c2ed812c8b132e34453861c8263184c09844e98ce2095a267c5890909101e20384e9099d1b2656d898e8a03140428144118d9210424ebcb951592275a05bcb89016e02cc56485d30bc928be143883104b90f4e200837d07a51fa63f482351715) (ReplayFast.packedGroup 6 0x26cc4ff40b397122afc2ea4071878e1724499828080672e345b38b6316ae2d7c2c68071016600cc06580b5171a01c40598033019601842c68b63140e27b41d48b95106a100418e821d0442038a05ac85315b62cfc3728b8d016a05fc050845b034a04fc3f3812f028e295c0cb8a4f041e018438c823f080217bc15680df157e2e2206fc0fd061e0c0c0f380df14ba0dc40728b870b5a06e44b080a707dd037e0ca80de81fb1004527820f14ae2e3455388af103a15343b28b9103ce063c21d81650a22258444481950e59039620088a9116622c41f483ee81bf22c437040d38a8a14da065c58d16c62d9c05a86e50e32214c56d876902b61d7459f8401025a034c0658a0713da0ea45ca8835013a0c72065ca4f0aa205fc1078385042e08d405081a509ca04bc081830f116622c422580c5019607fa069cb630b1a2e1c06f83a901a6077c41a40df970e2d7c38c885315b61b9405a876902c2056c59f817f14ae063c0d28197025e04fc2d680df10120ca42ed8b8881bf1f3c5c440d3940e27b41d48b95018222945c840338dca2b6c42980bd0186043c38c885315b61b942c68b6316ce2e34038812d0802034c2248b9101be197459f80fd01ca293c10784e502060c3c31e8c4d0b820f2c262838909fa13bc26f81ab03420f9c44482931432039c5ca80a501920ccc01982170fae0e02087c8d11711040e56d802b1711039654a8a7d0c35034e5c68b8701a5037e081810e81a71c645c48abf106e0ffa05acb3f0dca2b6c429871908a21f6c0528401025a17ca059c071167e1b9456d88530e32100409681c3171a01c45b180e50716069c1be8b910e32214c56d86e5118604b42008389167e2d5c5af858d016617ac06980b5156e29f45ca85510fae027418e40b58c3602d459f815b02c217140c9818d17420b3426940b58eca02d40ab84cc816b02d444f81b2816b069c1c389350bd60df45c8838b171a230c59f86e5058e06944e08127025e17ec04e872d140e252a059cadb0166263c5c440b3971a2d9c072871915b6230c1c5837d17221b94429876902b605b406f88090eba02cc05a8b3f16ae2d7c2e281e500ca028430d8a7d02fd07960ad883b171a1c645c48abf009a186c2f282a1031a0914229844f0da1070e22887db014a17ca0d9c189141505b638c88c30bc62e22072c1a716ce10040f2871910a62b6c372812d171a230c2c68b6701ca11d41508b950c4a10040388b630a5a02744298333014a16345b181a701d603142a387e2825b018427f40e5971a230c5c384010e3220ec05a87370bd201842e685d1034e01c459f80e507120e1c1be8935172227343958b950fae2d8c2c685490a6a2cfc3728adb171a214c04e81270aa229f435781a506ad03965b38b8d11862e1c20087190bd201842e685d10dca2b6c4298b630b1a03945c685d11186069c0e58935024e15441838a0714fa0f4435784f5034a0b4c30682db14150396072812d106e2e22072cb8d0ba2230c0d38965172a2adc15084bb103a2e4204ec21d0442038a038c83b16ce2d8c2c681d50f3e1e7440f857b0c0220ec2bd879f171a1e74453881f0e3208e45c687190f3e1e74453883b0af6207c2e68adb0dca2cfc0388b6716c60df45c884a31e063c6441d857b034e0b3c1c58b8d0e321e7c3ce88a7103e17343c58805104607547638b3f1f523d0c7fc858d140e27b454b8a7d12be2e547ca8fcd0a8e047c29a850701a610042118eaf1bce165469780fb03da165c19d8061171a1d4422180431bde25241d288ad0706169c20284a70f06200479d8f2711c610cc0e185bd06c63b3c4938eb9109a38146fd821b043a088404082c301ca06d404e407182fe1e1c527820f14ae2d9c5b1837d1722128c7818f19034e0e2c1c4878b1bce201441181d51f52214c7fc8b5716be163403080d31a5e100407d81ed0bf6110c3b284b90d3637bc0c781b30c8e28f404085090802379c2ca8adb171a3d0c078820d004a05b42008b8d061601c42628549136905b61508aa7172a0edc2a387d702d908367638b8d131616247578b8d156e2a145ca8f951f9a08322c4caa713e6186a284c3850ac2065c0b08ba1087606342c48b888473178c5c4412d880228842a4812d0a521ff43fa809502fe295c11c8509034a02940a84601971a229c38c860101a611d451082a10a922e54297884b171118062f18b88841b111410645fb841e2b6c5c684e500562e22283c5e3171103465c4869d034a17640684469833e11a428345398b1614e22fac52702461aa22f3cb8910621e122f0c6470d510ce659b83388bbf219c5c645a590ea2e3a208c56f082116861258a291b3515ce26189090901110e6d684428ae310cc2b7cec71d9d1576200876085b32e4449087b0803f2e341d781c7033d005e0bc801e802b2e3c00b80150cf60b622a9cb95082e117a2a0c30f11c10486090812f133511be528896f08dd092e125893f0cfe1d5c10845398536095a295c73304da179a290c48110ed147e2c7850a8a2b0dcc426837509170e6c245450b957e16444e845019592198227fc05f0eb9138e089834c89b725ec3ba877c87c313fc5c4435f86be0da41f0435f86be276a210cb8f061210840ce44af837a261c4c181a48937210435f449984221202247c889136e1442246c3870e620cb2245cdfb090112165c588530919))))) (q (q (q (ReplayFast.packedGroup 6 0x10045c68b890e0a008c5c78b87083a09fc5c68b890bb62afc2008b950832074c2a3825d17262ce44e6800706fa171c43c86250ab620bc1ce83d5074212640fd8021025627ac5808afd0e461332010c1fb040604ac3df8412800f3d0c5c98b95170e107413f8b8d17123b1c68c825f1bce07b424e80431bde09746fd8e05090a0dfc5c78007139a176c55f870508022ce45b187a10bda214c41b8357031e0e5c39a873702d202cc18782ff0e3e06c436f82c7059e049c02d869d00a60b042e08322800f389c1ba88931d5e3ae47678461048a3e542018283100e10444e689131b321c142618fcd1b5a3c0c78680ab119e2bb46978739039a001c2ba80210e5d008e5c88879004512665ca84190a8e0a1c13289eb015d104e34e84cc8647061429e402394022b6c34a8aa6800f379c2ba8023003a16942c1800685931c1441f876d02d1063e5b1818f0bd909fe5c3841d03a628045c98b3915b61b9452b827f04ba2e3c2008b890e0a2e3455f89d5097a233c480830f10f22bf4576832312b60b2414f89a501650d565b1800d0bd9097612e8b890cce2e3212ecb87171e2e4c20e8b890e0a2e540e28297134a2e3412e822f095e1fdc5c888eb016612b457688ce84bb2afc20087051672280456d84bf06aa275413f8b5110f22e444898adb140207145c3829711e209745c4871d050e00ac467816908262d6434e8b0706021a2c19f44859b5a126220ecb89083a199c5c6441d97122e3c5c6841d17220df45008adb00560c3c31c441d9726244c5c78b89171a2e2c0e58705170e280456d88cf00562bb4209c30f0bb62afc38282970802029c4d283ff02a612b21b5c2111b31001e1b5800686f33e545ca8b911e0606cc78684131e46101420e880102ce230414685b71e5e3cc41bc83e113221214124441188221be20e6cde71a32084424081cd170d118e6f3849d1bde381412f81ed00860dfc231414b970e2e344e68b89106e2afc015814b012d122e4a8848b06fd12665c48d9909861262055c58b015512e62c7817906b104f60bb813c81570cf42bc841d10022e4c78c84a3082615dc14682911f3a101405544ad858e215a0e6c1cd018612b225ac6ff003d10ee55c8705155102ae14485bb087602aa257c37d045d12b66f388b912a602b2253c58b0321127612f85a0892b0c5c39044538536257221bc4371f3a0f8421d845288ab23047e68454891f2d54247404595720112234c705054110267e68408881f05c40b983a6879f103c1e78468891f26e442187ee844f292c5218fa91f7a089a1c8c3e1051a0e42219cabf0c950e464a78432816f02dc37841679f2a0e4205bc167016e237c5c741679712059c4ef8b8c816f2e245c680b70cce059a242c3cd0cb61eba234c3cd0491116e3a58484816f2e4405b8b9508b6074c11e445b82ce277c5c643919f3a0e4211ac5a70caa101411a445587c210ce7e284330491114e7e281f5086710241e643919f2a2e5421981f108120f34124839108a316dc21b833d1f51113e7ce8432889716e47e14289851216d221dc2891f6910de3c185b488671e0c7da441d9e523cf2209cf270b550b5616a859888070b542cb400b8016165a1f0cff90b010f3e7fc8584879b3fe428643cb87d216444cb83cc86e70f2c5c843618a9e067a1afc3a908d107064bb84da834307040d041b98afe06e20bfc17f17150c461b0835e8027003c00940178622005a09ec41d027905a60b48b88865f346c3e282fc8587240c25741878ee6108a0b3cb8d0b160b0c5c7816700d20bfc1c3852a82cf2e3c0c38b89009a2afc1618b930e26059c2c88adb125e281c05b8b9500d2100403883870a550b0e5c98b8f0802017c32c80a50de5079e5c58b3f03cd06460e986ee830f2e3c1e78b9082c3184c282410791b20b3a05bc37317121c3c05b82c3171902de2c5840306e627b45c78b891726041c5af80b71719041e1978ad9171a02de4f68b8915721c3c41886c1020e2c841f080bb016e22240f98501114625f4319819114be1f1c0b0843b0c32061c13a44038b162e442248b8e86e7161c1b943cb92fa18cc3a18275122e28821b9c373171e01345c4437397222e3c18586fc854f156c153840686e30c1c18681c281a70df40694363971a176c19184b686072e1c338870f0b350b36437852c85872d9c24e42458ade104a0cacdfb17161bdc49e8195132a031c12242ad9a5e1152071c58b01c50a4e33d88da804b384c3f48e108047009401185a4803b006c00e85a4843b2e44163821c83d7123c5c641e783ce12b40f5424586d61cba11cc6450c46134211ac801044f3fe431f42178f36085a10ec62b122a1cb210dc87d0e6d038e20c80e2842f190c0cf420d824e06920ffc9bf144100ce01988ba83cf2e2c59f85f082b737f40ad8b8a83cb24ac22b41c380d2067201cc401007219ea071c37d0a8a1a7a01cc03901c503965c8891301c9065649e86f70b7a06520dcc55b080610da0d9c89302c906ae75c818c834324ac25a415b9256056a0cbc92b06e50656226899483270c2c2a0418f8e6a1a020c6c3bb0ae105fe0ef822682db2e2c6fe839b0929059637d843282b738141cd884c82af17643664147921e0e3209fc55b0aae2e7a087c7710cc5040e5c380ef123903f61c2875501d503964e38b9081bf229c39540cb81f2379c02140b59712) (ReplayFast.packedGroup 6 0x1c5a0accb8d1712001c5c381d3157e28040ac83550a7105660b7816b0dd60b3c17f40078b16001a09ecb8b0f422e2c4298710826f07b4201412780c21d9a07fc69d001903a61d484be811329cc4c540178616004a008c66f02b1003651a807e800f00340038b950022074c11e40138802029a008cb89171a199c5c78007001a0c2c20080a6801b00340088b9503a6286c0038191171e13842008389070e1cc423d847d00261082008c00d000e2e545c88b9301d22e2c0088b890dca2e1c5c685db002e26ec20f8547048e074c40b8adb117e2afc05684f505a60224143825902ee05e41674011802e00445c440e9802e00340038b950a8e107c0e988171712008c0084089957e1c145c385db13d621ac04440238712123200bc007172a003420f85471726091c5c884a303a6205c78c8fa91712130c6978f031f2a2e3c6f3849d1bde097c0f68043080636b45c38f43145a0e241c383e90e622b6c1938b8d1d5e176c55f859f13d6005c20f830b0a8e074c40b8389070e1cc407a8401145a14d41c082970532259c3fd808f01d2039c10f805b0b3a284a00bcb8b1bf61b947028463074a0e0c2d38405015a008c5c586e50e02214c07f8229002e1d92011ce271b3212140e683751d7621140d58f0d0caa3c8c400828d11823e742db8faf03e21c1405983cf1d8e008a056c175030a294200bc1a510ba20840934011970e20dc181400d970e2e240088b8f000e003400b8b9117262e3418d8b3901622afc0568b8d157e2e1c2ed89bb117e26cc25b84f505a604dc5ca8547082e0be4216830b03a6138424f817702f21cc42a982cf0912020c23284e2826f0c9c0b4859b0d3a268c3858300802f2e1c5ca8b8b039608bc14b813d134a0b3c18184b880232e445c78007171200345c980b1170e0c2c200801716722e344e685db157e24ec00883890e621c1419381530baa12b45768af306aa0cb41ac829f0dca0cac178816c802f2e3c200800706162e1c5ca8b89001a13845c581cb0abe2e342ed8abf046604f414b89a514261c140b489eb002e016c3b9807d026d06363a4812682db2e344538a910dbe04b40938305058225ca0b2c17702f2284a006ca0117262e24003800d0cce2e32006c1d3166a2e444898b8f170e28b449d83e900220e243988adb02da2e1c49d801107121cc41938a2d07d22cd4380800d171a176c43d861d157e108c1ff81530d3a060c44f888302c905b6196825717160a7c372833905e2228431087f5131a2bcc39c4165830a23120acc66b05c9052e71381b30a2a0daa069cb87106e2e443dd821b0c3902b65c685db0e0612d2055cb870cd609ca044cb870bb6054c21185d5170e176c4dd81a501020ca418088ef09d1018e0c584fc80473ea47ca8b951f82112c2228291003a25b42bb4007800e074c031894d171a022445f8b87172a001c0318b931722074c3778b890046151c20c89fd0f2621b41648abf14362b6c23b847b074e226c5228a4b16ba2d5456d83c51342145c0e08479037624141a640899f2a2e5400380631e322e4c5c884a31e06097c6f381ed093a010c0448e27129205646f783451bf638147e68b89090a0dd41e983830b4e3d0c2028d990986008c6d68d2f039a3aec0c686551002059c1468f231e1a2112031c063171a001c5ca8b8f03a610040aa8b8910f2212a031cb87171a2e445c984a31e06008c59f86e515b6097c6f381ed093a010c0448e27129205640038fcd1f2a37bc6d6886d015a22fc4878b8909862afc01583a71e323b1c4038d2f0706169c6cc82110a2a06cc32a827d134226bc0558dfb039a1bdc7868f230546089c50580630a2e24044b483a8815b0224003886d17262e442518f0300462cfc3728adb1f522e3468c825f1bce07b424e80431c4e25240ac8fcd1f2a37bc6d68b871e862e246cc84c3157e084428a8f1907a60e0c2d384051d5e3ae40d58655046a20047dd8fbd02ce2374480828d089a3c8c78688451a5e02b2044c023000e2e4c5c78b8d0112074c4a68155140e00ca044cb8f0802008c5c888530e322b6c372812d01121c6401188530cba2b6c5c38b93171a2e540038b8f0f56034c05d871910a619743208b3f0dca2b6c06089cd03aa07640eb8689024e19ec0d287e5058e014c441853d0d2a291449788c3047e0d7c2f782a90482176c0c240d3943611dc23d84ed061e052a044cb871726008c38c8853171a2e44060865d15b62e3c0198a05114e052a011cb95000e2e2c0e58b8f171a008c5c48089117e212c0aa408981a60224213884680472e345ca8b8b15b6151c5c98b9117121c1455f8023121e22fc4258aa5048e02aa011cf031bce12746f7825f03da010c22b8403050637f47028b8b0736008c713884d07a60e0c14b8b8d170e2e2455f870509862e445c984a3172a001c1a28fa903963f347ca8b8f1b5a3d0c200836b1e3205b44d28ebb0baa0eec2b88235069e111418087c900aa0e12055c297157e1c145c389cd039626844d789a50c3a175447587b280472e345c484c317222e4c2518f03000e2e2c12f8de703da127402184031bde115c1418dfd1c0a0e6c7e68dad13be3c644038383004621dc24240239d8e3d0c7818b95068a3ea41cd8f951bce34645c3889302ca0de411a86f71f763ef45388a73089a36641564021914e2752003c007171a199c5c44007971e)) (q (ReplayFast.packedGroup 6 0x162c01b8007171a2e245c3803f00722e341be82ff000e2e242348b8c807f2e4418f805c80732e3c1be893b171a199c5c44037971200dc5c58b87000e2e3c01c8b8d0092162c5c68b891592176c14b89a5064a28cc35a803d06fa017201cc03f171e01440038b87007e00dc5c58039171d00fe01b8b8b170e001c5c7803f171a162c5c48ac90bb61004025832d064a219435a887900b900fe02b803717162e3c5c68b930b0e001c5c48ac9170e176c4f8840100960cb4192883d088228c401f800717122b245c385db064a285c3808b930616107c2c3837d04ce171c23583d110de05f4466405780ae001a024c9f5027500e65c68b891592176c0ed85ff137e2e4c4928049172624940bb8179083e2e240ed8b8d007226fc2a38ac90bb612bc157809f13de091c3988309058a0b6c3bc8a5f144a288c19285031092043c21c4049972201244448b0f095a1ad40af4057971a00e45c389bf17122b242ed804b064a28cc1ad404b850e20dc12c4037971200dc0ed800707662e3c5c68ac9170e1004164858b009601445c98b3900be0174257805680bf2ce44c086e505422d645a88aed15f6274c43c8a5d14462e4423c859280bb2e345c887d11112273458782d9114d015e2c589f508022e345c48ac90bb60df40098879007a28842488aa70d5e28cc57e84cd0d3a1d340c6405186160592025cb890cce2e32024cb8d17220fcc10987d0806f2e3c5c48007170e00ec2c58b89171a2b245c385db064a1af45198a31006e1c14059803d0fee0df45c9803f895a2e4201ecb8d05fe28842fe403b850e20dc2e140398b22161c45f89ce806f2e1c5c48295171a26fc56485db04b20a1c1928a3306b500d61c383890e6614e200cc587083e14da00acb8b033e15ec36f82de800f00dc5c78007172a073c00a8019094e0e24167867b02de014200cc015000e2e5401b81cf171e015c2008067006a0c14001803d172613ac1a4820f12261a84052867b05660eac16381af171a136414d8039170e2e2435b858b1349005600a8037172a001c0e78b8f0f56129c1c482cf0cf60174024804b00321a8422982f6802b00f40038b8f171a00fc5c48bd902de05c40b980370d42017c00a840101ce1ccc33c803b0a1601365c48b87171a273417f89a500ee023a01fc00700e200f401b8b87171a2e242ed8abf106e02442be8b89171e13ac229805f08020a6c026803f034605b430d407197122e3400386c30d8a142a01ec03d172a00dc5c8837d094d00f65c48071006e2e54003803d170e2e345c88b8f06f613ac0e78b9300e60954127873305fa022c34740738bb620dc55f870f036e015c2aa829303a2022c25982fd0846029409581fd040e2e2c3d08b3908b501c601e8b95006e001c0e78b8f171a015c2758b8708021b1414d8067006a0d2c18780391712176c55f8071000e2e2414d8b870b22063c4d2817308461d4c1a04071881e14e2026c29b00be13ac09a81ad0c42061a01ec04d007a2e4401b8b9502b2162c038404d807a2e4401b8b950832001c2c5804c807f2e3c01f8184807b2e1c0038037172200f40398b8f080205641be8b8d17122afc5c388370e1e162c0ff811b10f21cd403a403d971a0a6c0e98b9508322e442aa8b8f09d62e240578b8d17122afc0e98b9508322e3c02f8b910aaa13ac45f89bf08021fe423382d305f205ac291803d030905ae5c4829b172a10645c7853912ba05cc4d2816b059502be0dc837d0a72162c17f81ff0c4a05cc2b689a50ff20f5417a8265015d061616b81a282d704ac17a4159970e2e2441b830280e700dc5ca8419000e2e1c2c68159171e16341538b95083215545b08b63031e2e340b9840106fa074c3128b8907960bfc033871b07aa176c55f84f500e602bc3da4159809a2d9c038c419171e10041be8070809b073c14d804d146d02be169812b015d05360ac86c28237064c1e34091971a22f40e3408f971a2e2455f88eb016900de01b8b9280ef1a34180404d82de0d6201bc58b171201dc01b8b8f171a0134187830b0326316c048404d970e2e342ed8037106e01dc5c78401000e023c5c8804d017615f43878abf074e2b6c3c040918e1e183a047cb87106e0c0c0534077806e2e3c03b40899d9e01e2040cb8b01822cfc2e885d704320ea4371855080f33ea47638b8f1f2a2e5411a83791f763ef449e8497011101de5c68401170e20a4406882706ae0bf40b48b890e4e1ca403b8b91139a0dbc040882f030a2a3454a88a7029a225203bcb87171a0bf45c481690e5216341be8879079601d63088096806f001c5ca80370b16074c29c816f02d60b3c2a3852f17122e545c682ff109500de5c38037171220dc5c6800716c60c0c42f8b8f0a3e013400b8b90806f00dc5c581c5171a001c5c7805f170e2e240c881db02e205ac0b78a01157e046c20086a10a3e0dc40e1856d057a0f1c1c28077082a09bc13287b500f201d427784df011e0fd409583f701220a2c26b419197122e34003851f0d85063e2c886c282db0c3c03e4077971e100431c879500ee137201bc58b006d056645a8638806f05640e98b8f000e0a6c57e8afb17122e1c5c685db172a151c59b86a108022afc5b18b6106b2194403389a5014a05bc0b581db11d60b3c17a83c705fe2884095867b06e20d044178611006e06940fe868d0fda149c2b38183149a) (ReplayFast.packedGroup 6 0x2e3475c81ab0111019e5c586470fc21aa202fcb91139a039202ec1730a7100460088b8e80732cfc37288531405007e2a588c680272e1c5c48841171a176c4df80490c6a156401c4011971a0044003801312d62e1c41989cd1712176c1b78b8d1712176c05c8abf0122067a009cb8d0022001c5c4858b00260cb45c385db1082273431a80b9157e017402880ab0ab2007a02ecb89171a00440038b871082162c009832d03b62afc2ea88eb05ea02e42fc8b9308020e9c43c811d0f8a12b2026cb8d000e2e24200858b170e176c42089cd01722afc38286ab00be1b3405a88a710f2087201ac58b006a076c29c4013800e00440098b8b162602c4374403980722e32009cb8d0022001c00985f91711004e0098011000e2e345c3866f0cd600e65c480b90bb62afc00f401380262e545c58b87171a00444e680070c6a00e42c3830b047a00f4419871911ce1f7c1c58b9308362e242ed8abf08461c24069869c8073162c01c403d800e2e2c5ca823d0b0e107c5c38b8d139a18d45c98b891082176c49d80510716095c55f841b053e0c9435d86cd0c9612b42a587bd13fa185a01ccb8d0022001c01c896b0e322e1c5c98b8b018203a201cc00717162e1c0088b9309463f347a180131f2a2e546fd8d1904be129416a8eaf171a389c19d84011712366421f8abf09861c1417d80cb1a5e3b1c4a488ad074a00d46d6821103421ddc75c84111d9e06541228039074e21e478c807880733d0c20c833d114a3c6478186551e1a200401c403588020a6c01a804d00cd004e5c5803d00ba161c008803d1726243c5c68889170e001c590865717161edc21a805d047a004c11e837d06162e344448b21139a26b415d839f156e14bc3038a0702c101765c38b8d002227340038635117e182c02e8b93121e10d43db80130f9a204c1be85450b160b1c4ac89570a661b7202ecb8d111222fc55b84470cd61cea01ec007171a018c02e4013971a22245908b87139a18d455b803d00260f9430986b9058e229c4aa872b0ba20ad2031c30b0b0e2e1c5c984350802029a02ecb8d00222e1c003858b172610d41be8625073e14bc17f81e280972e345c485db105e10ca01ecb8d170e175c08281f6802300f45c88007171a2e1c2c3837d0616012c20083d1002200f41858b9106fa161c5c68b8708020f4400388330746018c5c6803d06162e441be858700b9018e5ca823d0f2e2e4c38c8639041620ac4278855140222fc241886906ba27644d84011865a18e40ed8b8900ae21042ed8b95009208f41f5841f0a8a038c5c9886f04160bbc1d780010cde268c008819f06c2228436b82d30cc603fa000cb87171221042ed8049075e015c5ca81db0c3a14a404a84870e62000416282db033e00343ee885b0b9e1d1c3a7846e80bb146c31c404b807a2e44003804b00ba2e1a02fcb8b170e18bc3f085f480bb0c2c1be8587171a10041e8887917262e2c3c88b8d16722e242ed8abf105e1b3432580a10bc1015e24d8b88809700f45c88b8d170e08f45ca80071712210435f4049970e189c054403d807a2e3443688ce807b162c5c8803d172a2e344528a07097e1c145c4403d807a2e344f684be807f1c1c5c4403d98762e445c6837d0b1627b4376824d0c7100e6791803880771eac7c940398b520a342028436806f1fa434b4013971a27344fb89f9033e229c4fd40078b1600dc5c48b8d000e2e1c009803905fa1ad44a68a1f172100e65c68039007a2e1c0038b8917221f444e685db07f22b245c7888909fa2e4c187863900760e2c19287bb0e0a17fc35a8109022a229a01ec013006e253201cc013006e2e240038b87007220dc01f803c8073001c01c8b91007600fa01ec94d172100ee5c38b89000e2e445c780130fa20c3c5c689cd0bb60fe45c98ac9111213f431c8035007610044d2838b03b60a7c14b87bb0bfe2e2c02980610c8100e600980371299004e5c68b871712001c009815905fa1ad450f8b9106fa00e439b887f007a2e3a01cc013000e2e245c38b8d05fa1ad450f8b9106fa00e40ff8b8e807300dc009800717122e1c5c682fd0d6a287c5c8835310de1c3c41b816906ae2b242ed85250a52187408585cb034a025c0c1888502ea230c45381190a7a04443534013802600e201fcb87171a2e242ed8ac90122273429488ed170e2e344e6888917122b242ed8529057e18a435a89aa80733abc12f8de7026e07b46cc824b0086167c7138949074a3c0c1c18b871712001c0248ec7171a27342ed83f91e862e3c3e8830f111227b41ee8fa9006e37bc5648639029a2e4c78c838b1b5a128c3dd84c30e0a17fc10885150296177c75c86551d9e24f47868f23007e3f34028803906b22e2c14f878e80272e1c5c4800700922e344e685db07f22e3c3e8830f002501265c68b9100922e1c003803700962e2402b837d05fe11a202bc017171d012e5c68b891592176c4df866f0cd60804238819f03621ad415f8327008a12a40bc8a3680932e3c01b8b9100922e1c5c481550096015c0038b8d00260c3c2344057800e01145c4404b89520c9a024cb8f172201241be8b870d4a2e344df8624809300dc5c8800706a621bc4f68b890e0a2e345c48ac9170e176c466888500c500e65c48007170e0cb414b8051134a00e201fc8010b520aac2d9839080732e245648b870bb602ac41c8324806f))) (q (q (ReplayFast.packedGroup 6 0x9a2054cb9113da0dcc0f9401997162e3c053829906162e245c68abf0102077c5c988bf00322e3c18583df057500665c8808b121e040405d89b70a96308c42580190c0a0e041c4838707861cc447884c901ea0a5c1748b67143a1dfc11c827701e60ea442c870c814f2e4c5c78b89171a2afc040866708922e440728b1307d20874516800681432e4443789e9056e0e2c3af409f83aa079a04ccb891b3215ca04bc6470ac1024645f862c81172afc040808b172100762028f95172a06cc00e402f812a00ba047cb890bb22722045c9b7028d022655f80bb15b6277201fcf950bbe0d3c01f407797162cfc5c4808900ee232a044c0b704f2096c491408182ae2e2203cc851068501de5c587e10c8e019c102891e80eb110c6d68b891b32130c484891880e7163c028832c80e321b432e400b86da002a034c3170015018e19886c880bf172c59f89230fca09aa01dcf4310020aac144803504920f3401c894f089e00ec7d4404b9f52012a02bcadb13da10ea00ec0d90caa200401e88c1051a114479180351252092400e83cd088a00e201ecb951f2a113c228803504920f3401c803d067a3ea434c404b972a3e4c1ee804a802710ac009404d832e122a009c57b0025012e2d98454809322b4471865504fa16cc01a8249079a00e4460880105463d0c7918b671252389c498403f91c616cc32a8035100209244608039079900f67e3840880733f1420440359f9a0f82019c29f0352049a006c7250019008e3c5803880432af4247401f921e22c2009c013033d005e05889f5161e2d8c3bd400183a60002009c6df0725004606f8b8c800f2b6c1778020800300440008007171a179a008c00100222d8c0098017047a2e340038b91003e17e45c4401f800220a40084017971e004c008800116ce001c5c680631729004e5c78017000200445b18013003e1634452842716ce0af200fc0110002005c5c68b95187a16341be82ff0541005e0008011170e001c419858d171a2e4431a89cd12d62e4c05d88a3002e28141d48a070e6e08b4171801e802f004c00080111726001c00b80011052004200bcb8f171a2d5c5af8b91170e2734263809912d62d9c61e88330b1a2b6c2008b87172218d44e682e3002e2e1c5c88635139a0b8c1878897116218ea00bcaa711ca008c00b863a804710045c882c7139a2ac4472863b115622c458c867b076a028c3e9401783620ad2009c001000e2e2c3c5801116c62e1c419858d171a20644148013002e281c4528b910c6a27341718b93003e185c2a389fc802f0004009801116c6163400b88a508322e3c5c68b8b00662e4a00bcb8f0022000440c8829170e2e340038b91139a20cc31a82e312d62e2c00b838b1726185429d863b10fa005200bc011000220644148013170e2e34003858d16c62e444e684c7106618d417180170a96100404c896b17161e2c5b3852d078e0bfc297853310de0c1c1868427033a06bc5c986170c0a24440408219034a24e41af8a7902920824288401f97220b1c4e686350c0a069400f8a2a802f2e444e6863517161e2c00b80a1034a051409185130aca0e2c16640179722273431a82b1118e31445c9401380262e345ca80110002001c61e858d16422e441be82ff0541004e5ca80110002001c5b18b870b1a2e340098a07172610d41be860280272e345ca8011000220a461e80070b1a004c1be82ff0541004e5ca8b8710662e4431a89cd09ee131c13a82e3064100060008007171a2e1c5c488410d5500065c78b8d000e00440098023006a2e2401e841f15ea16345c3830b009205dc0bc82cf007e2e442a280e305de005c4df89af0001012601180110b1a0cb201fc5f9135e24ea01ecb87002200d45c68007172a2a7401f4035971e2e1c5c68007002600445b08b9317122afc2ed858d0d9a017c1be8adb13aa0c3c31c40238046004c0088b9315ea2bf4576858d171a0bfc5c7837d009a2e42011c023170e2e34008858d139a2e441be81ff171d008e009801117262e1c0038af515fa019c0254013802600d4008858d007a107c0118280807b00d40088007171a2e1c5ca8a9d007d004e0038035002216345c58069083e00f40098545172627f45c38b8d137e2e242ed884100922a1454e8a9b01721fe40a9859b0c2219bc4cf8163033d004e01e800700262e4201ec03500d22e2411e8b9100ae00f45c74069800e2e345c3803500222e5454e803e80af00440038b8d170e2e4408685f9134e018c5c74035802216340038b8d170e2e2402b8b95006a0df445282ff109500d67138eaf1a32097c6cc824b05f6100c19d80351b5a08445c484c31256124c4a483a5000e2e3455f8b870bb61b3442086ab00e6015c5ca8b93075a3c647e680110b1a2e4478189cd00260e0c7a18d2f15b6017403886b302b6113459f86e5015901765c884190abe0b740ae403580e62e3c008858d006a2e4402e88a5084a01a41c7405d80ba2e52039cb8d17122e1c00380110b1a01cc1be8057172a229417f884a80bb001c5c68b8700ba00fa039ce271d5e346412f8d9904960bec201833b000e03e44a483a5171a2e2455f8b870bb621047638b8f1f9a00442c68b911e06004c01a83831e8634bc6d6805709861aac36682111f2a0f6c0d087771d7206ac76785a9032a101478684fb1002059c1468f191e4501c67818ec71d5e) (ReplayFast.packedGroup 6 0x3c0c1c581d315b622643728b3f147a270455389d5172a04b402e8a4b140e151c6978f431f5214d4484804d003a0274032400f80362e34036838900b6003c034842f0b16001c13184cb17160a74147829f07c62e4c1be8b910716074c1368b8f080217dc2628019002e222455b853f00e601042a5854301b60fb403b8b91171e06c44308075106a004203bc35109da0d9c070807709f901062c5800707c6098c147806900da2e345c781d30bee0e2402d800f085e09b414f801b0802006455b8b9306fa2e442658b8b002e14fc03981170082162c2658b8b04c60a7c14d85f700c21902020c4ed00fa218415c804101d501de129867701b901d61298677020501ce56d84e113120fec45983e7096100665c78117172a151c023811f11e610340d186e708b2021400c830480372e3403681d300b60e240078069085e045c2c58263053a0a3c00d80f100e614fc5c7840100aa0c14089836506d200c45cf854307ce06fc4f380d7076e0d8c5c44073800e162c2658b8b07c61e8428c805101e2000c036805b001e098c14d829f17260df45c8838907160e1c1368b8f080217dc00b84c5172a047c03386f5171202543df85310c0901b60e9805b00d2162c1f18389001e10bc5c78a1115b623245ca8a1b08fa23ca034c05b001e162c00382630536132c14e83e30712074c034830f171e0c2c5088b8d15b624b45ca87d70a8e047c47983190772026c2b1806d0ad2050c0a04069971e10042c584cb17162e4c131829b07c6016c14f837d17220e241c58387171a1314038806915b61c643d68b8880d32e2c59f86e517220b1c0348b9507de04840d282510b9605ec56d8a5080d3003c5c5800703a609b42a3811f00ce0ee404a841b0c0a00dc04b405b8b16098c14d84cb17160a7c1f18b9306fa2e441c48387059e069c03486e5167e016c33d8b8e80b72e3c200805b17121e245c6870104a62afc262861b0d5e13d4329887d15b615ec3d6820c80d30b3c0d3858b04c6132c5c5829f07c62e4c1c48387171a22f42bd8333014a0c3c4f38b8f077a016c3f880c90f11005619b81a3009e04945c583b900d2214c12185651726192400a406b80aa03f2034cb391725019e33c8759033901661f483df00b22e42032c1971bf6148202ccb95171a2224098404d9bce03ec0f68443008636b45c48d9909862424026405196722e4a024cdad0131009e152840680470a8c78c8f22804309242c881f4800f162c5c980b71712001c5c685e70e0a09e45c785af0d56100456d8923087a0a7c030809f145d006656d812c800f2e3c5c48019171a01a45c8810100421004003838b016222c431e830d060e212c4e14007816e00645c68b89171e2afc04080690e0a2b6c3658b91172602ec16386e500f22cfc2e28023004e2e245c98b8d157e02045c7801900d2008c0248b911626087400340498e0a2b6c5c88401058e040459f86e500920a5c5c881df08021d7c112854b01ee222c1c280a30442016c3eb85348093232c44f83ab014a1f2c09685f2804f009c5c4875f00ce1ee43c687bd11ed009e465889f11060eac31d86491396271445380590c5a174c0cc84f10092009c47d806505860cfa011cb8f17121c1400c8b8d157e02040348b9117261004010830b00a2131431d8883004601cc03b402197262e4405d8b89157e020459f86cb0116243c01089b71632308c2e2860513461dc410b85d3009101a655f844915b61c141be86fd061618dc022889b172a15143fe405d933a26841d3404997122afc3264019971e2e245c580a7171a0064044844917220404024838b0c7a212c47f4049972602dc5c48b8d157e02041d68f19171e029c5c58019011211247818eaf1b3207bc5148dad092a01a42cf84c31a5e24240f283a50fd6077c14b8a2f172204042ae8445046e37f403a84010daa03b40548f951e862b6c382804900d602dc5c580a7171a00640448b89171e2e4c55f8081089202a47ca83ad1e323c0c7578d9903de28a46d6849500d2167c2618d2f121207941d287eb172204042ae8445046e37f403a840103be2b6c382886f01420c3c2628ec700ba0e3431d8fa901220ada050c86f17122e44080884b063901ae035830f098a3b1c02e838d0c763ea404880aa80d73abc5c48abf01022e4c5c882c702023c0c1d68adb1e321c14261802b0c5a212c0cc80ab043a0e343af872d075231144e589c51196174c27884f9084606243e081bd067d01265c98b89157e02041d68f191e0636640f78a291b5a1254034859f098634bc48481e5074a1fac5c88101088a2e2c11b8dfd00ea100404480a91f2a0b1c17380a50be6016c0248b8b052e2e245c88101157e077c43789e902fe088c16781a300d6001405088ca80931ecc28b875f0c8a2c6458f8ec70092041c17f404980c22b6c382802b0c5a29245258763025a3ea43b6819b05d60122055c49500d2167c6cc890903ca0e943f584051bfa2e2c15b855f1f5216cc01a8249079a00e446088010caa06ac0ad81e1065e389a048c8d3140e3b740248aa8803b3e541e987eb003902265c48abf0102077c56d8b930e0a1284048889b172a265c4d789a11352281c4528b9101160b1c611898505ce18141e180a50c8a17cc04480610ba6098200ccb8d1716029c0ef8b8f17120c2c14c801908920fec5c88101083e0e0402884c901ea)) (q (ReplayFast.packedGroup 6 0x6c270840d157e023c1ff812b0cca202c22c839910b601ec00a401b95b604f2002c605034a0254002806f136a01ac0d1401997161b643f4856a802f18140d28095000a01bc4da81a301ba01540188304801b002c2c5800703a6004420f828100122bc40078b8b08ba218c2a3826d0126080c37a846d010e047c5c7831517122e2c04a805108ea10043ea80c5001a005c3b785d90999005e5c889b708362e2c3d081a50c8e0cca006c70117161e8400c40098016162c00381d30022107c140800f17161e84028845d10c6151c1368b890e020024008800d120e2e3a006c00f1716002c2c5800703a6004420f828100a21e843df8b890e02218c2a3826d172202c42798b8f08ea2d9400b80bf0186176400d801d171217643b78b8b00a21e840588b65160a1c0420f854705a6250c006880b0f32216c0fc401d8b7e07ec09580d105e609c453d882d09aa11e200dcb890bb21dbc396809503f604ac2664017972226dc3df8b8b002e2834441803712fe0692004c09304061bd42368b91012a021c08f80b109e61cb418a897d12f625dc4bc869d00fe20b45c7847508021f540628009058e00660a788910d4500265c487010bb2023c13884c114f60b44004401792f22e2c01b897f058d00462a3800b03a6162c3fe8adb171a0bfc0158b88801f151c00581d30b162e34007800b000e162c0e484cb0a8e074c13684cf02f2102c1898b8f02721574027400f8ffa0bfc56d802b1711002e0038de70b160df41c3838917223c0c5c98f190946003c3988733171236646d684c303de0db40058a1500862e34757859f1d8e00445c58dfd073609ec30f8951100e22b43f58017004200642a388150b4a238c4ef86551e862004155802307ba00ec1468f231252036424288768033004401083870712003c3988b95003a001c136838b06fa2e441c38389001e1cc45c4858b172a01145c68889171e10045c981d3098a006c5c7858b11660f9c1be8f031e322e4c5c884a3000e379c1c38389001e1ccc6d6836d1b3207bc5c484c3142a010c0058eaf0b3e00445c5839b1bfa187c4a888070fd63e4c7a18405171a10042628b951112005c76388ad04f61cc455f81db0716238c32a88010096157c013802516be20345ab88e9076214741ca80950a961f644a08311003100965c480571729008e5c489df1e8636b41b68d9903de130c50a80430c3e254445688e30caa200401e828d1e4624a406c848510ed00865c5800703a608cc2878230803b2e340ed830f0541006e5c8872f0b4a25f4099851d0a961a4200cc02d0609005e1c38389001e00445c5858b04f61cc45078b8c80232e34007838707121ccc398858b10c6005c0388011141e09ea008cb93070e0e240078b8903b62e345c784010b16218c00880170a321cc455f837d0716074c00d8b89171a2afc0ed87331722001c136830f1186279c45e84c500c6006445e88c306621eb436c8a8b05e2197c4534019858e069430284ab000a220c04a8b95136a0064033401b95b60d0200bc0110b16001c1c38389001e1ccc4318b8f08023b1c6f38dad06da36640f78b8909862854021800b1d5e167c5c681db0e622e4c1be8b9109463c64781838b03a609b400d8b951f2a151c00e8a0713fa14d40388041002e01242d187eb004222fc5458f430f5a101401f88ad1a5e0132010c37d17222e4c1c38389001e1ccc5c481db171a2e3c200858b000e218c008801d00362e542a381d3140e14d41c580710092379c6d68d9903de130c50a826d008237ec30f836d00860084242837e80430df47818f1917262e4425180071bce0e1c1c4800f0e6636b41b68d9903de2e242618a150086002c757859f100e1fac76388ad00362e54008858b03a60e2c39881db171e10044318547003a01c41a78a0713fa3e545c6826d1bf6005c471865504fa16cc01a8021079a00e4460880100463d0c49483bf136e036401480250f0e249c30289b3005d01265c78fa90e8a2b6c49186e50fca291423b812d058e06941a4888307fa14f2020c1db172208541018693124602542628604805336b46cc81ef1712130c50a861f10ee34bc024401d8b160e1c1c4800f0e66218c038801b172a151c008858b070e0e24007873310c62e3c2008b890e622e340ed837d17220e2c0e98abf1726001c56d89230dca2cfc3f28aa7025a0b1c0d283ab13ce001405289b501d5006e008858b070e0e24007873310c62e240ed8b9313da01c402f4019805a00a402980dd0bb613f200bc0070e5e177c04680ef0a621f62009c5bf01aa24da008c58b001e218c5c7840117122e340ed8b9306fa2e441c5826d018e02f4067897d0c8e004418788c3117a131400b888907de0f5c09788a700261b7c2d78b3f0ac1005e5c98b3f070e0e240078731171a004445f8f430b160df45c88b8f08020c3c45e89e711862e4c323897d000e1a1405e87331d8e3abc0ed84a31e323c0c1c581d304da139c38a88631bce36b41b68d9903de2e242618a150086002c2cf86d515b61b9409683c11a5e013400b80190662283c2d7833480332e5400e8fa908ee286a00bc1ef142a379c6978909032e21dc0ee84811a3603346fd4011800e1a1405e858b070e0e24007873310c62e3c2008ec71bce36b41b68d9903de2e242618a150086002c757859f0e622e3455f81db17260df45c884a31e32) (q (ReplayFast.packedGroup 4 0x72426740058e3a1c041f14003971e0044200800b0b16001c0e98003010609b4023867b078e2e345c4841f0cce0a02001c00b00222e3c185858b0faa0f6400381d3083e0a04200800305da0a3c5c483e303b6003c5c5805110c61a1c0c08547000a06d43b586d9045600cc03e834b136a068c0758369014a04fc0a7815116020d1a002cb930016162c5c78b8d00220c2c3ea83f1000e074c20f8281120e2e4411d800305da0f8c0bc8177001e2e2c028886304da00144be86470e2e083c00489bd0d060812004cb9112fa1efc51c82030a3a021c51d40058b16003c5c58011000e117420f800b03a60a04431800307c6076c5c48b8f08ea0c2c4838b9117261f541ec8b8d07e208ec20082ed053a0a3c02886870a8e09b400280090aae0a143278abf117e23e447e855305a619f43fc80168013002c0078b8b002211742c5886300060f8c0ed8b8905da0a3c14e8b8f08ea241c18587d5000a074c20f86c9050100165c6858b03a6107c14080510d0e26f43d28b010f460ebc00286e515b61fd2002c3d9171a0fc45c8841f0aae0a143278abf03d20b4c444845e80072e345c9800b0b16001c0e98011083e0a040078b8b0f42014422e88630a8e09b40048af115de00343df8b890e022e3c23a8401120e0c2c3ea8b91098a25c400c80050006) (ReplayFast.packedGroup 3 0x200142c585f700062e540058b8d05fe0a82002c003172a002c0e9826d0b1611745c68b89000a2b24004800f111200340088b8f080211d42628007171a002c2c582fe800f1f440f589370c12094c0038b8f08ea10a417084e112e22e2c5c98863003e283416385b1036a1a8c0308376800f004c2a589710fe6281c218886f13ae001c0c58b8b034a218c3728b9302522e2c00f86470bb9004e5c68b95159211fc23986bd03d100464838b8e801f2e444838b8e801b2e34005858b05fe02c40018b95161e2e340048b891592002c136858b001a27bc02c400d971a22245648013079100261858b8e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000004000000080004000000000080000084010000820100084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000004000000080004000000000080000084010000820100084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000004000000080004000000000080000084010000820100084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 44, 53, 59, 76, 86, 91, 115, 158, 175, 206, 231, 235] 0x88000004000000080004000000000080000084010000820100084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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

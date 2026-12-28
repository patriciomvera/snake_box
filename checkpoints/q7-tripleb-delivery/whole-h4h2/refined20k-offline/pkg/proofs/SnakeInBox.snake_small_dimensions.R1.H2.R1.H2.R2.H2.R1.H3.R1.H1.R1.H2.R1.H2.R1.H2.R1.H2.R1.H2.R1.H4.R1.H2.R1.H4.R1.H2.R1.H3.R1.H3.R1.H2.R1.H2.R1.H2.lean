import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1706d929e)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1742a845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x107131) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x104a07) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1b432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722d452835)) (.fork (leaf 0xc21742d84d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c63867)) (.fork (leaf 0x1a224446889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15787e)) (leaf 0x1e22c457891)) (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023846c8d1)) (.fork (leaf 0x13623c45883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e859) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5588b) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1538f6)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae17c2b853) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x20220430841) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10815d) (leaf 0x11b806))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e234466851)) (.fork (leaf 0x1e61d439863) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22e454889) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e62d459893)) (.fork (leaf 0x102159) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744680d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2744d81b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2b45282d) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee65ca)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc598a7)) (.fork (leaf 0xfa1742d81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10c16f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2b9)) (leaf 0x1e22c456831)) (.fork (leaf 0xf21642b819) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239462865)) (.fork (leaf 0x19a2444688b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39857) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1558fa)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15224444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1822e45b8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5602c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e62ec59893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15e23c4580f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17a2744d895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1736df2a0)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1b432845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x18ff1862e)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3a472865)) (.fork (leaf 0x1962ac45883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3544a855)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11620c05803)) (.fork (leaf 0x1622b4558a5) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1548f8)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c32849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x15e2b45588b) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2581b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4888f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x120890))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1528f4)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xee1642b847) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f841) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233464851)) (.fork (leaf 0x1021c436831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x63e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xf21642a849) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca31452865)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43284d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(finish h)⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15687c)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1101df)) (.fork (leaf 0x1922a444809) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1722dc54839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b2354698c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6a054)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x16a2cc52835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3346584d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc558a7) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1508f0)) (leaf 0x17e2c45782f)) (.fork (leaf 0x1aa1742a815) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1d436865) (leaf 0x122894))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea2d452895)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x19a3144684d)) (.fork (leaf 0xde19c2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18bf102ae)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842c851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13225c4a889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea35462895)) (.fork (leaf 0xfa1d42a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e6f52a6)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746689d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x124898))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc778bf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1762dc59893)) (.fork (leaf 0xba16c2984b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da2b45282d) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 58 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e75cc)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xb215c29847) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043f879) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4d897) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b819) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15629c51883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x15222414809)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1857032aa)) (leaf 0x1622bc56831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61b435863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227c4e899) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1822e45b839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635c69853)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d459835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d432863) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17a2844e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x151872)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xba16c2681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x2b5)) (leaf 0x1e22c456891)) (.fork (leaf 0xf21642b849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xfa1b435865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f62f45d83b)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x181efc2a8)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae15c23817) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e635469893)) (.fork (leaf 0xf21d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e62dc59833)) (.fork (leaf 0xbe16c2581b) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3a473867)) (.fork (leaf 0x15e27c4788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1a432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17aeee2a4)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19426845))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c234466851)) (.fork (leaf 0xee1d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1722c454889) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xde13c1780f)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1887092ac)) (leaf 0x1822c457891)) (.fork (leaf 0xc21642b855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623445883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc4c839)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba35469855)) (.fork (leaf 0xf21d432835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xda1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744a88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x150870)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1d42e855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b432825) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2744a81d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2d452835)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1578fe)) (leaf 0x1622bc48831)) (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623c45883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842e851) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16e27c4b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17def42a6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x124818))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10915d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc778df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe1742d81b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744680d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d236464889)) (.fork (leaf 0xda1942682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1541a815)) (.fork (leaf 0x1da2b45288d) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1776e72a2)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043f87d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x16e2cc53897)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bb)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744688b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16629451883) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1322240c809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x184f022aa)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12589a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1822e45b899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2644b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5702e)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d4598a5)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822f45689d)) (.fork (leaf 0xea19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x173ee02a0)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc59837)) (.fork (leaf 0xfa1742d84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce31c53867)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2b3)) (leaf 0x1822c456831)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e891) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b22644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102175) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12620c09803)) (.fork (leaf 0x1622b45582d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 55 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2444780f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d63346584b)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17a2ec5683d)) (.fork (leaf 0x107163) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235c4b857)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a6ed2a4)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xee1642b817) (leaf 0xba15426845))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043e879) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c234466891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1568fc)) (leaf 0x1622bc54831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023846f8dd)) (.fork (leaf 0x11e23445883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6d05a)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2b44e83d)) (.fork (leaf 0xea1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5582f) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x172ede2a0)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1aa15422815) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea2d452835)) (.fork (leaf 0xfa1742d855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18c7112ae)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642b849) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422644b889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1aa3144a855)) (.fork (leaf 0xea1942a835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 55 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x154878)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1ae15c29817) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2444788b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31823) (leaf 0x120810))) (.fork (.fork (leaf 0x10613f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152874)) (leaf 0x15e29c4782f)) (.fork (leaf 0xee1642b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f861) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c436851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642a849) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16629c51883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619431843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc33837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x19222424809)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x185703604)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x19226444809) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xea1cc32835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6704e)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16a2cc52895)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xca18c22825) (leaf 0x121892))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43a859) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215422815) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x176ee62a2)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc53837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x2b7)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10d1c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x10a175) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x18620c21803)) (.fork (leaf 0x17a2b45582d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15587a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x13224444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e635469853)) (.fork (leaf 0xf21d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e23c4580f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea1b432863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x153876)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438861) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x10615d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e62d4598a3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43284d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1822c457831)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023846f8d1)) (.fork (leaf 0x15623445883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d42a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c638a7)) (.fork (leaf 0x16224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x10e1bd)) (.fork (leaf 0x1ca1b434865) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1c23646b8d5)) (.fork (leaf 0x102a03) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc5388f) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfe1e783cb03cd0cf61d483af03d50cb6824905885030a04753432b85023a9218fc2811d450c6e1408ea086330a0474f422d845a36ea187c22d1b710c361168db6861308b46da4307845a36ca120c2411b590c161208daa860709046d443018482369a17fc2411b49091e1238d8e85fb091c6c642fb848e362a17cc2471b110bd61238d8685e7002c6bf42f184da34b2177c26d1a550b8e1368d2885c309b469342df848a342a12cc25919f50b7612c8cf884cb0994676426f84ca33aa119ccdd04de08cc66742d784de332a165cbaf12990b165d5877281632eb40584061975a0182161c9af177612b4238429d890a11ca14dc3db03cd0a562c082938efe209a148cbb70aee0a3e19d839a851724ec54e8a5e850f24ec54e896480a7014c0f342859d723aec141c33d176d0a0674d80011d3909fe45388a9115622b40f6899b133e2f1a139c2dd0f12226a134cbb10fe631143f842559a06341404cc6af01322ee2123cd8303f63612120cda11b461e2a118cd9117fa364a117cdbd1b7e05a60b48bb10f5908b66d7820b1b6103f66b88d6f17ea351a076c0fd1ab5002e0058d6b1ab608ac005826b04da35ac0768d1d1a5a34fc005826d048a35ac0768d6d1aa635546a38d3b1a5609cc68d422b9a622fcc69940ed9ab6344c5f38d14801709fc076826d1a5e09ac69082691a220964680822f045a08c412082470456002c82b90551921002e0058c9e845708ac6564247848e32da120c241198908c61188cd4845b08b4672422f84aa33ca076c26d04d6091412c82651a8635146998d2d1a3a347c68a8d0d19f633b41408233045e33346678cc9197a03b465d428199ba1c7c66c427f84da09ac1228d571ab2351c1388d3f1a5a347c139cd0b1a062f8468242719a8e34c45f68d3284df09bc65c81ef197509be1178cbc84db348c0ff8d2484d709141348d0e848b09ac1368245046608bc66f8ce119b233346678cc9197a038c65d426d84ca33ba135c25919f909a6134826504aa33c2134c25919fd0996673800319d1096667a81f519ed0956116824519c508b6118822d19a508c612082311985090612382411969091e123825520aa414c647425580163272123c22b19550916116823319a108b6118822d198108c6120823119650906120824520a6414464642458016326a120c22b195108ce116822f197d08b6118822d196108c6118823320a2413c645423380163262118c22b194d08be1168caf045e08c4826904b190d08c60058c94845f08ac651422d845a08bc827904d191108be0058c96845b3294115cbad1941002e5d48c9280130024621800a84530024620800a844f002461f800a8443002461e800a8433002461b800a800f002460c800a800b00145eb8006841700145ea800683ff00145e98006800700145e88006800300045e7800283f700045e6800283eb00045e5800283df00045e4800283db2ebc5d58bc283d72eb45d48bc083d32eac5d78bbe83cf2ea45d68bbc83cb2e1c00541e39636002a0f0ca3f001507564b1800683a7258400341d192be001a0e7c95d000d07364ad80068397256400341c992ae001a0e0c955000d06fe4a980068367254400341b1924e000a0d5c9250005068e4908002833f247c001419d9236002a0c7c917001506363d0800683171e7c00341898f3a001a0c3c79b000d06163cc800683071e5c00341818f2a001a0bbc793000d05ae3c8800682bf1e3c003415b8eb2000a0aac7530005054e3a8800282a31d3c001414f8dae001a0a6c6d5000d052e369800682931b4400341478d9e001a0a2c6cd000d05063658006827b1b2400341338d8e001a098c697000504ae349800282431a34001410f8d0e001a086c685000d042e341800682131a0400341078cfe001a081c67d000d03fe33d800681f719e400340f98cee001a07bc675000d03d6322800281e7190c00140ef8c82000a076c63d0005038e31d800281c3001c31c800481b3001c31b800481ab001c31a800481a3001c3198004819f001c3188004819b001c31780048193000c3168000818f000c3158000818b000c31480008187000c31380008183000c3128000817f000c3118000817b002430f800a8177002430c800a8173002430b800a816f002430a800a81670024309800a815f183c00440ad8c0a0022053c603001102862fb8008813f17d4004409d8b2e002204dc5950011024e2c980088123130c004408b89820022042c34b0009020e1a4800481030d1c002407f867e001203ec309000101ee183800080f30c1400040778602000203ac2ff000101ce17e800080e30be4000406f85e20022036c2ef001101ae0a9800480d305440024067829e0012031c14d0009017e0a5800480b305240024055828e0012029c10d000101460838000809f0324002404d818a0012025c0c3000901260608004808f02fc0024045817a001201fc0bb000900f605b800480770214000403980fe000201bc077000900d60398004806301c4002402f80da0012016c06b000900ae0348004805300c40004027805e0002012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a0e47186ad0e19119632f84648d0337cc41a8df48cff13540f3467d80121842149c82d052519ee1a2816b106207b233cca1314362f1a33bcb0b0ceb2b7463f8ad68c5318a466d42e385c6358a30ec61d203919c630e901a8cd70b8c6b2425584aa341a30cc6191a2d19965dc893f14562732330c0e7041e0f3a32ec23b17fe08fa2b7c5830ade2f12091cff9161a3fea035c12300d608f232bcf0b07623c321e7c1f5079e184a326ce45115e391a325cf5d140e3d7a324ce45116a391a323c84303f207b400281ea8c8b3a044898e7e8c87394c7228e47182d190650a8bc688e32eec2388beb08f516062c08bb68c7f0d342d4463d96ae2d445e3463b878611da31cc477184e11c231bca0313fe2f1a31acbbb08fe18ce253847a8c63059c15c82ae8c5f1b041c3462d8afe05742a2462b92d2195c4c444b38f621edc0f4443d857e0aa2112c2250446079a1d0c4b109660bce360872885df1e2440f42df82ce0aa2138cb0b06fd09b6081810d130d09ae1d08bb6848f1f143e381e8848b07bc32542418f821eec0f44127824e1dc45d842318f0222a444e422d888210f45e240ed9e160f04786400b846218ac116824104b2367c12382ef05be002c122826b04da35fc6b78d811a6209c40768d331ae21bb468240ed9a16347c0768d331ae21c5468a40ed9a5a346c6958d411aa603b46b342df85be34ec17980fd1a9d0bbe17980fd05de354c6b4800b1b0118ae1178dc8846337746ed862b1b9608c46e6462b84b2366c182830f05fb08bc6e3425985fa18ac1718d6904b20bbc6aa462b9afa0b8c6b18d5b1af635c45fb8d6e85c709646a88d4f04e209961198d3684b308cc16f8d3c84670b8c315862d04b2099431482328c5b0954684462b8c323462314ccd90ce6335a313ce8d000e3a3a312cec7000a3b22311cbb71daa2eec1b38ed68c433e342418f8e8c3f3fbc57a8ff08c3b40645ae90168c3740e4114903a85e34104004904285df0b7c6a082f10c3209ac68e42df85de186c12a82de8c37346c30ccd130d86345230bcd6f1ae21d343a381ec8c2b1e2448383aa8c27023c043460f96b621645a3460d86660d8418546098efe2092275c00106b213aa303c1d303d913ae18a830a891f123c24284eb0e1918165768ada8be72ee43558a1f0be5180e36e86530c9517fe4d686a30d3117f636d86dd03d117ee5758ada8bf30dfc0f445f7838206cc2f945f5821e07b22f9cbb90b9e320c4e945e994be31ec53045cf93962ee20b5c81f02d6208a2e6c90f0f06207a2e5c6b503d917267ae8f5f097628745dc45c39682320c5a3429b87ae0a6a2decad918d62b7a2d3cb73168116765d881670aae06522ccc7ef1761057e0af81831041165e39681330b2b1cdc0f64593840a081c0f3458b96b22d2223acbbb01ca11d22a9c5490aa62f122c3cbe3047915a65d8815d1762047c0eb81988acf09dc08f823e8abf16fc13d823a8ab3081c043454389ce13940f345378a9615545e24531976e120c1d2452f9332268c0f6452d9772274463d89d282671cb409987288a5727345dc45298b6a13442d4427984f207aa28dc7490e962f1a289ca9f15362a6454e81ed0e861d145e345119f9e2a847e8450d9432287c0f645079432285450f81ed107a2f1a224c5e50891140e3c48b75151914065548aa5178d13f63c281e889f7209c62588248933242c24c44f792ce2b62279caa3154e2f1a277c3f9168113b635484a3177113ae3548bb889d3259c4c4439f873e2eda263cdf91c1d1316722827d1c8d05564ea8bb8824304840aa81e88987243c35d886b084913063b2875a897f1e1454642958afe0a5225ed00304424012158c8e711f60ac41dacc13055105060a083b489773d742228f5e87d7239c1f544b9968a31d45a444a3977611d4617847089433cbc7a242199f3208647cd4493a046124a24dcbbb07b211c224cc8e70dbe2e5c3da842711b9125e5db857f073d125634d81ec888f111c8164493888e40aa226c44d1771124654d8a99178d120e25c8bb688f32dc45b58bc688c311843974473839e074c4c3446d85563044153446591ce1b7c385446198961cc222ecbb111ce1ed422e445f97262dc44868ba688bb2ec43f781830fd9116e3da8b9715b911662548bb688af1b6c34c44538ed607b2228c473177511362068c1f081d112e7e7852d1fa1112610485a8888f409c1139028885b1e24546442b921e1092213c87110de07a2212cb750f1222621fcc9b307f110865c88ba6883b1ca462b872a8837242c36f8728883321ac43481e8882b30c42394413843e0a9a203c7ab15c10fe64d881e887eb228c639889a87d723ec1f4c21105510f9e40f8c6910410f7e2388bba87a71c2462b8706877f28c41ddc47517750ac647d82b087732ec43f68c690fd50ed60ea81ec87670f0c23c43ad927e2d6452d434b86962ee21d5c86716ea22621d1cbb70732308c1cf439987462eda1cbc2270bf90e4e2588bb68723219c1c3438d9762239c3da838c871f24cc4c4438d9762197c57987ec870f2ddc44c437f8f0a207a1bbc1fb0ec61ec43ad42b184060ac21b8c443087e07aa1b7c7a5068d0d5e26585a8869328041a4434d87c60f940f3434b839a27441a4ca0503d90d1e3c2875a868b20a46328822868726944d481e886830f841ef81e6839b2ee44e681cd13a1) (ReplayFast.packedGroup 6 0x298449d876d03d91e6e53081cf14b51e6649a86ae8f2f1ed446e47958d6a22ac3c9c8a318ce227a3c8c5e50bde2d023c7ca9d153e07b20edcbb103b6010c0ca478d8f6a2bb4570467f89a619fa3b9c3390d311dc65dc85b9011e10223b4c1350d291d6e27184e103cd1d665d88563024a1d5e0c88c050325075e0eb81db03d51d5626c851b8b6a16a2046c0ab011a146a3a9cb5916851b9e37382e28ea30dac1b681e6842f085c08c82368e9f06ac546474d83622a323a5cf691ed612ec7a88f331e791bb67d88fc486373e9c7c2831a8dd33d847b946d99e723d4a36bcf391e991b567888f26850b0a1477d46d39dce3bea313cee71e01188e31386228c8f392c72f46018c0238d2322ce1f1c69189670f8e3a860f0c1c707422f845e37aa30fcdd11bd50c661178de4860337446f242dd85ba191478942dd850a189477e4285850a0b7418083191d610a161428ee885bb187c16e86ed1ced187e30e86e91cc1187630d86d91c99186e30086d71c6d180630086d51c41180618386d31c210c1e17f83071bf50bfe11782ff1bcd08be17a822f1ba517c62418a368b1f20ec0f8864688af26cc35081f510c21af422b4327973628e2176cb9911fd0bae17682ea8403163c10043058be20c9a0a1c5f1028502d62f880b480cb1804032423384660c12137c2331abe09bc30f8d7685eb08cc17a861b1ac112f625e861c8de712f437946ef8dde1bca3a4cfcd1fbd1d1e7e58fde8e8b3f347ee47439f963f723a0cfad1f791cfe7d68fba8e4f3df419547259eb63dba390cf591edd1c7e7ad8f6c8e3b3d647b647199e5e3d1a38bcf071e391c567848f1e8e270c3477942819cd60a02382ce6d05011c0e7218e568e03390472b46ff9c86396237ece171c551bee70c8e2c8017002c703430f80163812182cd5f05e908ce18282331a710c1669a8d4c85e340bc17842fda05e40d2069c0d31bdd0b5e0698dec8017034c0058df084b30b5c6ea40d38df60bf4187830501a609646ce46fb85ae376237bc2d71bad0bc681982f0888f4094223461da02a1872379d0130c3919c680886708de3403c33844bd9fda12f2377cfeb097918a67f486288c433f9c31446199fc61862195cf8b06550c7e7c4831e84333e1c10c86211f25086610c8f9e8c8b3be4312c2851dc90c3675b830c86133ad418443039d660c0a311ceaf06010a1618c86230c4a3ab41428ebc8c4b189476546238c463b62140ce7d05010be673d82f885c339e417046279cea0b7218cc6ed0632189c73986451d05189e3138e908ddb3974374ce490db338cc36bce1d0dab3834369cdf7060f378c17fc22f1b9d0bd66ba826e845f187c117830705fe36546b982f4845f08bc6e0461f9aba186e69a8d4884ab332412a432d998e0952178c32d05e2186c81f42f185e2411a196c32d0c3e186c81e461f85e2411225ec4bd2002187c7fb44bd897a402a314c6291ffe187c7fa4629897a402230cc6191ffa187c7f94619897a401a195c32b0c423e5a195c2191f450c7e18f86211f290c7e10c8fa086370c6c3108f90863708647ce430d861a0c6c1428ec486371894769430d8c463b82184c309061a0a14761430d8c4a3b42184c6231dbd0c0e1818309050a3b02184c6251d9d0c0e3118edc86030c0418182851d7d0c0e3128ecc8603188c76d428185020c043228e8a8603189c74c42f986560be43228e8885f3189c74b42e1863e0b843228e8685c3189c74a42dd86360b743228e8485bb189c74942d785ae0c340698d9906050b5e1178dc484df09bc184830105f2365a137c22f1b850956170861904aa0b7413782d70c51141e3b3885f0d2113b627683d287272874283416f92d60e4c1ef411183f605bc09a81108da30ae4092823c8c833d747af85c90c81182641686088d9f2eec1ee84ad0c7108a61148b8b173d021e0fa808d010d1836000860c8d9b07ec267811b022117fe0fa86db0bfd161e13b811f0b0e159a301c1ef0c0513060fd84c08ab307d405580868a3707d42ac451395322a6c28d85128617000418a84cd061510860fd816d026e0442004c00908411b2e0fa845688bf002422f427385a609ca172c91305c90a1e0028286868f07ec1a3436f83f60dba364cd710e7a35ba309c435184a10da06fc0df03ea02a41e4820f0c2518462bd8009095e1842363c70b189e1c420cbc2a918120ab20cacbb1032a2fe40cb40cb83fe032a003c00712391b163fa8bb0881310245dc46af800224aa113c22717111aae00289648c1708a4305447b88f62eea23bc47717751a960ff86d88d3f273c5dc413f8f162eb409f40b18d8602c234cc00106151a5e4e88bb88d13000c344469583f60442205c40b177110362068bb8882310445dc440f881e2ee22cdc1f5010d00ce0f78032869f00141a742218442166a0cdc19b17611a4e0ca8bb0832306445d8419983322ec2348c1fb0eb50bde00382f6873b0e745db468f8fe22ec2346c7eb17611a2e3f98bb08d0f1fb45d8466b84522e7a1d2c3a5176d0e6e1cd8bb685f700245d342e383ea1a62132c0090c2108ae45483f481a70bec0698d791ade1cf46b840d38cd60b8c6ad822b05c6356c33580d304ca353469a82e10c32095416e826f0c520b5c6638bd9199108ae6a38d4b04560992069cd3101a634ca0c9c19317610da61b0836903cd1a165ba88670b85))) (q (ReplayFast.packedGroup 6 0x12241e8881a83a3264408481d0947324fc5758991100207460e881ec946f2dd45a045478a8e1faa513ca2914622ee41e1847a83f337cc6fa81f103f207aa2cac7350b29018e0c980630d25288e3968c510e61019e11b80670475045608a8a21825a1a5250ec6e10e1926d65d8812512bf01040b281929093082c0f64845944a28bc5e347279772257c34f4123824626d47d288488e27048c42246f7936a1c9a18dcfa5136a0c6a30cc1230c3108664da8218865b0cb437b4623911e188a181c88f06050c26447830884b3223c3894255865a0962117c255065a08ba069c32d01a50a1612a832d111e0a12300c32d04aa180230dc32d04aa186a16ec255065a223c16e8f268633095419683188c3b0954196861d1cbd0c1e1968255060d0bfe196825505fd0bd6196825505e903f6196825501f91bf600586fc8df7002c37d46ef82461bba25ec12309791bce09186f28c53048c3144621824618823a0cfa50e811cfe7d2873e863f26d418f432b936a3dfc1954a1b9f4a3ea250bcfa51f55284e517866a942304e434a4a0f83ce0a6c19c842e941b238c4f74031832600c40cc417182da05c40f34a0b8dba1f041224a09977207a44f589330a55281e36e87c10f95280e0bc817b03cd27fe5718ae9178d27d606886690b2d27ce25483de93df242c3df88dc8d2f1a7c63b869693d726ac4d681e893d32dd44f2cb5916891b165d886c518be16624f1ce45051a391a1acc35906ba079a4efc86716ee2d023eac7d510cd18ee5dd84890c75277615d819693b72dd43c488a08c7318e45dd49d99ae21cf46b749d59a621b84699426f97723cd425d826e93a71e3c53049d183d224dc53249cf82e60b4415749cd927a07b24e5c8f50d0d272612a832d05fe131c3404331867a0cc41d2464f8cce193c12240978b8e025a4e3cef7176e3c6478d89c58cae3bfc4decee31dd50ece5dd8489076526ee78a8f170cae3b8c36949b9913631bc44c42339212219411949af95e621421c9c8ab0d6a22720f1c1e30725105620a83ba861f12a41e1842e85af2bac56f400b865a0c3c16b8ddf136e26bc00542d785ae002a4dbc1df1b950cb66c881271b25095612a8663065926d67c18a311f0126be12c80d29347059c4d0c5770a8926763408dcc93371df441d8826930b287c2e7498196ea2d2a0e4c1c9152525fe3b6897d926a296a4bdc33b095210e21bbc1e90f0e0dda4bcc0fb02161caa4bbc72f01f21ca24b8c1ed0f3a24ec0e9899092df2ddc5a2496d96ee17b421c496b8e6e196c3fc8965989a1c2a407c6b5101d258e39c873b178d258639a86b50e65257e6278154889b0264356844c92bb1cd435a872e8af315e42a2495b931e26443318af50325256635d86ca92af23d432f83d2880f2bcc203495582e6254e16c846c92a32ec457f876f077108a65778228929b0c5c4a041cb9316072c4c4475f83d209043bb875e92830cd434c492f808200ca20ec6c1083905de0bb88208393072454645ab8ba216ac2d4492d97760d8c495c4a908e121267a18f55109124a65ba887e910f221c4c849278d822292492c3b703d5248e2f185a890b70b4442d4921905a07b2225cfd91fb6112c7df8fc2812f025c469491f8d76090248ecfc31fa9246e72288b91c8d17062e0860a92331ad41fa426f9e7a3d447b242338d76226207ec23301fa09ba48bceeb1dfd211e6f988471be9077e6f981df1be924467ae84551ebd23fe3bf8a930316209a479cfb31f8523be45e81ec91d725240f648e985fa0bc2444c2ef0f122222472cdf3108637d2470c5ed0bc22d1246dce1b1c4523663be88a10312209a46bc13d03d9234e092823691a316dc2d4475d89661d72462ce45117a391a286cf5d0a1a3d7a461c89f02ee2262460caf315b122d60aa81490a5522ce49f8aeb030d08ae3be822a915f24cc35748ad86ca0d7c0f3421b843608740f34895841a083c0f3488f9d52250c755475d8eba1a42446c78916160bbc444c0fb104d2126392874b0e4e3de439f831f109121de4538876910f31244c74885927207040aa487f91521f4a43cc69103d11d7e0f4875f0d2121de4568bc690eb3d547b4486d85b2216e0b982a6866f0cdc34c441385a6104a083c687020e1a2a428c4b315b121363c5889890972c2c17748498e863eac4228fb71f8e3f62422c6ef0c42111c37882fd09260bc241fc8ab03d920d645586a4903b0b6c5e2481b977611dc6148450902b1e943d481e8901f22ac44f47dd8cb6262c3ee810d189a1c3a406c6a105c5061e52d818714c5201e1538c07055919463288244900b06340c088a090071ccc629872c90032bac3fec93f0213262408489908ff3196c39b870e8fef2bac24747f58e6a1adc39747f38aa218b23f8cbb9127e2da429547ef8cbe2bfc4c447ed8d7a0b8a3f5c56b0a891fa6514865f0fcb1ab447a8708887b1eac3e1843d17611f8e3c486c116fa22623d3c8e70f4d1f7e3c58a8c8fbb0434084870a8fb31cd4353870c891f1e3c3ce40db891a1cd424740d781ae036c0f347d58bc217b45a047d38f0222823d3c7a711b91f465d8869317f6066a3e6c17902f60a6a3e5c65504891f263de87b903d11ede16882b28f67133c26681e68b27079c2c987a28f5b046409b8694811b0f6c06b808c8f4704640ab86948f431ebc260479f8d521cd4386479d94c6) (q (ReplayFast.packedGroup 6 0x223c14242dd911e0b725f7cb7516d52fb65dc8b5f0a552fae45a81ec97cf2d344b14849909207aa3a4c67f0a9e151202ac05900aa0662389cfbf061a3f1c3a4871317cb14447ec4be385a20a9a2d8c5b10c152f863c18506807300e401d842e808b10e4022842e8bdb17842f68b468ea30a6c0f387510ee52f7e24283c308f92f6e15c87b697b32dd43c381c88e1328a432f8708938f3c144e349c3824a0ae444a808f046d270636f88e311b9236e72986430c9a236a0a4c149138627040e84bd78b6e17841ec82110b512f562e3823697a72d745ad8236926319b4372484f95ea153c2f4468b9be6213c6fa4107820e24c434545b38b66182a5e8c90f0f1222925e7c5111fa92f367858f0d01da24921a5c34b17712f2e00281ec8a4f15dc2934bc9847a08e41648bc381321c22536c2c912260aba1a5ca6d06952dee3368b6494032ee45008b7a91d729f43c7877f11d62a523d2c78f12922a5213dc0c1018a1e943b2878310f109d613d8275178921863e187ab16360ae45d8485f90be21840f44bc192260ab25dfcf0b0a5e3c325dec7870d212ed642c898097672c2c2998adc975f2e045a04bad94b231143cf488f9ce20b2473740d3911e034c5d58de881a7034c7004bab9be637d46068dde97533c8c5c08f208dcb1b943e54ba7953e2ee43c786a906952e961db8bb697472d742cf8b469743081426f8a10805700b4015819a973f244c236890895732c2c5758ae083b307740ec8bc484ef1a8c171404783d609dc04a8047009a2ae40654225844a2b9434a4b9d97760f0c2548b669737373430f8bb11bfa37fc0ef8ddf06012e6606e82bf076b0ed41554b95977612c445684a296cf2eec1a98b6697270ae444a82a8971f2ec408f81f103312e36120881e8f6f080c3db4b8992121b7c3974b8792260b4444f4797972e242436f8796970b2e5c123890917071b7c46e464b9eca3d9c3258f490dad224e58583e69123224c4484b6b8f122c2c54645138d822e0c28984911466288a448c78111222daa5c1c9030e721cca5c0c3dd17752dee49e87268ad3030c2b4466f8cde0e6a5b8c66f073d2dbe2458bc496d7165439942bb857603741544b67890a11ea374c9eb0dd12d9648782ee94b31aa439a870e939b2d643c789d314b21dac4e64b6389ba137c41e4955847a2f8c11f460381ca25522b4c4b30c0510465d882b90ad1103e5dc840f17c6104258dc2a917de0aba428cb590e811c0e57688508dff1c0c37f8e451c8e38f460b8e2e962f2d6c52d41458e1605143844b0184220aca50bc011002e0a6c19984a9085d1d065a18c731691108608e84208e7f2eec1eb89f286570cac3a0430386561cfa170c2e10605223e0698e028e83285c3a0430d942e3ee2184c309111e0c3477a48fb86123bc2420c3091ddd0c7e7bd831e907b039c580464189762ee42868841107a1902164c2c911f62ec2525c3a3149527465ac89d08edb033c3b64b0d802a2c32357c9470d5d101e5858406941b0aec44a82ac83c7062c0f1494d8dbe28321e5c35f07962532587ca2916350026587800893eb033c4fa407380e601c41f68438910b22145dc48af92ce22ba21ec7bf08791eb60ab87ac94e72d645a14a0786c22c5a34bc969140d15663368a72878b134c1e283170c1913ae34b8bb8843b087407383db0ab10ce626683d7067213aa191c94317520c8a30fc32d0c3d2d861e2843a96a30f0c4bd4b4f96e62d2259ccaf303952cc649f8aeb13112cae072847696532d643cd4b2389ba2c8626f81e6963f03a42284b1d80b60e6a58dc6ad127e2da44eb4907920e219c3d34b19934e2dcc4f24b1789ba250258acf79063d00ce02d8032857b0af415a8bc4962707a4120878310aa2bea586c75b12812c0607481e68edb1e3c3b68a5c95f71d9c3484a078cda281a57cc66d0f95282e3368a0a95ef07240f64af1934a252c37446cb8d461b2a574c949111a07b2573c21f12450dde1bb81e895cb135c26c81e6959b146c3aa84d703cd2b16073859a86ef0314060885506ed2aee49f87ee8def1bdc39f430785fe0c1c26381df1bbd2ae601e803f0475286e7b2821994363dd410c404d8096013c11d4047808e013411d4ab78e1a311438749219062248255ac90911b924c60c581ec8cd72d9433546af92621aba374c9370d5d0c6e374831a95672ec40cd8bdb0331227644f8c6311392ab63dd8b0b15b9203642b86bf10192aae0b0816503cd2aa6585824115ad0d9e1b38bb6954f02140f54aa5846e012411e4aa39c5e193471c8e4e93972ec432f89ca84f3039c3a84009922a002213bc27704f12a2e1e68a898b7216a2543c76b14b52a1606e89dc950720b43be882694ff1afc4358386917f39147238649117e2f1a321ce550c8638bc71c4a7d8f1e2a4a2afc2030abd29ee5db826b18420e7a53ccb730b1529d648d88c503d929ce3d4860294e3285c7db47df8fbe1a52537cc1b081929b635481ec94d7219c5bb8b4a8b0316042bb8b73152910ce21a8c21086529a6484889894cf2a546328a8e94b32d645234a5791ce04645d84a55800607aa525c39f073216041418a8c948f297462f8a62948b219c5ba8b4a9487287c3c78a418006113c0f54a3f977224dc5ac8154947b252c357422196b62d2a0fbcaa1044107ce0f981f7045928ee575897092fb25f40f443d19776) (ReplayFast.packedGroup 6 0x32dc07480e701ca037437085390a6614ec29e85ef12260ae45858b7311522bc42ca82410d461af4399880b151a324c19b8cb88bdf183425481e702321a540cc803100aa01bc09f85ef0fbe32ec14186e910bd32ee2f787df04b6090c1978435047e012c0f54cb98232079a65bcad1196e32d46394cb7976e2b546578ab901d2039c65582130a7214f45858631122618340f381190d2a1e2c40f866d0a0606ac20c4cb597020f642c54cb3848608f2658c93d188132be2bf8bb6995b24f42ca4c7594020d2a4c2c6a9130917be2f785e50b152ae63df8c75157221c44378c1893a7033c06a82950306274a655c577176d20ee41d884303d92e8608c8ba0995324dc3934c7b8592239c63d4c959c8a0a24723414380be04fe172813f02860b9a629c59513ea19a461dcc530e6521ce575893f0ff2296c24788730fb1266e08c8694821707fc19e40f981f2042c411406b80d62eea0e6c99b15060662035cc3b039a01ac1098b59176e14ec4f98c9480d70734035853d05720aa20bbc18902ed329e14d83de93e72e044f941cd976e07345c085390c1a20f40fd869713d507360e68b5f1876329642c8c9596ea2d12504ca2914111f7e505842f04b61a523a8c00112961f7c41e41cd81d230ec29c8b59039a084c44a8ca5170218345db41cd80d618c44898125039a32445db41cd80d618c429e8539024a03a464a829b0d2a06ec3c581fb0786039c3a889130a662d643708b0b194e2b445698af9103e209c3348ca90c620ae409280dd0dc2090c32e8a290132321c0e687350b2a24846504ca98986140c5ba81e911fe07240cf81ed0e4e1ad46514ca796b230ec3a04ca596ea2d12648c9ab135a2e0429c85330a7614f4585862d0c1a20f40fd869513d61e2c6484ca3829e0fd2650c83b033132565db853d0a7201ac07380e90ea218c44898533024a0ae406e86e1187614ec585862d0c1a20f434a878b192a2b4c40f866916ea23fc60681ed0b2a1aa46494c9596b21d023a8c5230d9a1d421bfc66906fd324e5148c87956e1c3c331819298772eec10883d900d62ffc64385390a6614ec29e8b0b18752f3e59b89eb03f61e145e7883c9877049464a8c3b16ea324c5494c99934e252c4574c93952a1e2c14186950d3220f2643c53917ad317615b82cd055d313e64981e8986f19cc5c64bcf951a0a0c34c485790ae2562355c4bb1e6513ce27986aa9753111c24988e8966b0d0430646f19f7e3f0c5e7450f8de2124a035c6df00d504c66438bba80d701ac471885d172e27ba078cbbb095a11d2035cb97026201ac47389ee80d72cd45cb8c99135626b412382b9024a14cc29e81930062320c29c8b0b00d616dc5d4406b8cc628a4287806b154a08dc49f8aeb187607ac04c80f114ca2b84002870f18321d842ca4ba9972e1a1259acb9704221a12505c6990072079a098cc991356109c641886f166a2cfc0988655141527566278c368e2731743894307989e275418349c9989e27544e4412398ba048a36acba90da91c665d4871889432ea4250422f93aa08ba142c9d5189e0a12300c9d5189e180230dc9d5189e186a18cc9d5063118764ea8c4f0c390bfe4ea82fe81fb275407e44c7989e131a37ecc4f0df9002e627800b1c2e38b2223cc5d088d124e62e8492993f2ea47954c9d989e385264dcc4f1c252b165d48f2c81472eec5b78bc5094a11ea044c0a301122b1264ccb9716b2291264bc24715c11fc651487f0992b04942db850e99271e1c5464c918cda2e32647c4b101ca0f7a646c77f031a25e2454c77f153e25e241fc8a9107d322e08d869499132df45b54c87895a126a16ecc4f1752275477b82dc98fb13147174c7b9762047c5598069047931de06e8bba98e3049c52e4c6f9ca2386c3224c6995da1ed456c4c6595ea1a4a631c767162d1946333865098bf2bd456c44b58eb616a2100caeb15b107f610081fc825b12d41324113825a044c34a4bd5824a2f5262ed01f16fe408237dcc4f1c2a1bea321ce3f0c85316e2978bb70aee0d8c19d84a9074931565cb8b46851b1c346238710821b09b40868c7f131d0a26146828903d51da608d8768989f38241098e0a93333c2c4cc8f0c9827179460941cf839e309c51489d6989b29c47e34c4986e2102a621c7bf0ced310654e8a628daf191c311431b8dae0c6a61fca9d148d30f621b8be9087130e60df81d314cd30de4ea8681176227641834c2f85a603944034c2d8b6e08f2613c1c103aa299a612cbb70afe0d541cd4111823a0442611cbb70afe0d8c1cd4c21946211ea60fc9d51ab6276417f413195a230640988b4885eb275417a41cf8366073c5334c1d90823c0a60dcbb914521ab42e74c1992ce25a40f44c1783ce3056055842e982713441ec88d0981f2bac5314c0d8f122c2c0e442f593b20bd2605c83d09522f7a3dbc1730f6d3026154821316ee2d12603cb0b15b5233e48988cf08d9301616488c91635300e3e2869092f32a4463e8a92868b19a4138834503d21af44bc4c01824e049452d47e3921e1f8a5ffc2b904220b7a5b7c48116dd21262278a1910912386470841897fb0b847278e6297f7084458d4bf7885e30b42184bf584de08625f9c789152d2fc61698bed84060aba447cbb90d5a2fb209cc1390d990b8644782e08c47223c31142f9911e0be2382c88f0e090a064478280850b)))) (q (q (ReplayFast.packedGroup 6 0x2bdc35486b5084a0fd45148b250832053c0cf89d6824730dc091821313d10956334882082471e245858c3716ea2a4c0e48cb71b9a095406986fb193a351c17a8b9b193638a437f8e5b050238bc71e88db1cce0be41848ddf17620ae47b882af1636356c17589d91be60bec3238e2518de188c73182e111f63bb44e38ac504ba3c145db8ef7193e1c5438c8f491fc240347a18f550e4a1d2c58a832b0e2608643258df316ea2ec415c8e5b1f7e37342c5851113d22a6454d8b91024621647d78e1b024a0a14559864914ea21144004c37961632dc61b87c315d62b6a61bcbbb042232dc5d882b9105a0abc15482eb01ce2edc61b8353115a130c0fd811914521a5c0cc819b03d22bd4331838e986f2eec5db84a907b211ec5ba8a3104222ec415c82af12260aa43c48b0b197603941088bb105720abc17584c3121e2edc25483d90f122c2c61b821117620ae41578bb707b217446578ab3023220f42d28c72986f2acc08f8119107a00046398079008a0cf461b83989977200416b8a7d167a1ad444c4cb7961632dc5dd83670f122c2c5db84a909361b84072890f17de2dd42618cbb0f122fbc26181ab171a1c8c33682b0997706ac120895d13ea2bda65bc90f17de06ac5ba8789196e170c4508899159e04f465cc88915ed32de20c886b01ea2e3265acb750b1627a4567841901ea212a175c0af16160baa657c0af013601bc5b74cab97620ae40ac8ab28c8f38bc6a38d5b0c02276430e86470c9a386a2c8cdf31bea07e40ff883a8b1b2c6c1578ab300de0b92175c09b00de163417282eb0b2126d65d882b91369257e4af8bb098df38bc5518e3918dd32862dc8405046d324e5ac8b4a9923398c17046019a8e356c4ec860080c319cc0304c7386661a6262cc0450679313e16385b2979f2b944684ba98ba2011257bc8ff15ed254e0728952966b196c4c5482d85722fea20ac41517751e3649f8b5911691a3e416876b0d1d1aae5cb878c8c973cfc7a8864b0d563d9257cc78715f52bc65b487f694972cd40f349d396be2ed2246c3d9091a037423e46d5927e2bac5b48a5a850b0a1416e86d5139f195c77148d78da61b5229dc933147913b65be8ae916d50eee10882ba85573064570405580aa15dc5db405580aa15fc5db4055939e015429d853d05550ac620c842485572c2c5d887ab05561b8436f8a4b17760aec5dd8b0b17621eac5db84a90776274c32f84ec85571b841648c5905620aac154891304261e244448b75052610944ed81c911ad256620c8958939f28a45dd89ce95832dd462749cf9582273c5db805517621eac29c85330a7614f458589a11495273e02a8bb11582273c473853d05762eb45d887ab0a7214cc29d853d16162edc4d089d2958315fc5db42d385a6039415349cf961601545d887ab176e15fc29e85390a7614cc4d08a4b1776273a55cc42713dd292e109820308561ad44e949cf80aa2ec429e89cf05762c2c3d58bb70afe14e429d853313422eb44e94a418cb21cdc36349d396ea243c3c481c90cf5273e02a8bb1172e27bc438886f1832101a3cbc8670f2d26ee43487830d2119ee14981ed0cd219ea098c0e5026121b6072886c91d70b3c15a82ae91b324fc2e7427790ca09da3f8c1ff0f1d104e072841280ab01545dd410b8216292a0a0c14111310bee6ef82fa80ab14ec02a87f113e62eda3f8c0550a7a1f7c3f88bff13d11fc65ac8b9714891f7e109886705720aa2373ca3108a11afe3dd878315f509de35f82768c1b0dec0ca42fb86320bea2e5c3490d5214b21ddca31077501ae35687f080ab01540358b8107b227a22c0c6a30d7a1b9a12dc0e9112901ae29c80e900d622543068bb680d701540358b590fbe2dd44dd825b161618c44898581157a32c42e5806b16b2160455e8cb104b618c402a8b7513760ae407480e701ba1b8429c85330a7a23ac5db45cb8856236444485ca8b03096c318891300aa2d645ba8b4b0b022eda4ddcad30f821eec4f58b4a91d7244c5ac860d13a6079c2ca81191336324c12180990d5a08fa3efc57f176d17be10189ce84b701545cb8b5904b614e429d8b0b16ea31545a58697179d160607480e70a72183465c8c908a4312f43388ba88a0724440f5844f9eba113c7af425b8a7214ec29e85230a421a64151825a868b08544cd42fb898e2674183425d9dee2edc7768eff1375096e4cd883c838328d417d418f83fe075a0adcf5d1ebe2444520850c827f1a8c4ac4055976e084c55c8631015e244c15c815b08d62e0465780e501d203746558b590dc214e4299853b0a7a2c2c2818055196e32bc0ad8ab901ca1b8465580dd042618c42818af912262c2c5b988a915e230342ca8cb517222e2c1a288eb06921aa414687f50d6e1a9451989f7031e160202ac3c30536046434a878b103e209c33986690bde015449e8a9d0e4e070454840558b2a07b40ff86a9051a1f6c018819900aa07ac037832f027e0e6412d825d010a10c22f7c293194116062488580868b19a461d83448a072e045ac8ad307b21d020e6c93f0a55056e5db815b04262ae43188913057232bc07480e701ba32ac37085390a6614f4585860d03ce046434a878b103e19a4336850318e610640e68a7d0d52251c2ca8c92866f0b24157415b976e056c65787c113d601ac5ac8cab158232c43d58ad304262ae431880af0572) (q (ReplayFast.packedGroup 6 0x25ac35682e5029a244c2f882ae85d3258c14642e5945225ac3568af116d221cc3ca414d95e20534587429995d6301a0fec7d10336049c52d41e395560aa20f0c30d1f8d05262548353091902c62348bba8137215457c40939a8e37344ea84c6806300c4037cb97161619d43df40319616024c5d880310f8605940b0815915d624fc5ac8adb0cea259c4b4836717762e445c58bb711c2106414d833b09520f7c0f18a0b01ce1ecc607403197620ae401882a90422084c4f44069883204fc1204031976e02c40498bf917762d6407480e715d62ec415c8b0b067612a434b803112ce0d9c20c88e103c100c656d81490b0a160c5d882b915d624fc5ac8c01013628a4072829900de067c3c6888f01321a8c11b865d04821414124806d0f3200c40cc82e5110a01a40fe414982920aba0fec83b03fa0ba2037c2990952160c19d8bb10572026c5ce83cb131220f4331899b0fa2064c28e806f0ac22fc20f0c13f183207ec14d8a0a81632edc0498bf917762d64459893f181e2bac1d680b110a22e445d880dd0dc228a407480e701ca0ae4585833b0b0a243c0f0869717162e444b38acf083223840f141e195b61eec0f0814909522d645ce83c3021226440e982eb03da11ec35a86a912c222b44eb880b11d2328a0a4c20d115a1c4a058c09317f22eec5ac8a29127e2bac2f0821115162f5c1ec80b1033e1c9c45986a3029230641b381fb0ee620f25fcc51501252fc61e1822d08712f3e0e38dde87e7084427184e10ee9078e5db84a906ce03a4487813f183207ec3c1829b104e10e423d81e307e61c9a5e0c2410ce9257e5d8856312bd2ea673382f88e27083444a829b0ee502c65d882b904220abc05780b088b303a414d871288ab116424d40b1976e161425480b085c311541704b9b8916313a560c12518592a9e02289c7806e2a9a495cdfd19351c4e073883d06b21dca2c6c16102710f8614d8c1685cf22544cd40b58b5e16a2054c3e1015102c610885e106762ec415c83d906a60abc416842f008a0aa4130803901d202c438980b502320b9c2c648e982322842424c33b0536250460b458f8b1e37d23bac83d05511c961f08c148e270d0458681e68c933c5464f409381262e5c6214093976e19245d8809316162eec38987c302ca058414d864706ce2bac56d471397760aec10989e88df70c0426346498c922c2c37d83670bf11bee5db8671012500fe01f804f086519c65dd83d90c8d19960eb8ba903b119260498b0b0c920d9c33287c315d62b6a332c3bb177519265db8bb10c9205940b083410c8d19261dd8bba8c8f24ac5dd436786ce2eea1d4c3a9069d02a6054842e8bf32bac16b8c6d15b517c6164828c847308e45fc823a8acf2bd42f4452d976220f408c8caa89eb131c712409381262e5c62144f1898e1912249cf5d1ebe24441704469895a039431c43b791d21864338849281272eec0498469176205645db8bdd09520ae458583d904220abc0cb81a703761b8407480e7072a04945728695076d11a6234821313d111a65d8815905720abc0e34403976e2f745d8815905722c2c4f482130fbe0abc37081a707290ede41e88ad18e50e565148bb102b20ae4575893f16b232c460088b31956066c2ca86630e1e29644c389890d4614bc1b3896712d20e641418ac0858b07d40738bc104850a162f28bce82470e2c771409381261f0c585828517762edc2548bb1012605940b0829b0246080c15c85e5058a2aac4568bcf066611ec21c804516b20fcc575893f00d6199453187270132159c521428595d62b6c142890e864f3bb477f42e1943e2122162c5e5177612a407380ab09360e54217425f8d52287c2964243848217e20a7c3c308f5024e5d882b902462eec5f88203055e244c0a783b50dc203a4193812501260f0c121829a81272ec415c812304062eec15782cd176e0ed40738bf11226053c3708327024a097c2348353115a0b1451480af17622bac49f89890cc6064c04985610a0a13c4116869500d632ca12fcbb10572048c10182af176e0ed45f88913029e1b841938bb1057204945dd84a908f60b84514820315d624fc4c48663032613c4639883d0d2a097a121ca2900d6067c04c8237047e13d4121869486ff3c5464f8f3c864f2edc1018bb105722eec58582d716b22e445148aeb075a22cc49f8adb1962298c3dd81e1173a0bac40081ed0d52275c61a83c3058b2eec254847b072a30f20f0c127127e28a4035878d058a1e3c3ba865b13ea0c9c4c981e10be10bae0938b9d08061014400823703da220c3cf414f829e2ec415c812304060abc48982848137024c04d819885c32ec42b1838b03250a164b38cb4839b3c2c1db8f0c833f2d640e6414f8246053c5dd81230bca0f645d882b9076a039c10180e9179e2d643708b0b17622eec1b383d905720abc4898bb7095211ec63f8967127e0eb460788b3196230042ca819f0d461aa460c824106fe1e3a12ec93f181d053e5dd85e507b22ec415c83b501ce080c0748bcf16b21b845db84a904ba2ec415c8a31050a2ec415c814e850b2004575893f075a303c459878f196230042ca86a9033d097623d8353072a10e4514893f181e20043c786a9143e275a0a7caeb029d067e1468665110632820a7c93f07120e2c600819282472c2c65b8bef02461f0c56b8b750f12243c5b288890cda) (ReplayFast.packedGroup 6 0x14aa034c06f00d1185e5518c908bff1a5c0f443878caa07a216bc83710722f1a07cc0f9091901a61088bb10062002458582d717761b04514893f15d617fc30b89890caa192c07480e70eb62cf456d87c309e6244c0348001070e20f2325c2b915d60aa43e18ada8c2f0d9c5db82e501d2039c3ad8873107a07ec60c86a310a917fe5d882b900122c2c5dd861717620ae4018800916160b5c5dd86c114520d9c567896912ce2edc2c28b3d16b217fc0f481fb0b9a1e0c1f1866910f2192c3b0883d013e31d230bc61701d2039c3ad8bb706a621cc41e8aab0a460d1230bcaeb05521f0c56d41058ce61caa002c6d71236278c4698d711ade185c08280051929249e07e830091fb3c6440443e387c60f9441e81e291d30b2447443878eda1dd43c5838685af2c2c16b867512d2259c03448e992260aba431c8630ec21de4601485390a6270243fc15909e51b8e77186268c37377c6e68bb10c92189c4cc81cd0c351b4e7ab8f688c4f189c43f8ef70da5186e2c8861b0dad0afe70d861b0dae31f415f434b81aa03341a542778dc609da469cdcd17621b5c15f88c50b1f163c6f9476d82c21db2457cdf3107637d224dcbbb0952126a3bac2b9068a1dd2439c3e31281215e0f683490d49089600b801304490b961728bba90ab031c05f8958901b005400689c28dd3030c06486e88f2f239c3cb4705944e2eea13dc0c910d209ea210c4cf041a1082184c70506110a06140830884b31c1412c44478502096217ec44705f91c66562871890172b147a14809958a3d02069c0d319390be673482f88f7b37fc64d428584120a123d0cb9715711e361a98c0a8ebf217c3af409f813e2eea3b9c87317751db610288e8833f067c5dc468f8d1e2ec23a8c78d17711b2e1048c128d7f132c5eb46998f7a24c22b4c0bf0ad119ae06a876c814b110c2f583c30952029419d843a8c9700445864623859223f230ec773177515962b28b9a8c33215435f460d8d42215a035c06b177104361098c048207040c08644cd95ea2eca1e5c4cd079517e64d588ae8b03218c3c387a085970a0c16545738c9609ba201c787080514ee09380ae88071b04534400980122e5c20144fd96fa1e1c4934403801200c458585f912ce19d412388d50b010ca61948698877728b4335439582b22f6a15fc61d0c450a7647688df0921070e1bc860c829b0344629409f879a0a72004cbb1013e0afc0048159006205345dd80dd16b230220a6cbb1013e00240ac83bb177502be575893f14b5027e5d8800902b2027c1688506813f2ec400481590062027c64c80af0dc217f45cf87df029902be5d88159057202bc15782131631069e4c78c7f130d02be5d881591776254c5858913034e070c05785008387326451480cf01a21fe416286a30cce073c20c814d8f0e18ba057cbb102b22eec15c8b7d14522c2c24184030fa2198c52c89f70f1e2a5204fcbbb00622ec40048159057220b42798211122602bc0d381c3059e06ec15480e701d21b8404f8bb102b20ae410882a90dc203a407386c109e6069c4898b7d14522c2c0a686ad1372203427e81250fa22b943c387810332198c3a88c190b062bd40e5409f9762084415c8b0b0a02120c5db8573013e02641398394813f2edc1088bb1057228a40ac8395024a16dc5728ac103321a5431f809f0ac20d345e288ad0c6a067a283c2b917d914063608b7d12ba1cbc4bb878f12f22a543c089490b2913f65d8815909e604940d38caa89e70ae410882ae898f1e1428342c58b2a30ec2cb42738b6e234a0e7cc190a7607a20a5c4c70c4903be1e68b66801300c40048bb116162eec1398b9902c2059414d8bb70c8e0234456400980622ec45858bbb0012052c3c48bef13f62edc07282b901de084c107820d070e22b4489873f155611b2004cb0b177632645b98bb1176e1a5c2548aa7001228a434b8aa717762edc2548c9916e60f6410f82b9039e2eec34b8aa7043e0f6464c8b730dc203a4073828516b22bac4548cb10b2a0b1459e84f313f61af430c44f38bfe11840f4878512c50b1649f8aeb14520b5c33b8aad12ce09042fe86bd0d4611844f089d6839f201c24d84770552244c1af87c311fe2aac33a821d058a2c9c04c84050cd2073c1a540098572080c57884fd00121b8436d85fd055209040fd816505360f7c1b3829880131a5c5148c9916e600243bf878503d21a8c36587f9069213cc592893f13ad09ce5538789121e1f04336881e8297080c61740ef96e62a345148c99100e2c6c48982730f86109453f8b8d11fe284c574865501de1aa40a5870e89fb27ec35e84fd151913ce3bf86771016202439981c10e521ce42ca873b13ee24e461c84f280132dcc54681c913ee0024280846095e32e2c5aa8b488c3313f454645018e72165439d877f0a0225e2290c6210c321482577c1810b292a9e3f18a1393aa10624fccb6d13fd27565be894b16d5258e4fc89f7151923863c28afa912f0d9c23d4885912e207a43fcf17193d21ce1a9864690930a0c1f0477387b202c23b4c5eb067612a4424835f07c11c4e55384388be32e2c57788f714250d661ac892e8b0716542fe870e8a3b0cec62c43b784323f647d986211f8612f47ea8447076d12363348732815312dc054446982ae1da222acb9714890bae3ca887f03d90b961b3845484633144118414d9452))) (q (q (ReplayFast.packedGroup 6 0x272606480c5024e21e24c8cc5113211ac61fc85a68d3b1a7435882e28af305742bc41bf837e30fa17dc2f505f50c1e4e48307176131ae2e78a2b08f531662db82110da1215e06c80cd01aa215a592c2c911c60aa224ecbb9145612724adc8671649247e635891e910f221c4ad420989b60822627c36318b11d76062875c9813238c63d40ed81da2eda1e7c207079d301642e8c6c8bdf239c2f7476381921d8a372c0bf0dc910362068bb8973315446024b5786c63022244c8e7091108a651782288253003c0944a7b86aa29ea1d7c3af176d223e4478bb881df03bc5dd48539212214a1a5c0d906952d0e5a38c8516851ee61b38c4e86170d4418547078f721c1a088c4d502212bf62418afc877723e41dd49a9917a2e622f8cb570be121ce270887284ef26a413b4c9f818603245b984ee993b007400c81f89937008c00f81f8990f1eac302470d8e1a0b246434c998436216a64bc37118790f3e05583ce991f0d7c1b2821b06be22b4555813880a72bcc3d58ada805301ec0148052805f0e94017839a99031e3c0f6894914cd1ace34d86b2868b08141a247578eae2ec2351c0990d4610225f3cb5b091d2bbe15e82ae898313043b28a610f362bba28ec51d176d2f5e5a98be68df72c0c5e342698ed609a228ec51d06760e9217dc2fb0df5189e5eb862698fb0cf45eecbb707322f741d24c6f95da095a4fcc9f915290ab616488e7055931b65cb894c949b00d40cd41af96161e140d78a4d1525319e26887f28f4b19fc3f9445d97622bcc32f845c8bdf0b242f74763976212cc57987628413178c10440d181b2034458587a48e6316540f686b70e6131665b189a098ab21745ad8b4698a705cc5b18578837f0d8c5db41b3836606fc4c647638ec6272a3bcc77917752496264836312491de61b18c1a8ebb1de43ae42358512047c11a4c51988e2632372c969048e1b92221c1ed0a5e2cd2204cbb90b720f34204440d812a110c2064c4f85060e6a185c335061530fe5db84a9052130ee5cb89ee91831ed4460436f8eca0dba61bcb5d0b722d1a61ac2030572161a616c0cd019e14ba615cbb7090614c45ee83988e23059c62e8bc50a6e1faa385c6c70e221c2c04c8a310811306e6478bba94df2bac2de46fb9bbe2ec46e586810df512fe58584be932b24d451e47c9976e15dc19a839a8e0f21bc1a3422190ba08820a2c1451241013e3b78b168093012402741af8f0a1f220d6c1af035a0e6a13fc1bf03a62a3a025c707132a09fa01ec04b007a10d2027cbb9009e29bc60d48db9c4638fc46d4c1b809e01242054c1786ce128a60ac6730521304e37083de96ab03045aa4c0b89520cec0224c0986ce0802602caf507592fe6514891a880f2e5c20346b38d660b8a51bcbb7073a30ac1cc459b811e166a0fcc1f917621a024eec867146d12265d882c9024a064a228c1270719035e5dd80d709120f0c22849a3841e2772114c8ed16a608a22e0c5610b8122961e68bae8c7b2dd435a88a4844f18f411349978aae268a492c55113451c1e43b899704fd0f06514865f0e0d0d0e1e08924839f0d0c0e74b21895e177c33e4afd85060e6a253c93d187d11f6253847c95830f5c56045e995da17a255dc4a10e390eee57e83ba903b1e2c5474627940e2c822f4c76b153e17a20e6c2cf103903b63248627039a03b464a86d6844b24fc112445394522aea12bc78f14c232c42294225844a197c363424d8d86285a102c24d04ae08f2088c20502212e0e4738b8297db2bfc3b283ac97b705cc2a2439f80ae0e7a5ebc07516412a1e5768a5a94f3269c53c42258cbe28a45ac8aff148e2a1c4c381d30b2904a608b81290449089e1138bc6893f150c2a24215842a1eb2182c305093d06360c0818d113504b62ee812c8e5319cc02e872894f7155c31643af80ae0ebc53d49898cbe2bcc60c8988976709f40034ba19702191a5cfcaeb192d2e6e72782f8973322e45e58288970b2a546338a9088072df42014b6d953e06142f44b558ef21d8443c4b25935a2e12587c65b0e6e1c2a516cf511dda28b244fc6c1113d2c364338b7518a92bee59d867495f3320460d4ae99e321c62300cd471ab618044ec86d70c9a0afa004c05500112a9e5d882b9154d0b2e0e482ca932724fc4c94ac58f122224525c89914962282560c35f18e5247e48787890e9a247c44c4ab996ea1e2421289db1112292e09e8a4a954f04940cc4aa3918a163e4f1858e94ff2f340ff8bbe94eb0ae41f9414d829a07b242bc6a910ad17ee60c85fa94d303a4112883c90e70d7c4394a4b9526072440281ec945b3bfc1bf4a2794ea000c64a488f9452223a451c6b51145284e2f283410b5127ee48d878e93871b84164828c9383139c27289c084130824545406980aa01a24e0c83d17fd074645a81d102a904c60988bba9373033c0a6431f9eca0c7a4ccc5950519263e168850692f323ec78149598a86292a3e4c7c910f1058e0b1899a9283082c29749318f1e2a4a002ce2f1c36377c6e68d4705ea0c04002491b8d5228144eb48d382c62e82049c5b9078e1122002c0930c8a0012313cef7176e3bb43138eff1dc6195c32448378d8610da136c65b04da1c3a411c93714791a463b086908eb7242c30a878911122dd435a8af685fb1e240e442f185fa0bc2395c0f510450e5641e83948e4b1794392464b8d46) (ReplayFast.packedGroup 6 0x298449a87bf172e109c1a389230d6108263b08777180507063ab8209177106be3bd869080eb04641a24027871a2e5c575802711aa2b845854027835e2894013807504520e345cb86bd05461bac14b8b43169a2f4c04c811d0382327c5cf8b0304c90e365dd81af06ce1a1c5db426597ae2f1c46f828c835f01d45cb81af16ba2d0c438886f18322d3c1fc8698835f01d45cb81af11aa1f143e386b0835f0a8c14b885d004e08dc04c8aeb035e01d45cb86bd054a1bac1328ae10e1a2dcc0e08b0317ae2d0c5a488c910de0fe432a83d2804f025c5758127075a009a132c53518bd06be35e86eb05460a5c42e8075172e099453c802716e6259c4b48a4d084e1ac44d98b43035d09965dd8b9716c6310a100cbb7067a16141cf833080eb01d45dd40cb8046007c5d8811f03ae32aa063c35308f5025611d823f16ba14ea03acb9701ce03a42a18c42804f2eec07480e7012a150c01388cd1885009e42e80c70d7a2eec0288bb901d20cfc0738027107a01d403c80950dd6025c07282a312162edc31a85b90002049c14f829715d60e34145811f077a2354123820110ca04745db80990d46032c2318264877b2eec02880e901ce20f404a85430dd6242c0008b9715d6237456c8969084d09962ef858904c908062ca82c50e160a3407b849481972edc5dc85b9081208ec2058463090e09d45ee83bd010a011a04acbbb0dd6025c06386bd01ca01445dc80e9067e039c013883d000201e404a84a9176d02565cb8bbb024e11ec5188aeb051602542d38b431366091c0658c190e0d032e5a6822915d62e5c0e0820115c2308c581867317ae1f2c40183f91392231c480877b161e2f1c5198730812b2e5c437887118322e7c58540499772013404a804901951af606e8bba84e3306453740c78f7e031c5dd8b63172e19da063cbbb172e0394375890b1372039c0748b0b11521efc0e080c71216039c3df81fb04e220f40138bb70ce601e4254839b0a7219da063c7f5017e1af406388c90d62150c5108ad71219031e06380bf0dd61e823fac0e503822174375890b1372039c0748b0b11521efc15182970fea1efc2a186768feb2dcc3ad80d1058a07b42ca866d0fea1ac41fc81e9146623245a4800112962d745a9883d152a2a3402884910ffe27e256bc73b14661cba486c8df053a2432510c94903da16544a686b293f32ecc11e49f194c6318452f490d93f22b7242ec85d121927b648589b893a719b4162494d93e227b4397490d972e25320e0cb79121a2c240e049cb83b22aca3f9cb0b1151025e5dd80e9012e039c5cb867f18851fb65db835318f91f4e2548a17187a2dfc1b885c317711ed65bf8ba280f71ed45c1402780f6009c0f346e58f7e2c2c56b40979776025c5db8363172e310a1c7ca29071d1b4657f876f139511a633986e488a316d41ab43298a9e268208bc1171441025e04b8bb6823b26cc3f6409786522ee415186eb052e0474602845111961ed45d8809717aa0264146445197760ca45dc8c05023a2e5c15282a30dd60a5c06e845101320a344738bb1024a11a4518870d0aa219da234c469095211ea234c32907862ee2228c5c717aa114411b44078a9e15fc2a2411d95d62dd415282a3080e2eec1948bb90f2620f4645878b023612a43df87350e6e2e5c14b8469121630142e386d10fa604743cb8867005626a44504469854a0a8c1948bb90f2620f4645878b03f61fcc234823318322b623e9cb0b15ed1e4e18b8ac08d0f12a4382411d854a0a8c1e5811d1079101e5d888e7172e1bac4f7887110de306420345f78a9e01542a244658cbe1a1a194c4651776039c0748cc719850c46188832888cb119447186eb172e2ad43e387c513d6274a232c2a3052e330c6648bbb18ee1bac2db8125046e316448483d90d7e23444338b7f0fa611943c98099145610142fb8b6a8f2711ec2548bb688cb0f642db8125046e0264665847b14561fe40f686b512121654514868308ca2ec409285b718b208dc04c87f9051a07b446488bd0f25332e2548bb68fa722e43e94cc997621e5a663c3d905093316254847a99872e5c3424bc38caa2cc2526cb970b4e2d3c464842716ba19545e18236806f0e0c0c9402b80560e8c01b8a4c99831ab450e411d823a2842432c6bd12122df443288c29893136c624418f8cb6198c0f6818f03f932fe141833b17dd12d62f084b4997b29cc5dc4a0f8bd6283a11ac43f046a0dc262bcae503ce0d04588c31518e50d5e2f08356827b228409e88988eaf28a449f89a716b227ec53145f583da248407f882488e72ec415c87568317062c4c384730be9146e1e6851a8587039416147e989522eda1e0c7e911ea1ab462b83c092a32ec432f895088bf2c4422f4b2185aa15ec59046b98d7228144fe4ab590ce2ad265dcb0b15b90dae1b583d71825088e1118c8a9893155c6244cb79276261a624c3551341019e0338c48809f2bfc027457d8ada15f45e24cb586d218b2659cbbb06c6126a651cb75168d2ebe1ec8bae99432e041e189e91771324e3b78aed0f35248e5ae8b5912460f345dc4331866207aa206cbb907861032642c21909763d9263dcb77134e324a636c2a3052e08ea4c9ca290cbe2bfc4c94489859212240c9812707592c0615c8b0091832e5c4604c518bd60f8261fcbb7065e2f7404283ab987a10dc36189090755)) (q (ReplayFast.packedGroup 6 0x221420d4049938e00d4349403f97762e5c3df8bb716ae009c25480e5180a100c15282a30dd60a5c5b18c4f0aee305457a841b04ca2dfc43387b50faa09b42f08c3b175e2c2c0958b5900922b845dc847b02d600fc60c4265977609945db4403972e1efc33b42c58ce60e62132cb0b04c90a5601e81ab08b600f45db89470dd6009c5dd80e510ce06c40d58283054a0a545408c4f15ea1efc2274295972e1efc5db83630952117c48588dd11da237c20186730736308c5858ab90f22102439d8595058a20e414a440988c21b0c20444038e5a165c39d877f08060b1222dcb970dc9113e5cb8ae088130c3c2178bb907b229ca201cb07107220aa1dec7ad17610e7e2c08bb085130a2411e43918a86024a1c6c3c3192d0e2e5cb8c68869b12a43f6434797622444227849303ae010c5598693024e159a1a2c67306ce0cec25485850735012661d87bf172e2edc5ab84a90676301448583a5073619cc20d872d04ee1b0c39e842f16fe2e8c2e1804918120cf2112c8e704490c161b18686858b11e45e38b4d16950a765858bf285171e3c5c2428795da116a12ecb5904b900f65dd8bef01ca2c2c01e80270a2e0a1c5db403d97de00f45db828b16b22ee40b58bba85172edc5cb8b0b04da2eec132c02704ca0a1e3df8b9716ae12a419d8277085e1b0c20d8c150ce905ae3df8b9716ae12a4132890b0dd60f0c5858b9d08f628c457586970cea2b8460a896702661cb40b587a118b6165c37c8cb684db219c2f642678bc22a22132c0e5177509360938a5e846724ec1458c41024e2f4a0a0cbb916b224fc65889eb030e2faa097c027177612a406e80e9012e20f414d8ac1066611ec61e80ad07da020c045805f86460c1424e403d977600f40138bb7172e09dc375890915d6017c5f7406f8f1e07b449d8c0e80bf12a419d8585085e1b0c394839b18460d9c2de403d976e2e5c01e836706c629ba01ecb7f0f2e2ec415282a3025e00f45db89090f2e2ec425486eb0d761ca41198b0b00de2e1201ec267107a00041238097176e2e5c5bf886717461bac06e80e504ca24244ae868700be0504097803d17722bac55a803f04da1aec394824d15ba2c2a136c26d08d207a2136cb9715d6093456e8b0a84cf1eb440e899a84672dfc3c58267046500fe151829703f6218c41e803f15820ffc11b424d837e1e245474141976e09dc254847a825f1bac04b80dd176e0394132890912ba1a1c02f803d177209dc3cb8bb1095211ec5cb8b7f10ce2e8c37580e5121225741518297025e037434386eb01321fe43c7412f846e08e4128880501ba1a1c37580e51212257401f8b0f0f1d017e5ad896b0fed00fe013868704ee1bac072890912ba2bac2548a57107a2b04199894307da2f7421b852f0d86261c37c8b88807b219c04b8bb7172e09dc37580dd01ca24244ae826515d61e5c25482a3052e2d6449f8a290bf202bc12e8127053a26b44ad824711c62d5c23d803d16fe2e8c11b809904d900f604b82a3004e2d6412e82770dd60394484895d176212a414b824d00be00fc01e809480bf025c1518b591166097449f82771212037437582970f160a1c097805f012a2c3404c8405177228a43fc852b0b9e2cfc59b8140849b1bac072890912ba009c15187a30f1e20f41268976853b2e5c522426d84da1e3a143c02709521e3c61f8a5484ef0f0c1ec83dd050e2ee2132c26504ee0f641ee828684ef0a945db879704ca0d4c254847b172e2d6452289ab04ee256a143cb9710a109de575838907161222132cbb709522ee41e18b66847f2dfc2f28b4684531e7c4e6422192761652104c949184e30e414342058ca21fda0e9c83d0002306434c81e88307074c4c8413b9336046410240e395c22bd44d040279776009c5dc886702760a8c375829701d2039c06e80e504ee1b040c18209176e08842ca8b8916b2038c11f8bb9044216542548b19121207ec201878709fa22b41a6827d08f628c43418c7501ee1c3c04c8229180508fe0f489e1195108a6093823e81c71b042ca8b89146a242456b80f30cce038c07a81ed119a237c476885711762f1c5818ae315c108865dc8b59140108264848bb9058a2d645004183804e269c5dc406f81ce0a94151899b107a22b43e4806e823b24ec4c8407588ca2ec2013c02710ce1f8a013cbbb01ca082406e813b0b2a0d14151802716ee219c3758297172e2294114818300ea232c3e287c7051a0fe404c826504422d741a385a880eb1bac43382a3004e2ddc1a280e501ba082409d8595176e12a45cb88a50452060c3cb8bb101ce03a4152829716ae214c6108c371516094403a823d18da079c093809900022ef408e829c868f094411d429d870e1c3a0c1cb970d822e2451a890915ae060c4ef8b4311ba25345a688df053a1bec5c2434584120a8c0138b7702761bac5db8bbb01d2039c0728b97068a24243cb8183058a12a45d88b570ce61db40f387c900dd0d162f18a8a84cb2e5c5354209953a25245bb8b0b152e1e22077c48301dd038e2ca82c501c61b1a09dc13b0d8224243c08390838322c445b89ff16d9060e5cb88d50f8a1f1c277413b82762e5c6214135826a1e8a09dc097004e0a8c5dd80e901ce117457580cf0d2e1fcc0c1813b172e164c0e08001084e2dcc5a0820907f1060e48586970fe61efc5758a9f16161dfc413818314be) (ReplayFast.packedGroup 6 0x11ec108841701d2039c0c08bb702f2280c4ac833306e614f41d2418197762e044d589ad16762ec45db84170952109c1a98c13167e1dcc07380e90a86009423d8a31190608a41c08bb71762109c5c089ab135a2cec20b8bbb09520d4c609877308f6039c074854314622cdc64189590bee07ec4f5865300aa2bb42a284b306f22dc41d2824505060cec5658a95151a060454e878b0b061a544df8438845326842a284b3161615fc11486cb121e2ae2114cbad094e2bb433d88e9045110e60938a5a884f2e044d589ad16762edc20b8bbb0952109c1b183bd182611ec5188453135a10e44d680e901ce2eb45db845b128625640fd8c1888b716dc5c089ad13562cfc10883570cbe26245db8363095207ec3c3883d066612cc56581a70eba2f642978bdd0be910e65f6893f1311109e25986751615105e659849b06ce26ba1fecaeb162d0ef65dd83d912590eae5b488d884532904114439787b20d5a1b7cb5b17ce07b463c866a83a3061c0e8436196162ae21a3c585035d0c5e4a1831718c50bee6318c1885c3243c3c1862e854b2ec415c859c827f21ac09f42a38b8a0b1c243860a852f0d6c2a2421b89b60a5a09cc21b0272079a14fc86f12162e0a14bc21104cd0a464b2870e851f1ce44788cc0850f3d7450a8f5e84cf0f1c13341e38a2a078a13bcef7176e102438b89cf108109b61b38a6e844b1544092823701321c320f1c5190735074e54c8636835f2edc254828e831f2ddc44f4145895a0f5c1ef4135976e0ccc1b0839a825f377c3408396818f236c5d440af95d624d4274409792ce2652024c1450b31011e15c81e2807b28c440d4025804a2eea01cc0cd0cb6062c4c380ff104100b600c8021008d00960128b971616242c37587a70d5621c44378c18804b00b41518b9716161efc04b8039121603a406e803d054a1bac5d8802517020f6414d83c313362ee43c58753103e2324334871b051a1aa43c7825c804b02bc01c87bf004e2e5c0128329121600f415282971616120c3c48b6516ea2fbc65f8889104e19cc57b8afd187a0e640ff84cd010a2e3c02481ea815f009458587bf0eb600e606e802d012e00f42418027054a0a8c14b86eb0f7e2e5c602832900720094152803d17de0ca42418283035a30ac24187970386031a01cc6770d2e2bac382857f0a8a00e44b38499176209dc23d80af005a0a8c09a812e815f130c65f80af1831050617d864481c73d747af89110a06290c0018346818f2eec13b80c680fb0ccc03e8c3c805b00b45cb8c42805b14e4016404584ca328a016c025005a0a0c5f740398f7e2c2c570403792763102016cb97005a00dc20b8297054a0a7c13285a516fe00f424182a318aa170c3da8bb917760ca423d83f107da00bc0334037805a169414b82a5053e099401e8483004e2eec65083ab0f1100b601680e5177500b65dd8b97005a232401b8b8107b20f0c65e4037805a2e5c4658b57118e00f424180270dd610bc02284390d8600dc013803d090610bc3618439005a239c5d88b9711962d5c47188c905462dd461b86150906093c11c83f108f500de5dc8b59177200bc1cd83a50ce6021439981eb0e6e1bd410582e1195a31aa016cb97054a0a5c14f86eb04ca27ba012cb97005a00941528c43006e00e41948bba80732c2c3df80e2806f310c012803d09060a8c375836716160a443df8673121600dc48383bd05dd00de41e8bba804b009c19d803d0906145c01c8025188500b65dd83d701d2039c01686270f7e19da016c037012e2eec01382a5158200f4241835f07ae11ec00b80e718ee0cec14b86eb0f7e2c2c01687bf054630145608017052e09b42f5886716b2130c5dc818f03a500b650b804500e601fc3618bb9005a1854112812f0cee32d45d84037807a242c3df8b0b006e17ac43384250e462d9201bc027177603941af8b0b0f7e242c04b8ac1007a120c1eb847b14621bac50b80730d86185407c814117760d7c1528b0b158200f424183d708f60a5c437870706de06bc0938381006d05065758697028100b6241838106e60e0c4d08287032a018c0f5802d074506be15281fb0192031409789a11781063e06083fd07fe08dc4e48782815f0314064824717ba0df422d80c50192091c0608427035e2ec45758b59196202bc49f8151187e063c4c38a590a5d116e5dc87850182032421389c907560fc41f78236889f038406a883a88372ec432986c487ab2ee41ea8770842b138c10a44098e2a3bdc781430185ea0c02201cbb10aca272a041c93b153a27c203fc07f010610e21cbcde91255045e2678116869b2edc010802306990da65e28aa1072d0ca61b18b9718850bce0b380e50fbd0a5616682d5178909961098867055d08fe32f8b3882d70d54194413b90621a22099c90f05e500965db84df16460da40128290807f2c2c549403d96ea00fc5858bbb172e1efc5db8b57004e12a40728403052a242c01e82830dd609942bf85390eb623fc0b5803f16162eec5cb87bf176e2d5c01384a9180a100c14a890b007a0a0c15282a3052e04cc339866d146e0e6c6118427093214cc55c8baf0f6a08fc5d885e517d210dc5ac813b009a2ee441e858700921f4a099c03f16162eec07286eb121627d40998a7d0f1105ae0b5866d084e2ebc21786c308c2165417e4265921627d41cd8673026629f43c4416b9216))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8438e8f5509763ccc234440996160bf216bc4f108110a1e2e4828705ae19021a6c4ad16550cbe197834c876712a41d943dd87b20f743a041fd98ca07f2010c0230042146200dc0d901c22efa00cc0190036146210ccbcb03f103fe28f821881ef03fc07b89868ba722ac45144f589ea38e22e7c5d30b5105760ae82968b8b1a842fd4347868e2eda2c0c4cb0b01169e25483630945052e0a5853a860b0c145dd459b83f622b22ccc0cf01aa123a2cbc353004a126a27ac325136e13d22c9c36318cd16261b1862c8b030f342da8ae68643250c1908990884f25e421344699dd611a22b9c4f5029503ee07d80f70d19159e04c821c8a7b135c3c944fd915a191a234c3ab09f901d65d8876f00e90dbe06780d501c20dba18cc4690d09028605083188983170c0308b4a8633377c6ad8d4713b20c64260442791fa2714213453b898a2ff229cce1b092510ee1b883c308750176339805c851313441444431886230cc21b452b878e14a21abc91312120a9a1a0c34106ad10b65ba842c833f28a40cf44c19ab61b2426041db976205742ab81da852f155c14b451f9e9215ca28ccbcd176d101e2788406825f0bd40978dcc8143377c05044fd884e13c677b8efe873b2484414426b84d630a41ce44ef983223021e4c0ab0792166a228c65508a113a65dc89ad0c95137e1b1857f17b513361c781e8886b17941ec8434898313d44ce832480eb2ec457f807484b70abc12d846c893b1ccc401883686030f6c1eb8301042612740b88494893b0f641e18bb9172e1a1224ccb970d090c061ed83d702e20f0c5dc83d907ba29cc5cb895285eb0bd449587bd17560c0224ac0e505b20a9a249c14b17fa0d44244c4c507510e366ad89d906310076254801d065e0e3223cc36708f511d627889b7065911ce0ac898e88d32d640308a4480bb017440f40a98bc20cec0544465804a0aca22fc6791241117647a895088b70c0427843a99c5e13c218ec31d075111465048bb8818b031449587bd1756249a050c0a11bd21ef40978dcd124d10e65dc893f16d22be403540c78dfa031a102c969040908be050822e884f3c6c40444099e36202a203cf1b0e31100678c880a877b23ec20443ab91f63c121b5c84108110be672882f886a3394464840d381a6389a198c0d31c51002e069800a860f0c1c312432d860e1912192c3071c490bd617a861e81fb0bd419640c581fa187a060c0c101920314585824280cf019c5dc40958cba0252191c331176d0a7e3d7829e82732aac09c428986aa101a13fc86916a9029e0538bba84db0eac5dc414586c609b2016c1451775007e00f802c84f30d445884247878e1142122c3d91941088e26c822284530dac5dd421f81921d720abc869177904de0ab8136827f26b409f410192261b0c0808732830303143b14129934a208a083c16d0251031e37f80c70501029e1ad8474814303f4196408b8d822df45e8408581a6002c71486fe80ff2e5c4ee40658a3e10ba030c061135626b41238b3b177601945db8b57093501960308025176d01860838b37167e2eec641822900c20564032807f057208444c782bb07d213cc07589130f0e1ab45148929101e22843fc81ed00de220449c86bf024a2ef40e4827f1592221a03fc07f00c208a40fd808a80cb01945c089a7020e0604030807f045226ac4d68c8316762cfc59b808481172e044d3810703022eec0ac83e9107a13cc16d8bbb0aca05645db84a9066611ec5ee834d090219940e1408597760564108898f09e6244c0fd83e9107a0ae45db84a906662f743c38aa91132228463f86c3142e10dc2d2859f009a021456081d7128607f46008035051101fe083806102b208a40fd8bbb07d2039c4568bb680cb041c11481fb1776019413c8bfe80cb2e04083822903f601845dd806517762edc2548cb3077a18b4633857f14f611ec07380e9107a15544ac833308020e94048808100bd01960fd84e5107a2ffa030c107087208a40fd8bbb166e2cfc4d38b81176e12a43bc8cb306c6039c074883d08f6150c4ac8333080201945db83630952059c2f081bf189215dc492807f064600bc0304065961601941b184a9043e2c8461e8a1301160284053871080cb109c122815317310186192806500c110e659d89ad1356090433b4427921e2ae220bc1c507350fa615c83e8826f04dc3664381980211ca122c62d1616247c4878ac484531a5c4f5418184522cfc0c04229967626b44d58245020e1f9c3e78b3b135a27ac473822918322b62122c24506ce2eec4d78363176d09164f58bb71776041c6418b81095219c423d8c13148228c43298bad07a61f9404c89bf05720844139878f148d08a63f387db0fc21f3c1648bbb03de059c5cc8211055e0aa448980e70a8608a41b18bb6845315145858bb715c215fc3954107820e2eda0c0c7650f622ef20a4c0a3016b174405a41079762109c5dd814917760d4c2548b8118262eec1a98bb1167626b44d5841701ce03a40838c57096606045798228820f2cec4d68bb113562cfc5dd8b81082e03a40738353095211ec5188bad190612cc12289ab176226b42598c83188a194c4f581fb18ae2bb43b28a611652041a122caed048a1d942608a87137e1c3a122c9ab135a2cec5d8818118321c0a114c1fb18322b620c0cb3b135a2eec5db84a917022ec421383531356) (q (ReplayFast.packedGroup 6 0x7e45dd80df082604c4014809283f32edc25d8ee31a8e03f470d861b01a6372c17a88db04b2396c5d4836b176201ec1a1841d1e6a12847178fe117760f344ec8faf15fe197c25482ad1ab60864234871f09263cf4369830303f22ec403d841d17760f342dc868d04ce1384271883d007a126c17287ef081622b20fccf491ea20c7c13782670bc20cec6058b5109c2138c5fb843f107a1b0c0fc803d05ca02bc0e58a271ee2126c5fa88ad063607d416e84b3135e377c56d8b3d1666243c40c889884df351c4ec8d5b09263f847df8511189a3dc43a1826e89273b8c70d8dcb1c5e0cb417a8e231c7203b220ec45317da04fc60c42ad86862eec5d882ac86872edc5dd83431762197c18280af077309ec26185fe868732cc04980e701d2150a156c3cd01ca05bc332423b979208ec09383b882af1d940ab429f95fe197c3fc8ab70e6a1e3c54782830f7209ac1a1898a80f70a7c5d8865f00f60a7c5d88bbb04f62edc1558797083901ee5db8bbb00f60ab45d8827b0d050e5e487868513aa13b40a3849303d10aae5dc8453127e28a45ac84e918310a7e5d8827b176e2bfc32f8bbb121e1eac14f85e517622bfc5dd87ab121e09ec2db839705550a7e26c8bb9079a146c29484cb05562c2c14f44d9827e09e2155c3611616130c59e82aa89a7351c6ad838d08e90ce65d882b9024a257c19c862d053602240f344cf862a134c2fb41578f62055a207cd47081d094e124825312a911fe1e584a9115a20f4251440f93b208621e2c3c5107a067a1c7c22d08fe103a0d3c52f034d087e09f841f05362edc254833b15e6197c1c78a290b0a1b84073883d175a22b42678c73074a250c31581a71312106410f852e89af0d8c251441f976e161402d8365035d102e04786611286107c20542ff82b20d4c02d80e9125d053e242814e8433386c6e582f51c462ec418382ff0431124e4d9885484332ff44f18e1b09262ff4462821889a31fe40f64449896626bc384896918321f8420c8bbc8033356c77b8601003110761e6817309a20d8c26f852b0a8e16ac31a854d0bba073457742c7858e158424385b0871f259c1c740ed9dee0d4448b80ec86032eec1808c1a87a7197c1b38acf18321c140ab87e107a50ab616884a90b6e0f6422484d709b220f423b82ad02da159c1e9440d945228c420641b796e61b0420c842b0d0a2fbc17e890f191a27dc2ca841d0e5e19cc37081b717c505c646b864b0ce105b62368bbb02da05c4456873e836f32240db87b88bdb12a419c85ec8c37034c30d46ab94521aa439a870c8d4719dc62187c30a0d1a665dd8363096110b621681e8899b16540f681470e1d12c607284b10945132635b846084f31a5c60c84cc82d713240b5817906c612a43e683df04f220f200ccd47003110b64a5842c8d2b30e44c34255908609520e7c697039d1a0e58584c31832014a170c86905c1006670d88d70042006464a86828d2309045bd468d93aa1a2e3f1869708311a164ea84190115112e6ef844a88b7351c22d46719a8e356c338468393b20b72340c49b01ce331a1c6cd4707190b2e1658bee800b37345d88e2f000a163a33ec7ab00a630644dd87830fae209a0a1cc5904220f642db853d101a011c55580e9107a13cc566822300da17740a14653921e327447288af1352246231bcb3d157113be57484070cae26f214fc20317760f642f288d109ae136441e849b06ce014a03dc90b172e01ec438829f09dd18b65d885630c59172e34b85f903d112262e581ec88b7356c4ec814085f32e6c24482f888972ec46e5868108b50c6e58a8f490636112a2c7c6370b1d18b6106820f067226d40f3444b9f6a18b4278832b08961444186444b97ca112c2908faf0ca50d36255834c8ca73ecc37685111fa905ee0bd80e908d90a163a181e10c8e3f641428652896b16e410884b48c5f179c7d982f10c5a18ba33ac41912dd163e6ef858e8ca7194c290467193b20b722c7c6010b1e1b5a31bc8c50dad0f3e1e78046829719c433a814b133a0c1a25ec62d0c4e18da225cfb50c5a112c3108521097a1bc417886bf0a1d09fe5dd83c304fd0ee616483b885bf0ae416f46758a7619c204fcbbb06b6027a117c4bb045d19c67178e3917fa2a8c249412f81fa04ba335c2410ced13065af885916ea1302267c4cf0b0a1ecc4568b1c800f240c00346658f560a6232ecfe10c4119567ec86288ca73f547d788f28c97326c28c456d8ada2f6a117c71f0da618f2062c0c5136e08ba323c7470c6d191628782f08c833ecc312462f9fb218ba31ec6f7162a1d0c62686378bce3f64178862f8c42143a186c30d0e8918b61868fc88c4f29c43a2462594e23f2230fcf550e41002e00587008c37002c37f45e7a01a1bba2d3d00d0de5143e806850e85c702641714477946211da1e4c61b176d0b9e00782e686b300341ac434d8aea179a13fc34d1775067e2d38bba8047067c5dc401d804600720b5c4c902d50326064827e865f0cbc5db4207840e0f22183c325060d0a8e2aa82a2844705841114427884e2eda192c2f5064908be117892a8c2b061c4b8460b977600942d343878ece0e1a2fac0251965179e2f3867c876f20fc31e426f84de0eda10cc8470d1608622f6c33b18a1147e7a4851e8bc72eec245847a8bbf2c0c43b45c989520d4c5ef451f8e960b5c7aa44f19e92) (ReplayFast.packedGroup 6 0x2ed2024cbbb00910086010859084671e2448783b6828b2eec1198145003e30145dc81d102ce31742548363079a18d4137816716420d8c1e682730a6e1fac5e28487058216c2139c5ad0b9d094e37086df10b508fe5758be6846705145dc8049803e216448787890ba612a41828363079a304c4b582331762060447a865f0f562bcc4ab80490d42306411f42338f122bac5ba8be70f1e249401f41a1976206840db41d9976212cc0db41d188ba2ec203acbb111ea01d43d54145977612a45dc83c7003e2bac0e885e516b616f40a28967182e050c60980e701d225ac566866b155a2f9c04185990d421f642c1897511060ff20e8c619098609c20ddc6e112d506de3688bb08343197c4ab80af0d4212ca0c3c6d919090476297811d088505c625d86d282ab12ec38f4153945224fc57588010c0e26420a8c9851771007e5db801e82070ae40a8401f803e2e5c0818c4282a300943db41038bea007a080c8b911dd03de43387e2812714447df8c4d1fb21c7c50d86f7061a0b4203dc78916ea204c408896114f901e65dc8061004501de60c8bc280db257453e401f95d601ec15c806d02b21f0c03b807b17760ae4036816107c605943e1801f15d601e42dc81670572000449a84f715562c9c047809280f31a5c2dc82b9096a07d404781e9046e049c4dd4077977224fc514806116b2008c3a884e902aa0264139825d075a07440c381d5183207b40a8865b01ee062c4128b0a80db2eec575807b05722fec036807b1776007c53a826680db2ee449f8a2900c22d64011875109d20554600809904e608dc12e88b303a2167c5db81d5183207b42ca81fb01ee01b200fcbbb15d601ec15c801f177224fc514806116b23004011875109d20264139823714c60eb40e888b300de167c2d1836718322edc081865b01ee306c0fd815302a2062c036815916162092036c3e909e61b8441e89130202200c50b40679226094c5f787890d0a2754093894d11161acc1208878803f2eec1e685b91ee22bac6a380fd1c36186c7718e5b088e01ec15c80d309760d0c6ad80a113b2190c5d4836b00ce27042d2806d02b21f0c0b281611bbe2edc33b8c07071a12a477b8b3d06ce0b940a1814b183a304c073883d1dd613bc57280791f5e01c461a801f0a3219dc59e807115d6301c1b38b331dee2c2c6ef8fe113b2356c6a381b7121e2fbc3c48b651b9a01dc65c8673057e25741cc8df313ee1c4a049cc01046d01c6487836080db2eec03d83e900ce13cc48986e1138216941a183cd176e12a4036807080ef14447df8ee31dfe1924200871f0dee235c79f86d3162a0a1450d80ff0db22dcc3f989b904123cd418181ec80e32c2c4898cbf0f12098421789630a0101b634684c3197e0c3c3618425167a21a4138406780f6024c033815902ce1f0c585890f0c6e19da033c0931c5e386c03d8bbb0686028471c85b9079a16a45bf8e5b1a8e03f40698643175212ec7b88067081a01b403d8bbb09e62edc343835f0eea06f2036c1431a8e03f470d861b1dc6111c1b58a291e6a12845128a2f1c5e356c5758ddf176e116c3468b0b0f1200fc1828ef706a203b47a4805315be2a647f0846910ea2fd46e68005172222fc0b8831a80cf2eec1e685b90b522dfc0338a9f0f0200fa033c07b17760f342dc85a905720d0c04983e90dc213cc489806d00ee2bac0388067063d050e1b38687176d01c6279891307d21b8404985b9079a16a45bf896712d22edc20c84a908f2050c1e68bb7095211e436186c10d7630640fd883d158201c41f684308287230c15c88990f16205c3ba8733158216541ff8232820f14dc2c4407796fe16e457584c30f1200fc54f831f00ce19a40608c1880db01ec27983e9012616e45dd83cd0b5217442ee8b7f06862bac15c812518b209cc1638aa500da01dc03d82b904e602642dc8125154a2eec16383e90dc213cc1e685a90ba217745bf809306860d9c5db84a9028614f431a883d0eea07340ec81070f1606ec0dc855b053d01de1c583970ab613fc284838f178a08b4229893f1662101425289910cc611ec3e881a103ae1dd45d28077069d0e5e03d82b904e602642dc8125154a1b845db84a90a7a20f43ba81070f1606ec0d081b9053d0e3e2ad8509071e2f121c5c143176d0a7e14f8aa6868720b407280df176e05845ca431f96160c7a050c9d91ab6351c71180c501410c7e3c48b7f05fa130c0f68a4b0d6a25844348b2d07ea19b44be88bd024e2552033c0030ff21ff408480991286019a181c93f00c22d6448d42dd9b9a0c9470d814a85a314847d98258855b1a645db426f89ca139c41e84d682632ec457f865f009224ec34a407b80f62edc5d885f507160094172407b80f62ec40988bb917da0aaa12ccfbf0a2224720fccdcb1c36112c19686031ab504c65db813082db28cc4fb849114cd04c65dd84a903f2024c098816d067613842718725107a22b424d416d97620d0c09881f90bca2eec1e685b9036e05b4370820789522ec457f865f197e199461e8bf706ce11e41f8824f0d0e08ea0dbc15716ea243c3d586650f122c2c57d8c1919721a6c42a413183f2024c5dd813109c2138c41e820704b104c65d8834302622eec25481b684b322b424d421988320fe4359416d85a2081c0b641b784321a5c4ea8665161606da10cc27b0d2e1eac3f983968263))) (q (ReplayFast.packedGroup 6 0x318c3cd89750b2a0a4437084a9182d06ce01484570d2e05a602482990f760fe2095cc2f05a605a40db409395d625cc17d4029976e024c5dd812b000e2e4457581b300e22eec09584a9078617ac19d897b061e111436180ab00520d9c0a18c130376072c35387350fb21a94148887b12ea0ff20e5caeb16b6123a014c1d1177601c419d85eb061e02ac36183c312f611145758b5b005200f437081cb02121a9c39a86a510fa0a32014c1d1177601c422284a907862d6c0dd8a3b0d4e1cd4352887d0fb22874609802905720ed20d9c08303662b3c0a184c703062f9c0ec41b380e22eec5758b0b09520f0c2f88b5b180e1eec65f878916ea329461e803f0e9a111454c8a9b0bfa090435086bb05d206cc478884483b3216411941cb867617ac18786c3185e1cdc3348733121d06ee5dd896b0306166c60941b38c32060c51d86a70e6a20d2095c093000e2e4448780a9176e243c65f8bbb0952186403883c315d606040958071078612a465f818115d62d6c01e827f02861b8408486690e6e1ccc3618517061d04ae0c18be68153216430c85f116b62c2c3c489db084a2dd46528a9303ca22ac453804b02562a644228c190151037e06f80468307196c4b580af0bf905165ad81450fba04220c0c8590d4e1cd435a88ab101e1a94222896c828b1b8415c82a8821f174c40b8960803f2eec0e88159092a161465f84a9121e2e4403883c30be22d6c0878367159e0d1460981af12c2071419b801e821f05640388aeb16b605143ee810f1475051637082b9032d043e42c86a70e6a1ad445587d90d4a0b2422282af12da2e1a049c00716b629bc4b4896710be2d1c5ba407996b625a44b3885f168e2dd203ac07713d501c65ad8bb900d61ab451486d5135a1d9c60c84511661007e5758b0f12e207b43ce8ac30f362abc55887670b8a0ba2005cb0b1589001e0a28b97003e0514003800b17760dbc59980790b021a5c585877f151a01d40388bb680f301e400f407588ae252c3af400b828a002c00f807515a606da03ac00b003e01e45dd800700ea03a4073839080eb2ffc0054049812e090403a400b803e002c0a2845716761a5c024809700eb131c0f4404996762b3c4ca82408017007c03a8145000e2ccc59e8b3b003e01245db8bbb07b2179425480711772223c3568a29127224cc4a1859504e6002c3e1816502c22c2c087870f0b06304c25f835f1091002e4478bb9126628a400580930d3a29645858180809301245db41818482043e4ba898315b501c65dd84a907b217943aa853d107a206c24d88ad043a02ac1f8843480932bac00f814517762cf459d84a900921f0c58584c7180e01c42fd810f0dc21a745f3407199762c2c14c8b270bf60d9c60b83bf177224fc2744049800e2eec00f84a900f2179465f8bf704c213ca003c01f000e01240038071060a2eda038c145167a001c0b38bbb15a6081435f80710b262eda024cbb107822ee40248bb6800f001c5d8801f03021a0a027cbb1009e24d40ec410f828606ec17240939772223c3568a2912721342005c6e107d1001e00f814500162cf403c85b5000e05643e1816502c20d040384007803e051459d860d000e2b3c04d8c18800f007c0a28b3d00f2002c123829f04622eec1e685b515d62cec3068b910be22ccc59380070dc20fa2003c0931462311c5128183000e0b244788b25055e1244073891319963084087878b044622b45db410f9142177c54940078e6e1c2c1468321089a043c025899f088a001c24882268307311c1e681ed0f1e24ec0d98bb714ca2a3c29e803d024e1e2c53440938fba07b43c7893b03961abc1c38a648017002c57581451722007c2f88b33167a2cec30686c101261f0c5f08697113a2c4c60c83028127002c049868c82131e740f6893b030502a65758b351475024e00f8bbb00f229d4133400b803e01e40a28bbb167a002c072880712260b6404987c302c20d845db80a91729024e416800b828a007c59d860d00161f0c5f08b0b0bf5002e00f8145164e2cf45758bbb040a050c18f8a291676183403c84bb1e923ebc7b88fe11cb6002c084801f04ce01e2005c36f053e2f9c5df800b1b9a013c3b78157126a25f4259865080173cd44ec8d5b1dc619346a380fd1c5e002c22382f5064a0cc4321861717523bac234836b0756101c43a8b1501263d4479e86491dee3bfa102c01f028a2bac5998b3d164e0b1c4b5820505920abc489880f091d081600f896b028a2bac59387d9091d042600f8145167618345dd8b33167a2c9c1028079079a2bac0ac87c302c201c45f0890f0d2e138460c880f03d22edc41e8935007a0422102c2d1063e3734027893509660a7c102837685a3007c0a28b3d05a22eec7b8807909763d2472d8d4701fa0bd41988d5b13b20c943218ba91dc6185c5148f3508d221d458a864d1c5e002c223836b1dd60eac2038faf1fc229d4049836f053e3d445df8f3d0c923bdc77f41098212185218fc6e107d10c0e49a804b13210b460a28b33167a2c9c00f82c712d60b443ec8a6d101d0b46575848e858f1b841f4412d85b604b2160c4870582170213fca3104fd08c642c8b75046224a214fc7350d4e1e54489835713860aba03ccbb90d5a01e20a2c145176d0a166a38e23014221b40974273867621cc3928139191e09be074849a828b051400f806116be) (q (ReplayFast.packedGroup 6 0x111c06980a10c862ea41b589d91fc23d242888f71000e0e3426985391dd60eac20384f10126147c58a832b012e3b8c0018e5b03be386c050838d0a723bac6a380fd01a6190c5d483ab000e38bc4ec84d30126147c30d844706d6101c2788f71162a0cac5dd82b9032e039c7f08f490a22012c72d8d4701fa000c70d80d30142190c5d481df071a14e47718eeb0756186c223836b080e13c471789d909a60ae45dd8159032e039c07486e11c722bac25480070a223dc45ac893f027e300404181370f6620f4456829b00020c44560850b0a122a9411b81d70132066422483d308a5012e5dc8bf500960c347d7862e812f3efc0278bf501fe28a449f813f012e373400c409782ae2622049cee31c3602847178e3901d9020e7f08ee31f5e107437b8dcd003203b407f851f1f662c5425e407d93722d8c34b857706c601f417086c117720fe40498b77057200044b38799107a25140b181190f16020c4aa4093883207a433a84a9031e0b8c5ae823913520cec01740838202226a03ec69716b224fc4d38bf915d60b845bb86c1027e243c33a85cb137225140f6877d031a226c0c289d080f30d8c0b382df16c626842a5855505720abc19d84a911d60b6c08385d517e1014609f896102a62b5456585cd1831013e0f0864680970f2c09b841f03cd012613d8988807b2eec2548ca680530984131842e8007000c024401f9362025a00ec7bb098d000e5dd8003176e12a400e801f009e0c141b186e101d2039c4b5867f03a22c2c2a8892502ce31743f585450d2e15ec04983c5078618d4160822d19162f1461e878b0b76176414184331522092c1b4401f977600745db84a9005228a43438bb906be0f0c01e80e703a22aac00f850680532eec00e8bb70952000c0d0869700520d9c4b380510dc203a4073896b010601e4585807c80532eec00e81a1176e000c01486e101d2039c4b5804b00f22c2c03e40299776007434b81a1176e12a4028835f079e00a2049cbb900d626ac041caeb09522d6c5dc806b0d5a24fc5c089eb135a09b40fd87670ebe20f4532833303aa30f42f981ec80fb1e245ba82fd03b229f203cc3cb0271012e5378b910d2e2bac2f88bb900d61ab414789ab135a09b43af824114722b6c582867880532ee403589ab13d626b412084c6803f32fc130826317ee00a4217401d976e2eec001801d009e0c14370896b03a2243c4928070803b2edc0038cbf03a22eec48784a916b6000c34b801d1452050c3438bb914de0d7c1e1847701ce20f4555807917de329426181b1162500765db8007197e18640e88bbb121e12a4001818300e2012c1b38c190d4204fc306801d12ae2ee45c081610236045c1608635003e183c4b6844106e200bc01582b70add012e5378bb7197e2bac02587c3180d012e5c8869703a2243c57585f1176e000c00f8b1303a22eec4878859176e000c00089351322012c03e883d0d9a1e2c45083f516fe2cbc361830f00d501f615c82a880f32e4434b81d115d617c442c8bbb09521b3400f878b162624d44c8804b07ea22843618b7f085d01c642c8b7508120baa00fc8590d76183400e8b2f109a1b3200ecbbb03ea04fc23f8bb88007000c5dd812b003e10e400e836f16e62edc038819f0dc201f2024c4570d2e01244d8807907f101c622b8697010500765db81d11776000c00f8457087200745ad80a902ce2bac34b80ab00e2024a055c0a9003e067c21c409381d20cfc41e80010126281a054c01f08ae1a5c0414093862e07a2041c16912ce306403cc241098d007e00f8bb680e307ec508812712f9007e0388bbb078612a400f8363060a304c4b58062803f001c0388aeb1776000c095801d16b6216448786190d2e32fc00f81d109520f0c57585eb061e02ac1308807161603a403c87c302c22aac56d88ad141601cc23c40798bd60c3c1308506803f2fbc1b78b75194a00dc0d885950bfa2c4c35d8bd10e6619a441f4003976e07445dd8071000612c4072835f01bd000e5dd84a900e20f0c0018363060a304c4b580628007007c0038bbb121e1a5c0898cbf095201c41e18aeb16b6024c5c880a90302000c3e1888d091d000e00381d11776243c2548071197e0f0c34b8113172202a40c08aeb003a2d6c001861903a22bac0a284c31831007e487869702262eec254890f000e01c41e18aeb10b22d6c00f8363060a304c4b5810f02122b4403c401f8106001c65f8bbb09520744487807107862bac00e8b5b01262e4405481810006007a089caeb16b625fc3af86bb0455000e01e81430d0e1b840738109115a000c39b866902260dc424e409380f229ba041c17502b206da00ec36f003901f61048595060a25ac0f686b70fb2118447888f7146a05b2031c23f01b20762028c3df094600a2027cbbb09520d8c0cf83df00532e04035401d803a115c34b804913620fe4120885f11c100765db8bbb00e20f0c049804f005214fc29a854115d62d6c182801d033e12a437080e7037611ec2438083091e16540ff86a70fb21c3414889570592014433182af0d2620f403182d500fa07cc0f54093800e00a40498ad116ea183a049c0290a822edc5dd8071078621645ad8305033e12a407381bb053e28ea027cb5b1762013c47a8c930d421b6c4cc4029976e00a422b86970366024c0b441b380522eec22b807115d62d6c0d98c190ece) (ReplayFast.packedGroup 6 0xd4001801b000a001c5ba851117760c145d8865f015e055c15580191f5e0f1408883b880333d245d882ab0976396c6ad8dcb1a8e103c77180fd1c36034c17a88db1752006479a846910ea3bac1d5861b088e0dac20384f11ee22c54195865f17760c1405785fd13b20c1c313803717760d8c2548305037e0cec3398bdd004100de7df8c4d1fb2169c178850f0c5209647d98bf501da07e471787ab0bde04c201ac90f0f1209ec5ba865f015e2c2c3d58697112617f4541888903d2106460a86bb17a2102426640238e6e30b409d4021921e2ec457f865f015e1eac34b85fd0d1e07a44b086bb0a5e1ccc110898680373b8c00180051cb6356c6e58d47081e3bac5dd84a901fa386c06982f511b62ea41d5861b088e0dac20384f11e923dc45d880071fc214440ab82ab078612ec00c8f3508d221d400d8bbb000a2ec4001815705560f0c2548aff0cbe171c3328cbf0d060d9c23c8143187a304c1f8820704a208ea00dcfaf0c7a3efc3328cbf0d0617ac1b38479187a304c1f78206803328a449f813f131100165db8003057200640b38bbb1636006c003800505be0abc48986e1137200845dc8c5d16e62bac34b803517760a8c16a80e701d20d8c0b382b9124a2d8c46989a1067e079c2a58635140e0a5413a89430abe175c2df895507ee008a01ac2090fe616540f6806680470da412640219452269c5ac8b19127e27ec49f8b59134e2dcc575801f0d2e09745328121124a275c4f38a668037000c5dd80190572059c58d82af12260b7c3708007000a01f434640199776006c6178d471ab627640018e1b003611cc0978e231cb6377c1c6814b01fa034c46d8ba91dc63bac1d5861b088e0dac2038697161613140038005003e3f845b985111ee20ae43608019121e106477b8bd117723cd477f827d0b0e11a44aa8155024a3ebc37b80231dc619241e4802114fd008e79e8171045e2c5431385e705e2143c3108fd90c4a3ecc0c38fbf02320ae42c38ef7177611cc6ef8e5b014a146446b803502fa05fc6f98022806b17ac5dd83c3055e0aa462e826101ce20f44568635066a2eec254843b16c211ec0178441090e15ba011cdcd057d00863d58a828037001400f868a8033007c51489a716b22c6409f867510d201da002c0031776001415c816700320abc65f801a8033000c70d8bbb000a0a147178e39000e2dd472d8ee31a8e03f430d844701a6190c5d4836b0572059c58d82af12260b7c370830506c612a47a485111ee22c2c2618cbf0f1200843c48b0b17760b7c34b8aeb0572059c58d82af12261b8418283630952006460a8b6507ce2584121882115aa000449a80af132220f43318c5b0232113c0cd40219f7e10245498a9f0b2a00840e28c228043116c1a88ef701da3bac60e851f05ae101c58a861f06561d0c0108a9f15d62d6449f8051180200e4339878f073614cc355402197722fd40f08fd90b4e0bc4287862904b23ecc7d785c7044900665dd82df01ce03a41b187a50572059c15782db11d612a45b187ad053611ec00c833b06c612a412e8aa1037e2f740dc80910a4e17540834019977218d403c400595d600145dd80e505722c6c430816502c2301c1b3803c800b000c0028bbb08e62c2c34b8aeb05722dd465f8789121e00845dd8473121e1e2465f8b7516161a5c57584a9057217ac00c8807055e03a407387c302c20f8460382ef1112209c456829b141e00040a1867308f630f4361824f0832078c5e887690312250c1f68bb916b230040a8823d0a1601ba010c40915262a7c54c8a9b0036201c15786a30dc2039c3e18b9117162aac60388891972209c00081430d6a10641658bd1129e0674266814705da197c31182e88037098c00cc4a904920984014830f17022ee401180990129001672d8ee31a8e03f40018e1b0c36111c06980a10c862ea41b58d5b1fc2001c2888f711c5e2dd471c80351bbe116c58584c3121e0d4433e8eeb1b9a00141d584070dc613c428f8b1506563bdc01080351776243c2618cbf0d2e12a402480190f860a6200cc00305720aa47718e5b1c3602847178e39006a116c1a88eeb1a8e03f4069864317520eac6ad8b0b1776243c261867d000a1b8c28f861b088e0dac2038dcd0f1232fc34b8ddf1fc212a47a48f711dee012414c8241000220f408c801900060ae41548e5b1a8e03f470d80d30142190c5d48e2f1c7200d422d83511dc63bac1d5861b088e0dac20384f1000e2c2c5dd890f098619f434b8ddf003624fc5758b59180228a415c829916621eec120866313d600040c989e9107a141410b86cd0132149401183fb16a1006e5ac8ee306a23bac3c4869716ea38bc57585111ee20974041803714ee22bc2fc8419027900665dc8f3517ea12ec4aa831b0032235c00d865280433efc204804f01fe006401088d680932c2c1b389670832090c21282450ce61b0c03281ae806b2dd45dd84a9057205640cb82af0dc2039c489804b179e06a40de81c5197e2c2c261878900f60ae45ba8159006a2bac2548a2916b224fc60080490336198c598827906ce1ee41a384be806b2ee465f8aeb068e09ac1b388ad0cca0a643d181190336204412085170cc600d44b0893516a226344a0837080f710245f78a930f722a7c14c859500f620443fd865b0d1230b4135404b83be38bc72d8ee31a8e03f40018e1b0c36)))) (q (q (ReplayFast.packedGroup 6 0x2eec0018bb707b212a40768c13146200965dc8b59134e0d2c5dd8b7d18f621a4109813f0d82000c5858789121e02b45d38a7d053a00944a5806d00bd002e5db800b173a000a005cbb9027e2eec5db84a9001600bc01cc157027e000c60c899307622f7414186e909661814585402f82ae2dd40018b0b190e1eac3c4890f197e0f9c5bd888d0ce607a41cc81ab067a1fc414e400b80063d240058bb70cae351c07e801d1c36034c6ad89d9006a236c5dc84991cb62ea430d82811ee22eec7998bb11b9a0ae460f8073077a3bdc2138077005e11cc014832f00d638bc43a875900ce2c54021832b015e32540718a1a805f3d246a380fd003a386c0698d5b13b200d446d800b1772126472d8ba90c360a046e68c1f00e60ef47998bbb005e2e445c58ef7084e01dc5d88bb70952000c32b8f7116b22dd42888ddf16161e244878cbf013621d458a832b0e8601e4178850f00f631340f08faf14363d441bf8327057e006c4728e2f0d0e24fc01c82fd12622a4c2c8815115420c72071c6d71459026e4888287067a0b14410402f80162ee424c8bb105722eec5db84a9000604fc5ac8b7510a2170c1ee89ab0426106423d806d02b20abc017406d96161a42035cbb102b20ae47b8851100063ebc071806a809b2c2c3c4890f13ea01b2005c00b00062e745db40298952000c7ae8f5f1222056c50f82010fda033c1418b0b0515002e5dc813f0016055c60c8b0b190d002e5dd8003177201845ac845507b22edc254847b1762002c0ac887f005d002e0808b3d1772018400e8b5908aa2ec415c8bbb07b22edc254847b1462304c108813f16ea2c2c4878789197e002c2f28029187a10bc279808901221b0c3e180f901fe026a005cb0b1772018421286c3085e10dc2cf85e1009a002c5498241148628fa080cbb900c22d644c08869027e09c2017ccbf0352071c0e2802e81ff2eec1378681177503b65dd83d9015101ae37b806a81bf1cdc3338a22803b000c00e8b9d176d032639a84c8818b2eec1ae8b1e81833ebc28880c4815f07843a38511018101ae43a8743162a01e462680ae803b2ee400e806b0d2e27aa062c6270c82030603c80af80f61912056c737091902a60548bba81571824625829281530d4c66240a5806a13d2050cbb1124209a40f6409d8b2a12340f6409b977222cc0f6408981122ee204ccb8b0775024e0018353175a12a4049409786a612a40d7847b07460dcc03440959772035406c84a900ae024e515847a8123097c5dc4089927a286439340238cb2008a041c3db041e0222040c01702c20b9a03ecfd90b4d01ee7ec865c80f33f842f340778942187a03ac3250c8500860108bba80e70b745d84071829e2eea037c7bf10c1019e23a814080cb165c5dd4063801e0d6202fc41918f5015e2448bb8803f136c00f405180c22d645cb8a6a809f059c14b404b8aae13742bc40499646007a012cbb1121e0ae41a98585004a05640008335055e07a40e2866d07420e6a011c669004500e62b1862d136a16342f64037905e20cc22f4035818a04ba017c1c3074d009617f81590572096c5c981a90a590086555816502c2039c01e401f86aa265a003c2db0699000e5db80070406000a003c0030422000c1098007003e00945af8ca516ea2d7c49f8aeb00421d9c3c3809b14ca2b3c54f839302a5009600f84c1000d008651489ad00e9007e00182031776000c00f868706ca0d7c44a401f9772007c4878007000618640c18071041a083c23f401f803e2eec5dc8003078612a4609836506be225200fcbbb0006007c1b2835f1129007e5dd8687000e25ac031401b8b1e351c6ad89d90659001e5dd8bb70952000c106820f115a080c1098687000e1e241228b7507be20f448784c3000204f45758b0b003619a453e401b921e2dd43c48b0b007e1a5c1208a7d03d226ec415865b149e062a003cbb7000e0cec5dd84a90006083410788ad0406084c575801f0036243c34b82451616130c1ef8049107a2b6c000824080372eec0038bb70006083410788ad0d0e12a41018c1104260c041a3841f00ae243c3398895007a0a6c00086e108f625840108003083e2254000820d0d2e083c5db88ad068e06d419d84a917ba06b4608893f16b204fc00d81fd048207a433180c9034d00865dc842b13b60ee43618bb10c260fc41f78234803f2bac5db833b1776000c106820f115a1a1c2548203042606fc2bb8673074a007c487878916ea030458584c313b604f460c81770239007e0038bbb176e12a419d8003041a083c4568577005e0e940df8673040630441098301083e06b40e2890f112a00f414d834d0452281c629847b01021424056809d0122017c03983ed16fe1754309849d178a1b0c39e8737113a26a417b401b8006083410f841c800f000c10182130fc5000e0038003172e310a003cbb71776001c00d8bb900060d8c5cb8851004a27ca00dcbb70c16000a00ccbbb01ca128a002cb7316b2269c25c4003803e000c0028bb1000e2edc00c86990035006600f800500322ec200fc00316ee00145d88aff0cbe007c0ab85fd121e1a5c3d589b900421a3c3c781ed12920a72010c21903d1006e5dc82ab134e2d64434896e800700145d8800300360ab413d82aa8037000c0028bb100332eec25680e502ae0aac60b866480072edc5dd84a9000a2ec400d8363060a) (q (ReplayFast.packedGroup 6 0x2d6404c87ab16162e4433d84fb16f61aa401b8043083227ac49b869e805f2edc5dd84a9121e1e24005813f16ea0094001800106aa2d241ee89ab13d6304c04988150ab203d41ce4025804a000c5ce8bb6804b27646ad8d4701fa00d41988dcd00ea02140008bb7004a15fc0018355075e002c5d88bb917760cbc64a8c1f005e11cc5cb8318805f38bc0528b9b061209dc2548f7116b2144479985570cae3bdc7a484991cb6104417f8bfd0a0607ac0178427157621d40418fbf162a1e941958faf0e86313403e82f10a1e19547ea88f314363d441bf8917127e00240008bbb00062ec415c855702e6002c1328045048a2af405481230701012e0818472804b00940018b9d176d00965dc800b027e243c3c48b750002000c5d88557176e0d5458582b902ce2eec254807915a6212c27d8673182a2e3c012404393d627a201cc00b00062e7424c8bb88063036c054402f8002000c2ab81730096314c5c9402d8002133c001402b80022bb402a8b59128622d412b40258f12000c0008bb706aa042c65c402180de2232005c00b000217d45db400b97760004001800b176e03b465980e701d2150c1c484de803b000c000835b0a9215b2005cbbb00022edc65986e1000603b45188b9d0c3a002c5dc806116b22eb458587ab01561e244878b75197e00ac65c401b96160724016400b80062eec0008bb1176e2e740768cb31772039c0748543009e01541c180011762000c02781670aae13cc10882b9054a064c65781190b5e174431f40018002000c5dd8353176d00060008003173a2eda000c0011772006c5db815717762c2c6438c1b048a21ac60c40019772000c005800101962edc5dd84a90071002665f81c7082d00065dc8bb7001204fc5dd8b7500f22e2c5c88025176200045dc8009027e2c6443481ce8003000410989e513e60a8400e400197722edc65f8bbb095204fc3c48b0b0016000c08f82b9005e05843e1816500420a6c5bd8b6509f60004054867303e207a41cc815706f60de40c8402f80122ee424c82b9176e2eec254813f121e1e24585800b16ea0aa400e8c8702ae224c07a81e90ce600043a7883d03c60452012c90f0f122c2c5dc813f16b22dd464381570f56224c07a81e913d613ec0d181ab0e4e0a7454e8036803b00740048bb909320ae4005811f1dee3ccc72d8d4701fa386c0698d5b13b200d446d8ba91936377c1c68025084e031c13b8f4900ee2edc65f8bbb095204fc48787891616000c32b8f710416373455982bf00b207c412a832709f62084286837f0f761f04120867310ea3d444f5800107362c5450d883d00620cac06084f9010100260048003173a2eda004c0090c3a000a004cbb91776000c5db800b0012032c25480388013243c5dd8bb9176e002c105800309520f640768c13146200244dc8b59134e31d2004cbbb00062edc0768a3107b212a4609890f16162ee4005820b16ea2d640308cbf00560bf4026802d1772000c5db80ed06fa0e140048530805b2c2c5d687ab0cf500ae1ec84a90bc225ec217809101121b0c04e4029972e0c62012c5730a760ea41a8400b8006002c0128bbb02ae2c2c3d580b1048a21ac2fd40259776002c00184ad003601c45dc401b97762ec400180e50d9e2eec00d80e513d21f7c0168021176d006e30e80028017010c0058bb71776006c25480388037002c5db813f0fd200ba005c00300162ee45ce8bb68017002c00d813f163221a40e7401b976e000c00d8bbb07b22edc254800b00a201ac02f847b182628c4012401b973a2ee2005c00b00062eec5db8b9d09522ee409f8039005d002e6a380fd003a386c0698d5b13b200d446d861b1b9a0c1c60f8bb10036077c17c830917762edc25480030cae3dc40348f4900163efc5ce8bb91e66126472d847300e638bc1de80671dee00a410084271576278c43a86d7162a0c9c195837f1ea2286c06084210671006e5dd8bb70952002c7df833b00d22ec40018b0b0f12243c15c8b9d177204fc24c807917222e2c04d801b048a0f5c1ed82130055006e7a48d4701fa007470d80d31ab6276401a88db00062eec5ce8bb90932396c5d48ef71e66373460f8073084e21d432b861b05021c5c03b8f71162a0cac5ac8ddf09520cec5d8847b146201ec0608a1b1ea20dfc19382bf003624fc12e88e51c5e1e3c0a88c3c80570084023883d02322acc015808b0a461454040408b8f122c2c00181af064619cc0ff884b10422e34567883b128e1ba203dcbbb09520f7c23d8bb105720cec00181250ac618b41858021107a064c366837b0a460e9203ccb7510a2170c4d5806d083101a65dd80690dc2126c5db4069800601a40308bb9173a2eda034c3d900163efc2f08003176e0cec07684a912f62e74518842f177202443618b5900f2022435f8b0b121e02b404b851d0f1e07b4339806902be250c52e407997620854001856507b2178422a887f04220ae435f8159059e0b6c0cb83f30b5211642d78943014602f42b8855d03ba100c0ca8c7106ea07da005c00b00872edc5dc8b9d0005002e0058bb7177604fc2548039005d002e005804300062e745db406b973a000a021cbb900862c64434813f039d010e021805f97722eec1ec800316b2269c5c88b3d14022edc0548a3106962eec1ec84a918261b044878425015a022c56b80ff038207b2021cbb900a2) (ReplayFast.packedGroup 6 0x26b44d58bb1008e023404386c300da0ac200ec9a700122eec5db83291741006e00d806119062c3200dc9a700122eec06e8b81150a268c10684fd176d00664d38b81001224b45db401596b22d1400a88ad176d00565d08bb680172ee45ac8a00800f002c575800701ba084421e82e5180d002e00383d9125a2eda003c01517621eac00080071772086c0198003000200240038bb9176e00d40058019002a2ec45b9802301c22bb405040198066000c0008007177200645db8035001219a409940198dc2027a00ac03300060004004800717722edc01a800b04222dcc00c801f1616244c4548023005626e43708bfe80170324370809e800f001c5db821100120004001803316e6007437080250016007407386e10012009c0308b59042200040018033002a26e4520801b1226245448282c911f2250c1578a0306260c5439381d3148d006e00e80e90002039c3708009004e2edc10880331372290448982c9055e05e44ac4015804a00245b9800700360084070802280172ec400c801f122600540054021804207b2012c033176e0074370806116b200243548a05019200d4275401d976e32cc000401b95da1afc4e6401580421fcc00f8bb0800f001c0048003003600544d88129147a2ee44a1848507a9005600d80e703ea0054009800d00122dcc000817304221b041ab8037003600540098bb7006200741ca8bb0803b1b7400d80e7042200040b9835700121b041f28b73000600942bf801d0cce00c45d881db02ba2ffc3ef889d135216840148239011e2ee201bc41903d21e1c44c8c99072a0e7a018c01b01ce0f94108800102e60d5c36e801d01e600040b9801b01ce0fac00182890dba0f9400a801306b6001c327803116b21b9c3cf8c6e80631e345dc401d8012000c1d0863880370004001835b000e2edc2bf801b050600740f7854314f62ec42b484a90cdd00765db8037177204fc0038009025200c43608b730002084420c81e90f0e2264489801902ae2ec200dcbb70036120c000857f02e60844001835b07b204b465980650bc603a44758543003a052200dc001176e15fc0018173051200dc5dc806100122d645008033027e001c09486c116e60d6c35c89fd07b212a46098039019e2a7c3c08c6f151e2ec400d804880732edc25486c1069216545c480df12ee288c0f489130ce607ec0bd813503cd00de0048003090a0f34108800106b6031423d854308522a2a01ac0ef000500c60188035176d00c65db83d917722d64000821104a6000c0b9828900962ec42f78a41006231ba01ac001000617240748390806700cc30e8002806700cc1ec80e5042210f40b78298806700cc1b18bb6806712b41ec8470800f0f64003401b81d22ec415c806300822c040d2859c800f00dc5dc8001042200240018033006a006c26d85db0aea2afc5ac804f11a232c45d889a715aa2b2c2f48007176e12bc30889131112225c5158056803700cc01a800100122b545658039006600d405d80b9016e02cc00d803717720004108800900060d9c0e6857d008a009c07486e101ce21fc157874917620b245ac8a4118de036c255847a808b00cc01a80b3016e02e40e6801b04222c041538bb10f2d00e65db84af0af62d9464486730f7100ce5db80010006152400d83670ad61fac01984e5107a32cc000403580360004001836700722edc01a8045009a0ad415e8b6f08f9013610882b3059a2dbc23e804c808b00d45db803900360844004800306ce03dc02282a8806b2edc01c801b001208440018367004e011415780510916120414a803480a3000c0548bb6809b2f142a985b2808b0ad415e8b6f0c6500e6000803909ca139c41e8bb71966000201cc211016900d601c890f176e00245be801b006e2ee4000821106ce269c07b82a90dc226e455f8b0b012a00d201cc61d0005006e00d800119662eda00dc00916e600dc5dc836700362edc0768002803700040b38bb10dc228ac231817302f220f43c4890f007219cc3e4801a807305cc3c4816711262ec201bc003173a2eda01ac0090002000c01a80e11152312456a80a0806b1e3c00481ed12920a72019c179001e004c24f402f977603740178c290c7500be5dd80dd07662eea016c0d501b2015a012cbb7004a10e4004402b80121b7c4f64025973a000a011cc81001100863d58b0b0155006615c816708ca18c2005c0d1029900265db800b0012000400184b706aa0062005cbb70012000c000835506022ee45ac878916ea00845db8009096e000c00083551776029c3bc816b0016039417982c314621f345d8810d1616233c54983e714a6292452880fb116a29f2005c009000600045db835500162eec1618b4480432eec5dc8bb7001212dc001800106aa029c3bc80e5058628c43e6824504260bcc5d888cf0f122ee45db8009096e000c0008355004232fc3d58b0b005601741cd400980122edc01c400980122edc5ce800280132ee4017802317722d640178bbb0011008e00180010a9e05cc5db857f06aa2eec2548bdb005a135441e8415007a00cc02d837b092d00260008bb7095205cc012800306aa243c0048cbf08da2f7461186e1004619cc4b08c6e805f00940018bb700162ee413d8001006e2d645dd816b005e2dd42048034805f2dd40178c0c806f00940058bb904f62d64253802f006b243c3c4827b1772))) (q (q (ReplayFast.packedGroup 4 0x2c6443489a7001604fc4878bbb003a03a407380eb00022edc00287790006012458588a913a610b200ec001176e00145dd800306b612a41ef400580022eec002801d00462eec00e890f17020004002800306b600243608c310786091420a84230f9a2ee4005821310d621a451882a90042007c0618129147e00940008a9f0ed62afc4e8402593c20d242ca80250002000c3018105184900963c4866912422c2c410401f8832007a011cbb105be008a002c007176e000c0028b9d1771008e004821304061f8a00fc2c905722ec449087a90835001e0038bba802b007c011801510d200644f44015803e008c0128015017e010a00ac01500022eec06e843d161617ea012c01500022eec06e843d161621ac2fd4015803e008c5dd820d041e084c5ba80148047001c5dd401f9772007c5db4015802a0002010c0cd0059007e0178000803b0f5c1e183d916ea2ee4075846708de00ec2358b81107a003c00f802117020f6400f801d007601fc00d40218006002400584230b1627945ac886b01e22bc45c88ac715a22edc094867500da15fc33788910ad2144c5d880491525007e06e8000803b084c122401b94060aea002c005001100665db8019134e00245d0836700362c2c029401b934e00245dd80dd17420d9400d801d06be283448988951702) (ReplayFast.packedGroup 2 0x4c00b820d0035001e5dd800700322ee2003cbb7000203741e84005800e01fa001c007168900065db8003173a001c5dd801d01d60024360890f00022edc0028779015a1e24001835b1772269c53c800b003e2ec404989210f1e07b43b5884f0042314c56387ab104d00860048b73007d007e00380091772)) (q (ReplayFast.packedGroup 1 0x2edc003800500020d8c06e8003001200f2001c00f001a00440058b59000e2dd4001400f800200441b6800f01ae2ee2005c0010426219c00d40098002) (ReplayFast.packedGroup 0 0xbbb002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400600000808000a000000004000000008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400600000808000a000000004000000008000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400600000808000a000000004000000008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 122, 157, 159, 175, 183, 205, 206, 218, 226, 229, 231, 235, 243] 0x808a40400600000808000a000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

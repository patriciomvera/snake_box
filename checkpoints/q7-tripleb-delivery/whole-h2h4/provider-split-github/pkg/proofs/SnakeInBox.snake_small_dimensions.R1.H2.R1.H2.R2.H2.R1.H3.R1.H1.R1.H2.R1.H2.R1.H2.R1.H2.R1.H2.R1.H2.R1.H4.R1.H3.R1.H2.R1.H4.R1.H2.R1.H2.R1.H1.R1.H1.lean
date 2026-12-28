import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d88b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdfdb836e)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc357f23c)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x4f01e)) (.fork (leaf 0x14624c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb255d2b8)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeb5cf252)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3ac7186b)) (.fork (leaf 0xe21b43284d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd259d338)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1422741081d)) (.fork (leaf 0x12e25449883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x106605262)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe619431823) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1288a0)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xca58d240)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x130830)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba56d236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43d86d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c828)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd9dac248)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xba15426845)) (.fork (leaf 0x13e2644b893) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ce12266)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xd619c32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14227c4e89b)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe24e)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc6d8623e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2402803004003004)) (.fork (leaf 0x1922a444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xfe5f525e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda19422825) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb6565234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0xf61cc3585b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21bc35867) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd5da4346)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x109e0c416)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1b432863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c6b8d3)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe7dc8250)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b435865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xce595242)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e27c4788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1035ff3fc)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee19c23827) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbf57723a)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x110a1f)) (.fork (leaf 0x2022043e841) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12d8aa)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1cc2a853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134838)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0x10aa13) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2bc4f88f)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21d439865) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe0dba372)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21a433849) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc4d82302)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x6b056)) (.fork (leaf 0x15224444809) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xfc5f13e0)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1a432845) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd45a1246)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x15a29416825)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x108e0a264)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63897)) (.fork (leaf 0xe619c31843) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac668cb)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe6dc6250)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x121812)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2744680d) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d89d)) (.fork (leaf 0xde19c31827) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbd5732e4)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdbdb035e)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10de14266)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe61ac32863) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1622bc568ab)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d432835) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023846e8a1)) (.fork (leaf 0xe21a432849) (leaf 0x133e604be))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc8589310)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xff5f73ec)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb8569236)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47b8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf0dda256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd7da8248)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ae0e41a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea19431825) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f63cc758e3)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239464869)) (.fork (leaf 0xda1ac3282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x122894)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x16224447889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1318b2)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc157b2f4)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x85)) (.fork (leaf 0x20220430841) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf8dea25a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdedb624c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x110619430)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69893)) (.fork (leaf 0xfe17c2781f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba3344e88d)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe05b9370)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xd219c32829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc3d802fe)) (leaf 0x1171a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x18628c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xfbdf025c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c64859)) (.fork (leaf 0xda1a432825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1ec3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63b47586b)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123816)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7a0d416825)) (.fork (leaf 0x16625c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x107607262)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 18 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c63897)) (.fork (leaf 0xd619c31843) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba354668c5)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe65c5250)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61b435863) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44888d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x101dfc260)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b846))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbc5712e0)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdb5af24a)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10d613266)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 23 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xce19431843) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17a2d4568a5)) (leaf 0x1ba2744d88d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1d21a433849) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc758730c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19623445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfedf63ea)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ca1d432845) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11b806)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x149862))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63ac6586b)) (.fork (leaf 0xe21bc3384f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x124818)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1622b41882d)) (.fork (leaf 0x16a25449815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10a60d418)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ca1b432863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3ac728e3)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x129822)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1b435865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcf597242)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x103e003fe)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc05792f0)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c841) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf7de825a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61ec39863) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12681c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20238440861)) (.fork (leaf 0x13e2744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 23 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021842c821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3544e895)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d439835) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12789e)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11f88e)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x2102202402803004)) (.fork (leaf 0x15226444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xfcdf23e2)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d5254)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f63bc7586b)) (.fork (leaf 0xda1942682d) (leaf 0x141852))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd55a3246)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2644a893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10960b414)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1c61cc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe75c7250)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3b472865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcd593242)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2444788b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x102dfe3fa)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xce18c23827) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11d80a)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2022043f841) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdc5b1360)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10e615266)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 12 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd619431823) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1d432855) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe45c1380)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21a432849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x120890)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744688b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xffdf83ee)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f636c6585b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf1ddc256)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd8daa248)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2744a815) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1338b6)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xca18c22825) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xb155b2b4)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea5cd252)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd159b244)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x105e04262)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11e88c)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x87)) (.fork (leaf 0x14622c41803) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12e82c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdf5b736c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023e440879)) (.fork (leaf 0x1b62744d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x110e1a432)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17a2b44e88d)) (leaf 0x1b62ec4e89b))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe05b924c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xd219c32849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc357f2fc)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5b036)) (.fork (leaf 0x18624c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xfb5ef3dc)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b859)) (.fork (leaf 0xea1b434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb2d5e2ba)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12a824)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b4758cb)) (.fork (leaf 0xe21b43282d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x13625449883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x106e06262)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe61ac33863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc5d8b3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe5dc4250)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x10210418821) (leaf 0xcad8e240)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x15a2744888d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1308b0)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbbd702de)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1021f43683d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c8a8)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde19c2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12581a)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda19426845)) (.fork (leaf 0x1ae2644b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ce12422)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe619c32863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec4f89b)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ea1d439865) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe2dbe37a)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc758723e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x640a813024043084)) (.fork (leaf 0x11e23445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfedf625e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca1b432825) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb6d66234)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12b826)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d638c6586b)) (.fork (leaf 0xe21bc3584f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd65a5348)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10a60d264)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda19431825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc33837) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe7dc838e)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca31452865)) (.fork (leaf 0xe21b43584d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xced96242)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde13c1780f)) (.fork (leaf 0x15e27c4780f) (leaf 0x151872))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x103e00260)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c848))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbfd782ee)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2022043c861) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf75e725a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xf61cc2d853)) (.fork (leaf 0x13e2744d893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1348b8)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69853)) (.fork (leaf 0x1021842f821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2d44e895)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d439865) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12781e)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21a433829) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11f80e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x79072)) (.fork (leaf 0x19224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xfcdf225c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0x1ca1d434865) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd4da2246)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1941a825)) (.fork (leaf 0x16a2644a893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10960b264)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe619c31823) (leaf 0x13783e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63ac6d8cb)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe6dc638a)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121892)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2744680d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c31847) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xbdd742e6)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2022043f879) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1d439853) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdc5b124a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba16c2684b)) (.fork (leaf 0x1422644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10de14426)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd619431843) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x17a2ec568ab)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe45c124e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21a432829) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x120810)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x15a2444688b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xffdf825e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8d6a236)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd85a9248)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1aa2d44e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x133836)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca1d432863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb0d5a2b2)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe9dcc252)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239454869)) (.fork (leaf 0xfa1b43584d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xea1541a815)) (.fork (leaf 0x14224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x105603262)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11e80c)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7)) (.fork (leaf 0x12622c41803) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf95eb25a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61cc29833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1762744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3345688d)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe0dba24c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a433865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc4581300)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x6a054)) (.fork (leaf 0x13224444809) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfbdf03de)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x1ca1b434865) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11a804)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1da1c43684d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xda19416825)) (.fork (leaf 0x16626c49883) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1328b4)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd619c31823) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3946a8c5)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14c691520))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xe65c5388)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcbd9031e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19222424809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd260)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1a433847) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbcd722e2)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc2f83f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdbdb024a)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde19c27847)) (.fork (leaf 0x1ae27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xce19431823) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da394568a5)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf21d432855) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe35bf37c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d21a433829) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc7d8830e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1962ac45883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xff5f725e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ca19422825) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb7d68236)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf05d9256)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124898)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2744c895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e264)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea19431845) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3cc728e3)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1298a2)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a4728c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x140850))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xba1540e815)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x131832)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5)) (.fork (leaf 0x20220438841) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf85e925a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1e61ec39853) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12689c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110619268)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be35c4f897)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xea1cc32855) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe25bd24e)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21a433849) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc658523e)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x19226444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12f82e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb5d64234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d53a8)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1da1b43284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4246)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2744a893) (leaf 0x154878))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x109e0c264)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219431845) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe75c738c)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da39462865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xcdd94242)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xda1341680d)) (.fork (leaf 0x15e27c4888f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1035ff260)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde19c23827) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11d88a)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x2022043e879) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12d82a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb224a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba16c2a853)) (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10e615428)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe619431843) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac578ab)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e638c698b3)) (.fork (leaf 0xfa1d432835) (leaf 0x1458da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x128820)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc9d8c240)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x19a2744688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1005f93f0)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x104a07) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf25dd256)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd95ab248)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a815) (leaf 0x185703604))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10c611266)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 22 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ca19431845) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xb1d5c2b6)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xeadce252)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac718cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13e25c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x152874))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x105e04406)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21a433865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x4e01c)) (.fork (leaf 0x18622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea15429815) (leaf 0xfadee25c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdfdb824c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11161b268)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x38458a8b0a81c302e45808ae3017702a457340b9815201a457640a981c208fc12080b9017608ec0544241819e2af211fc22d159508ee4c08a8d0b662a2a11ccc39000e30ea11bcc73000a31d211acc8105d2320a119c9811a7a06ac69f42319b2a133c6cb40e39bc2028c6f140cb9bd200246f540b380d22bc4065822d01662b3a034c0e30462033c0344231845a2b32117c98518ce0b2463242038406260a116cac5019a2b1a115c07d00e108a62d186c4844f257447988d8844b17d42ce859884470d6c1aa808e83ff260c09681fe843f236450f88e080d72604323806b00b719440484055862e008c231845b00b60154047421d8c6a25fa10dc9bb03d5085e108811b03d9083628d821503d108262418485011d08163f587ef012101ae4c0864700d6190a100c135062105b64c4883502da20aa0ffc211041507f6109808e83f723d447b82bd061d07e604280be83ef23b43dc88d883eb079c4da81ea83e304740b741e18f6e02220efc5f910c506460c8898683b72124422809083b31ee445388d883af148c1cc41d5974e2ef20e9cbf1042e2fca0e7c7e9039d027e6d4809f1b5505de3af877302ee07464ee825682db01b40b641cf8caa226a0e2c3cf13de0f2a0dcc69911b9033606689808367336c67741b19a9202746a541af9b9606ba0c7c18f1ba906be0c78dd2835722544c4416b882605aa0d3c1a70c9106a612c89db04a9069e504864a834b1a8c4b488de833f17cc2e4419d8a2a140a0b5c98b0a6605aa0cdc8dd1472236a0ccc6bf032b1bdc37d8996832735ec2438d7c832336fc2928dc0831f373c0508dd0831b20240694187830e26020c5c7210e3e02220c1c809030506264b28974830f190c508864482f705ec4bf4183900e02220bdc62f142218b20bbc77302ad05d635e8a190d7505c64a98955132d05be22f89e508c105ae4c581bb02d505b603f809082d71444282416992de1eec46d4167814214fa039c82b00e620c20b2c0970e3619dc337415f812e19dc34f866e82af06d412e414d92be24ec4818972828f1d943b58996828b25141cc41438c6625fa0a0c889111e265a09fc983041a2734104413d826e04ee1b0835d010d04e64bf83f100f602fa09bc2e501b104d619d8341011d04ae6f88e0081ab0354629412981aa3142093c0d5189d044606a8c4c821b035462540a7814e2db2085c0a716d504260538b68820b029c5b340f7814e2d9205bc0b716bd03d605b8b5c81e702dc5ad40f1816e2d62077c0b716ad02f605e8b4081db02f459f40eb817a2cf2074c0bd1675039e05e8b3881cb002c59840cb81962b7a071c0cb15b903860658ada81bf032c56c406980d22afa05cc0b9155d037605c8aac817702ec55040af81762a7a054ca91015202bc54140db815229fa06cc3df0799035e37a867b0d85035662380011891034e45388a90111008e1878023062d03463618a030d81033e55b8ab90117022c4c340cd8bd2262205ecb35012e2cda05bcb5316aa02d609a898281632d0c4e48b4481572dbc34d8b70814f2d8404d8b62814b2c8458f8af513822bda005c00b16362c2a005c0cd019e032c57080b315a602f456180b9156a02dc05380ab016202d4052800b1bfe37f4522400b8016294a052c0a514c102d605a8a6a816302c453c40ab81562a22053c0a7153102de05b8aa6819f2b8c57940cd819602cc0348b0716122bd457b8ae315de2b7c5688abf156e26e455c40a9815229b40498a6e815302a453840cb95aa026456b40b380d202f456040698196033405980af01522a4c54a8a8d15022a0c53e8a7100d229ba066c0bb1545032e05c8ab0817b02f405d80b7154902f605c8ab281772a6c0018a9c81732aa404a8aaa816f029c0598a96814f02ac0538a86815702c40558a76816302d40588a68816b02d405b8dfd1bf6290a05bc00b14a102d60528a5e8167029c0578a84814f02ac0538a74815702c40558a66816302c40598dfb1bf22902059c00b149d02c60528a5c815f029c0548a72814f02ac0538a64815702ac0578df91bee28fa057c00b149902ae0528a5a8153029c53180a9015637d46f98a3a8157002c52440a9814a295a053c0a7015237dc6fa8a3c8153002c52540a794b202964bd8a54801725dc52340098012280400540a3801227fc00540a1801227f4005409f801227ec005409d801227d400540078012277c0054005800a269c003409b800a26940034099800a268c0034003800a268400340018002267c00140978002267400140958002266c001409380022664001409192fa25e44c9408f92f625dc4c8408992f225f44c7408792ee25ec4c6407f8f66001a03cc7b1000d01d63d7800680e71eb4003406f8f56001a036c5ed000d01ae2f5800680d3164c0014067800e162c0024065800e16240024063801215cc0054061801215bc005405f801215ac005405d881a002202dc2d70009016614f800880af0514002405582820012029c109000101460558004809f02a4002404b814e0012024c0a5000901160508004807f027c0024029813a0012013c09b0009009604c80048047017c0024021804e000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801b000d00560028019000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbfa1b6c75906cf1a543a843658b3e02c21adc6ab0d4e02221acc28904bd0d5e2d080b086ab105c20a808686a722ac216898a84ef0c444f183148047240401141f992fe09dc0fc43518242133415e824113ee11621a7c03306090d3604282d4860b0af4266830e85ff0a24136814b04bd053645188a50111028e43980a30ed60532063c97f018e26dc06040c38102030a088cd591a6a044217ecd0f1a410bee6718cfe85f3338c67c42f7997a334a17ac0dd194d0b866498ca6846b324c656410d821a08d216ccbf7181508ee5fb8c1081ef03dc5f0423997962f8211bcbcb17cd03be0778bbc815702ac5cc423197022e62117c0ab172508b65c08b92845303c417f8d2281e3039417e8d1081cb039417d8cfa81cb039417c8ce481cb039417b8cd481cb039411c8cbe81cb037411b8ca881bb08a406e80f101ca3172114c22f192903760e780dd05ea308a0e7c19f05c230320cfc19105b22fe20c8c0f704762f8a07bc0f704622f3207bc0ef045a2efa077c0e701ee2ea2073c0ab01de2e52055c0e701562e0a04ac87d013a073a038c09500f60724038412b9012173c04a871d0bce067a054c0a90609033e0548b11019e08a459340e78152039c0958b12813f027c0c84301860206421a5cd771b0d0d1e6bc8d84868b35dc6c243399abe35b219bcd5f1ad50cd669681288667341468e43319a0e346a197cd051a350cb666d8cf0865332cc6644327996a332a192c109193d035660b80d48647306406a431d97da300a185cbef18090c265e28bd68017002c5da430780162eca182cb1101cd02a618280a915d10c165728afc81973764065410b9bae032a07acdd91bb903b66eb8ddc817302e45ce40db81722e6a005c0b900162e7a05dc0db170902e618280ed021603d405d80b9169d0c1606d8b888607036c5c340cb9bb6032a0c7cdcd031d06466dd8190850736dc141409f9b26027a180cd91013d08966c782248467363411241299a7604a2093cd39024d06c669b81b10466350a0d8c1b11a9d0bfe68682fd99ee0bee67082f999a20bde65d8239994a08de1178c908213318c084410598c20412079cc5f01e508d662d80f0845f039411a823718b208bc6344237846e31da11ac2351909035661480d481d3309c07440df984a037a086cc2101b9039617a810d0472307c0728c2e847308e461e42f598120b865fa82d997be08ee5e48231977608b65d280f7972203be0558b7e81cf2c9406740ab845202ac07b80ef168e2c8c07340ab81562dca114cb0f02572b9457c40af94fa02ba071ca7b015d032e09580cb01c6379a065c0cb1bdd04ae095822901c63792114c0cb1bd9027e04f8da70462367204fc09f1b6108961128da50462366a112c09f1b5d04a609482331a8d04a60d88d52824f049c1198d44824f06c46a84111822208cc6a0411183623532084c109022208bc6384111846e31fa084c235191904160828109045e31ba084c23718f9041611a8c8a81e703cc082822f18d9041611b8c7a81e708d464440f181e203cc1178c6a81e708dc63c40f1846a321a06ac0d501e2039461b40f184723112074c12901d2039461a40e98472310a06fc12701be039461940df8472310206ec11101ba039461840dd847230fa06dc0db021202ec5a580f281b702ac5bb40cf819e041407880e91691033e0558b74815f037c11680cf01ba02bc06d823a843716a401e897e835734cc1f48d30822f06ac4c0410f812e105c08b810e842f1be4114411b8422046c10d821683e3024c1124189890a07c2097c09702b204bc0874009801206220abc26702ad01ce0398988815b026405642d7800e1e1a16ac399130d0006000878e85a7028c2b240c3818625fa168c83313110b3e41a8988855b000415642cd800616fa165c097021d0b061cb898685670e6c4c342af873a261a155c09500e1031e063897e817f02fc4bf40c1818225fa062c0c512fd00ae049802a800b001416c414981360522154c0970cdd081e10389828417082c4c142a7865e2612152c0a312e50a8e41589888543249c4c5429f9256262a14ec92313150a6e496898a853324a44c54297924a262a14ac4ff13150a4e3248980852302542e4428f8c9a2602145c647130103ae004856881c31a6447a86c0817703ac0708b29165602945858b1115f62b8c05d40e181c20a2c14780e115c602ec57e8ae501be08b406780dd015e08ec06d8a7b135a29f2147c0e115ee2bec57180ba85172bd457d8ae30175076e68481db1a150a1e5d086fd17450a1646f8a2911ad08ee11d8a8e832306446e242838322370a070c0e1162d033e0678aba845b08b4564427f85ba2612115c1bf045509ee6cf84e51b4109d60f489cb03d909ae27084d51329093e65b8343197108ae04a8361045509364c488911301039661680e51855092e6008bdd17c9092618b89ab0625091649d8935132d090e2ea85cf130e25fc1f180be84830af4291845a847f1a7c352808881cb0a3c4c140bd82aa095a05bc3a9130d02ce19989848163024c2cc40a78d5e1aa40444069996e0d3c65c400b816208fc05380b701722d4405e800b15c601a457580e5014a2bfa005c0e5014a02cc5818b1900162cca11fc0ab16f502c65c68b8b047e02c45be423f81722d3407a810b01db02ac5bc40b981da08fc0708b19017202cc582423f965e) (ReplayFast.packedGroup 6 0xa72248c1b504b90abe08e848508b1012616a8049055d043e098810e83630b0c0d8827b057e02bc0788d2681bf0b0c06f410985860422086c2c3021903a616180e886470b0c19140d58586035217ac2c305e9123e510829a891b24c41da448b8bf221d4431448986aa08240b7425585120952243c11f090a11820f2c52303c911fe24a8497011d0d260e98bfa80d332dc65c8069069111de3628a070d8511ce4b5836d8e320db20f5c21103d511c637a86c0842b0854107899488171c6c38e8088840b32dc1028cb88587307413e8c1a8173102c05c82ad172d02e605c8bae855b2e845d189d7171d05360a682a880b3079402c81e6843b06dc213840683c727640f140ad85860ab2022c6050c120222012c08f03fa020c022821d004a02b2236c8e1143a235a12cc26d03a3074412c4359836a0d62234c5f70ea1119e37a867d0d8510f6405898887cb0f944ca425784ce095a0f6c1eb137607b211fc8ef047d0c2e1858bdd17d10ce6302860901a504be08c812e866f1eec21e412982520ce2079c129066d037e06f80f281b7036c5d7440b81722ec219cc40b067108a62058d688213044415f80af04f608a2082c105057e04246504465820a3272206c105193506c60d8840c824f34ac09344058a72260a1f7c4e5130909f613e877312fd0ec62fb840485d70bac1ae83b0869b261c291834c8013241c00442b38a4e0aca1abc69706ad0f261e4898a80d7019403543a9882a0ec217fc55505fd0bb617683a886cb1efc1b241f18b6207c20b3c3ef02cd08c618182308187030c4bf41038206262a22fc7bb08aa10f222dc71d0e36115e3e187c10111115626484c1132910962128427010d0ea621283a888a734a40934269809a00aa130c26904c22652228c3550762021a227c5a704360c3a226c59d08310d962d883648893040c4c5439f83960e7a222c26703d106ae0d58336875f0ebc4c34025804a00a40f444439a2611062068d2503610876024805103d10116022804b03d1050e4bf8143140608721cec6f9073910f63e28317078a26121d7cd09075e342a07ec01b003203f44bf83d513010bf617e811083c31ef40f04439890a04b41c84101829e054c04340fb854203ec080820887a3169c1e841ef8a4602140f740098f0200220fec21103f910de1af85150a0d10ce4008805011110c6018830e841b06d410641a7834e2602189c02b010d07c634b81f086230c4c4f08310885f12dc100442d8816359a215c3bb02620e42159c98707e20214159420185be0802214c11903c9108601e8174883f0f8c1b182d0818302fc02280c086e712c41b9405b8c9e016a0a2c2bd0289107615e84b7061d106e15b8316883319fc47786bc86db1dec1b642c985922612207c0a516150f0e288839e866b04ec1c4432590fa221c4cb41ab83560cd2088c3c3035604420d8c1ab03610c0e13d8302821b0afc08640dd84f60afc05780dd195903ce15f80f2820b0afc0824309857e0c9206dc27b01b502ee13d80ba815702bc13d80aa817309ec05c42f5815e09ec15f82f481ef09ec05780f6832309ec057819081cb02bc15f827b01c908be057827b045d073e13d80af039d067e057827b033e302a077c27b015e03ba073c27b015e039a052c27b015e0292180c00b0611038e0718300813f038c04f422581c60892119c0e304650ce61e18338866f0f0c19b41278356049a094c1ab1a5e04a2206c3c31ab5102e1e18d5c8813221c152440782620b2a202c75b07f5100e0ac815b010d10060478209057211721b2c5f50d5e0d921ffc16102c6021a1fbc1d317fd01ae4c080670b5e01aa10bc2170b461be41fb43fb8ef61ab43a843f7942e1afa1fac97f07ce0fce01880be87db00c413b43eb868200dc18a42e385c60b9c04343e9930e021429182c087ab2c8432b8b1e826f156409b43d18ed21af21e5c0af04f6039c14381d4879322744b3829a878b0cf419f8994878325fc01d83f103f1073638c8983039a0a2412e4307849e3302005c27b060e0f145c781a10782002a1e2c0db001506860d08b7c878735541a98d5684f72d0c0918b4481c709ec4c240af815e086c07143c1817602e21dfc155077b136c25743578c1616c41ab404392fe09b401780be805b010c016802a877722ec45c80908773022405380b18c1616c405843838c0e182c04442cf8df201e634c838280df01e403782ce876f00bc015407f80ea01fa1dac6530caa265a020c02d008200aa1d9c8ff0cfe05d21d8c2b507530b1c15643a3806600aa1a4c349011d0e7e2998506873b1bd4048439b9ae235fa0b3c4c90151033e150851702cd02a628e82d2814b02a405280ce873300f42d380be872f33041cacc97195506865d081a117450e4e29c853302050e4623b89e708f50e061c086c0871f23d446c427384e609b447a80d685e30bc41758086871b071c0e48086837f06f40df808686fb337c67342bf98aa0afc62b42a189020df2036c2cf00da0a8a081c29914720a8207ecb21163e03f4081808e85530aa4044438b9a02345a1c4c3e307990e1647488f3132d08fe11f88d8870703841c0ca150d7d02de05b808e86fb11fc4ca42d187a227b41e6407f80fe0b42145c28f141e0a2a149c9810c9e179414943778a2a0a521bac5e705210dce26984ae86df098c140825a86cf1d7c1b342ff8396))) (q (ReplayFast.packedGroup 6 0x10de17285248847108c21b429f8a4e13b414f448784ce06fc12e44418882067c68a42bb811e082415d446d92d2034c1c7441d85ca1072020c041010d0a462e585e105210f0e24389e30a6909a61f784db08d9069e4c085f91122069a105c2df0955036e06d8ba1017202ec5be89d5174506ee0dd83c281df03bc1054011802209a2100c0ef04010ec638c83b086cf17dc1b340bf817e25fa0cec19d131515864c5829f14660a5a204c93b081102de05b8d0885330f7c1a74245848a0a620cdc8f50d32066a2afc89d0a95049e0938d1519be0be22adc8fd126e0a92037c06f0121155e04d81da891b24dc246454587de237a152c771054913464c382bd03ad11f613e875f04b50256420888d01290ec64b483b088a3034c049845088f311f44e684788553156415443d987c20f6415042bb8576118a0f1c1210a46078c26840b79a160ebc05b40ff930e0af41a640fb81f603fc07c820888331da420c42d58a8a0b4a112c4110ab20bbc112407b930e0f8c03d82d487eb0fd404345518ebe1a5410b402391fe008a251c4b7094507a604181e8871f1a8c1c7454d836a099408d454b91da087a279cb8f16fa0a1c27945479a1634243b2876b0a87210c4238996815f02bc66f45398a72023a100c20b01bd015625f8015002e0802024c04900a915064bf83f1018109a620182688a7f0ba43dd81c48417103c1818b9709ee082a288c8ef11b10a564c5851108260a5220ec3df0839077e43a880303bd132e1c682548153132c054453d8a92153c4ca453b897e0efa112c4b9077d068e0d182248a730824162847c8a6b047c242845c83c3078424543678ef60d9a298c5a70d7d14be0d9832e8a570cfc12445299642197458f44698ebe11a2292c15d0ab212ba1cdc2190789068e6b78193073505260d181488547179c151451f84620a1c27b451d85920a8a0fac211023e07d228ccbfb01d113a620784e889fb331416544e9846213da102c0690132081207ac9851946093c27e40cb81ea032a273c7bb12da236a033c06500cd1246689812686b70a2424842a982aa096213dc465195d054668a8126822b0d6c154410b82a20452076c0ed0215067613d89f9033911fe052822c865b331420a419f99e60be20cec35f033902fe01d83e7017d06465e38191095211fc0cf43238b5e1bb2097c417037a04ba082c3230209035606a810486130c8c184418f81aa0c2207ac18f01e903b60c780ec85970b2c1964473859633b220ac2cb19d5036e06d84e8817302e427440e9982a03a21dccbad09cd0d2622b83b885d7183423942d9882a0baa105c3491305043616c810c84070d7c1f182d0833f067c0864029840600a4105451597f608ea1a4cbdd0691144e0fe81e880d733cc67e40679302019c035449184ca1242286c3e302760b42285c7e50fb2066a0eac1d5046d0b6607b81d305b1077e4b387bb1122077a284c5e7034d10264ae88f10ede1022283c1350631141617183a288c7118c4e3845c8a0700ec26683e705c60c6227fc4ff021914061148d7289ff131c16c42e1991e2614651824f05c113f665584ea820f2c840838b1e89f7133c0cd40ff81fe03ea053c0d3014e0a1227ccc1301d113de5d584e689eb053c087441b8676106a275ccc109d513ce11681d489e30cec00241e983ce27140f444ef83aa2f42263c1d5047112ee64c8caa87cb33042758ce6843b087427540df981e037a1ddc1d517a22f921cbc2dd07ca0f1418a42bf857e13aa1bbc317135e0c520e7c1cf02190db66bd83bb1af90bde37a867d0d8100ae018802a85eb0bd412782f685c30b8417b436392d20db2183c69911de119a161c6f50cf61b12147cb8f051d0afe6518985191e093c1cb428f845e0a3a14dc28104bd0a3e14381d4843b328c4c28c9919560c1a08ac11504390a0e29c8533053501ae02d806b0b5e283c147427b93160d7c1bb41b191a6235414b41af85ea0bda088c283035d04261b184bb15c606c2078c36315c612ec08440af86c62b8c25d82c302220afc057827b01e234821e5c4bb15c60f2a17bc36305ed037625d8ae305860372196c363065906ce1b181b281572b8c05542f595c612ec17a40f795c612ec07b419195c612ec0c840e586c612ec57182c301c908be571822e839f2b8c25d81ce833f2b8c25d819e81df2b8c25d80ee81cf2b8c07340a595c602920eac4bb03a90c0625d8300801712ec0058bc517b1063e263818e835f131c0d744eb86c6335a274c4bb1785139e25d8bc085970d8c66c4125824a0b2a272c96d0c061d4223fc1d317b50eee23f80990775137e0038994847708ec06f44d9899e2362186c9e90619079608c81e489af169404844d3899a0c32268c12103c9131e6e384051b910d8e666898706c6333a125cbeb0495131647a81a4898717dc4c044bb976e070c5dc43f793062f745f483f689670f9c1e644b180720d04188420180720802256c42d1ae512ae10d830e88630fc421844a187e21282254c2d9021910be0478037085d128e15e8316894300dc18c449f829609b40e6449d96422c7c32f865d132d10ce04484330001126e571898116160f54073440f95c6103a1a4cbd117ca0d2224cc40d195d125e3dc87bf01110d5e3de8356892b237c51588dc87bb0fe41ee83ce87cb0f6c1f24223996e088c65c449381be2fec607448f891e) (q (ReplayFast.packedGroup 6 0x1a8c46c422f971e0c4c11782ac88bb260c5ee81d309fd10ce127832c88632f9420fc1d309250b3e2d282ce882b0af418c42a9992e0aa21a6c34d130d02b6043813b0159103e1278984881b0f2c15d43d3811e04d401b42e7890a0b9a01bc3e7006d0b9e096847484830af417384308427021c1aa8119048107a610981e885070a0c21c42d585aa0f2e6518caa854f02cc4f682a68773125c23642d786760b5a12fc15504ca097a1acc16300590ab614384ee846308c427b83b9055a08b213bc40304ce0d6201bc03704ed0e06042838081bf075424980df070f074c1c3434d87c60d321dec98116160f5411743b39116219c431435b82960d6a1d4c2a507ed0b4e3b482d2872708b4263438797b6131a193c46113c6117218ec98317ba074c5f28518814b029427b83b9055a11fa189c521053d0c065be828709d100d6180803486070a8c152830b07ee15c2055c52101550b5666384148597331c23942bb998e0b2a159c465064d0abe2328cb08557103419342a9881a32c2074cbfd01d1037e5fe80de81b7036c5ea400b81b6002a05cc0b917a50a9605c8bd4854702e40054237879608da14bc3cb17a108c62078230851f103c18140a5814a08c207bc433011103be07780f683771a74234410f8202043a0dcc607051d06de0db83b2831b200c15d4189896e06e20a2c413037504de247898a820723cc4b18877054903864c488910545013e29383928023260c0278011031e323c2b98b0b014a26042b782eb0ae9013e008818f191e15cc2ac856e806b0c2c0c640119616029401a80110aaa26141018986806b0c0c05c871905aa301c06a84f90ad2147c14f849f16f9004600889811312013c4c382a9006a0d8a027c573130a063c6478981099a23d4070810300761a6416e83e7130e0d841ae82bd02020c6409b82dd00760f9c2668987057a0c64136855d0312107c15781350102013c064413784b20f3c4b48363064207640a280448023261c58580a5060602e45be851f0556063c6478573130204dc58580a5060602e45be851f0556063c6478573130a0b744c0836106ba0a5c1598c0701aa13e418e84f3051200442018486826f04dc1598c0701aa15a427c42b391ea1d644b48363071e18143ec8175092d0a5e16e855908220ef20a2c0970625013e02782c0820700ec16e83e705a226242ae82970312261c2938145056602041c384cd055e141a070c8f50d320b741f3843d05a20f4c4c485590aaa157440488071466236414289870fb21efc24b840b0206025c33b815f07520af403d86cd010e03840a983b70642140a2bac5750ac709b42b14575980e0c0c05c8b7d0a3e0aac06a84f9063a13cc144815d02ad15ce4c08339180e15cc58580a5060602e416a80d509f215a414f814b06b515ce58580a5060602e44c08b7d0a3e0aac19c8c0701aa15a427c433986720d8a2b8c4f901a906360c680d48adf1a642b6c8f50ad7259c3dd88d88ad32f541fb4521814a0c0a1e0c987027603fa18ecbd517a2092a0c7c18f081e147c05d80b905560c245ea83f685ff020406442d7857209220c7c40f060602e4005818f053e2f5418583f706110b565ee89830016074c18e42ab80162f54185418f9306103c0c782ab060602e44c081d300160b545be83b10782261a16acbc717a60c2c1848bff17ba2fa2155c98b13060bfc5be418f881e0c0c05c800b16fa301c0c7898306162f5414f814b06b507f622b88e283932c8432f8b1e811b1d9416b407780ee02341b081c9055503ae29b80ea83df047c0fe81ee81b3004c006813b01b103fe4c383f101fd075e4c3807d03ad09e6290827907c20b521f9c97f010a0fc413383f28a1314244c0410f871a043c04344698e3e1dec234425b84fa1d6412d456791de03422b2cca3130a093c19442cd8b5e0b32058c6af0f8602c22b1c15503a10a7e5c782870aa506361fb84f88207149c14f818d02050ef61ff83bc8523100c12a428f901e0a4211cc28f0471155e3ab8763132d135e2ab80b68907135c68442c5858a120c23c4327864e328c657422d881e08b22a9cb9709ed07d629181f48a970a0414689948a630b7c1de44338f461e4421944df91ea14c226cc7790f02265a0e7c7bb0a9505d633b817482372f1c0e981ce80ab046c25f80550836023a1d2cd091a160e9426f85428547201415144a586a6129426c4535826a0b14059439986760e62299c4970abd125648288e5092901a64c28ca300d20ca211dc67f0d8d03de07b81d304750a2e14589808a4b0adc1bb44ed8312262a26bc5431a15130e19d8341004907ae08f81ea89571a8c2344423926a254c22443d191fe19fc1e84385870a24140d243bd896e0ef21bac4cf096e237a0c1c8a901a6060c1ba441f8a4e143c2b0440787e200ec1824125930e145c1d582c08227044c09243b38232101a1ccc2b706290486091812102e90e061f1839885a7169c1d940bf89ae02fa15dc41f130d0046018801083f309c416941b9899e06e20e5c15304b1062644e82ba817f1a641ce83808007076c00180b6806b260c21184b9082207e44bf826d0396262c4c480350e9a1d3c05f81cb13160ce44c040bf8ac2149c49f8189010202fa211c1f912fe09b404281e283f317dc4c041cb8aa6260c0e58533084500d6261897f006a0f8c0fc42bb927e15820c4c1890575) (ReplayFast.packedGroup 6 0x6d409f404d930a0b7415e852309c608244c18289026606d40568355009a05bc08f81ff08b214dc296846b0992052415340ad930a0b7415e852309c60f0c200808f02de046402680ac82df261429a808e8243347c22140e782960b7402683a281bf2f1c5be8231179e039c5e3828701bd03a6448880303c101665e381d501d1007e00f80590aaa262a02cc01f0ab236242aa855d00b2323c1478bc7014202e425e83f7061226141278ca306522f3c5c78d61130e337c0d981211a3e33cc0c9835116fa0a1c11681d501d212641968d6f0546339c15f898317ba074c11a8514824301644c382bd07be075c647828f178e028405c84bd07ee0c244c2824f19460ca466f81b30a46007c2ac8d890aaa157416e897f13022f3c5c783c71ade0d445be8287045a07540748499065a0484603824704a2094c0dd836713061c840f581b708ae130c22882ad062d04864c3835116fa08b40c98cdf1ac22f1c06f82bf19ce33cc1858cfd066603cc1a280e30196033c1198d81095a054417c845d05c102ae32886f90599028605c811080fb12dc16f82b906760c5a01cc341007101664c383511312007c02c8ca3051e2f1c05c84bd07ee25fc4c0807d070e301c27c8cdf179e260c1438b8f16fa08b42438369006a15940d9855d1ade15546c481931ac2077c68f834719ce117410e407d8aaa262a02cc559003f26140558987003e261c0ce80ab130a136c4c3841104ea0bbc47a822505b225fc2d389810a461a641098983036a068c0e28177022e0fe41fe898909be048400486fb0142058c25383ff027605bc03e82d100b20f620cec98b03820672050c121036a148c4bf8373095e12d410a81e703da022c050826084eb261c4bf898104ea077c4c4427593160d7c14a401f857a007c0f9c3df03ad05ee64c82af081a03d413a4177836a148c0bb847d07fe01f411581f303cd0286050832502f509d61658274803f0b6420e82f3096e007a13ac49306f908e61fc83ce83cf079c13a827d024102ae4c180ab02d705ac4c542138d321d9c37b84de803f007c10940ab978e12f45e78bdd17ca260c0e980ab0a2a046a11acb8f0725046e57a823912fd02ae055898309a2261a055c98912fe02ac08d81df1301046e4c28bc7097a2f3c14780b907ee0c7408881050566328c13d83b90236301c1438d891ac22e3c68f83bd08ba326410e82cb19be339c0c98d6f092500e601c84148157046c6038287178e12f45e7828f01720fdc18e8111020a0acc4c28b8f191e093c64b82af0772261c66f846106a22df4116845d046a13ac673819319be362417082fb066602aa08dc97f02360e1c4c0411b978e2bd425e8bcf051e02e41fb831d19be323c2308111020a0acc0d9898312fe139c5c78b7d03260a1c5ee8d8919e60afc6738cfd066602ac170811a89cf0d444c344c784fa07b21decaf5077a25fa1a8c52306a112ae35688e7120a139a1dcc24f09f90e1e3bd896909561c840dd83650771046e4c08b0b07aa046a11cc98116160f5411c40e98a320e1c074439396fa0a1c1c9434b913a134a0d4c55902c606a20d1c161036d027e6b28d6f069635c46c1809f0196068c0674467850e131a114c4430a02064c232402383b6135c0118466834308a40d044dd93060a1c24344d391de1a6446f40bd84ca02f2055cd6119be35bc05544d186be05120ebc98706c2075a055ccf30155124e679830b19fa0ccc24944bd851e0a7a250c0db07ed0e6e6c4838b08a60e6a23dc12b06ca034a1cdcd6f1ac2064c23d40eb87fa153c0754149878a0e6c0a4449f8682128224bc89d0a21116e6c4846484ef116c4c5415980ee023a0abc27702b2260c144815680132554004407380e602fa22dc967100604da1e0c89d09da116c288415b99ce103c275415982b2056c1e043a7819e032a1d0cd89046508fe22b823e848b13c41d083a7132904964c382bd07e204920b8c17104890d1e67982a28343038c1a340ab86160be4079815108f5029605281a1015511961a5846485470c2c67e81ab05460d1422980e3095a0d1e0658d81068d124e0d5845308f70d14256846581c6360407683478466033a084c0e51a2a0422114c229068d10b621683468667340c68c430b9a020cca151cd011a310446151830a8017002c18540e39b66038a04fcdb3013d033e6d9811080bf017c06741ef802e07ba1e5c00d0a090d66009833485e71044298429785e60d6211bc297046d09e625e827883731c740dc41b7882e06da1b4c46513090a5e118829684ef260413b898b0762261c1f98368864f124c23d42e384ce0e02056c2e30159013e23d804f064d0dae20884dd07950da609783c084ef155424b836906d609dc4c14497828a260a14ac1c1052902ae05584f6866306cc1984415899a1052249c4050a3a11e2092c135078a0204092443787be14921e5c4b7086d07760ee84d087370e6c09a41f7913e07da165c3cb05950e7e2aa839e80830bc40204223802a005c111447593161c6423a448f96160432203c03b07e20af420389e909a5104e36e86e911bd0e7e209839e890f075420f447592d213b2239c51708b110c65ee8431130500de16e8341006d11b6277831c873f0d7c287839e88d313ac165446584f610ca1d6cd09075a342a230cc9705a903de07b8090886313bc21842d5855e0b52156c4b7099e)))) (q (q (ReplayFast.packedGroup 6 0xc1c10b8c8f0436076c64b8461065e0e2c2298129083a36241148cfd01ea339a01cc0031316259c4c389830aba003e16e80d907be05dc007815300660f2c0e28321082900d645488a70256115c095812e804713341ef82dd05b2106c01c8159069e043a001c0471b1226140018cf31a3e337c1278ca315ea2c2c4bf898107aa029414782a5180e008c5e38035065206cc1fb84f91316007c44e89891ade0a1c2698905120e016c14380471b12260c4c28987000633cc68f8cdf049e328c57a8b0b12fe26041ea80a5051e0a946038023178e00d419481b307ee13e45e782dd07be35bc2a6835b171e0ef40d08369015a1174028405b96fa037c24d8369015a117410e8ce700d633f40e780b308860b846848d0b0346084c2a14051843a339c0358cfd039e110c01c80b6808f26144c38003008e045c026404799be328c6038af5051e2c2c4bf898107aa02941528023178e0fdc27c8983130e261402480bd01be0da45be849b050e262400f800308ba0874673806b049e00d419481b3015a347c229812917ba23bc34c81d319e635bc4c58009008e2e3c17a80b305f2140404f80af05fa323c6848d0b0b4e068c10988471092211442182f7032a024402d80510599000e66f8985049e328c57a8b0b12fe26041ea80a5051e0a946038023178e00d419481b307ee13e44c5801f113a2f3c4c48d6f03be323c24c832d015a260c0e980031b1202245c783bd03420afc673806b17ba046c055802304ca261c4c2801f130615344bf8981131626240ef889d000606d444880090bf2200c16e83df0d32144424a87c110a2025c4bf898b003e156c4c085f912a60ed40a1808b03c5025e1e48527091a07a42618509034e0ddc21b823f019a0ac404780970456029c04340ab89522df4170828705f603940a8812919e604240d44089930222441ad869911de134c28884130dae1b9c2b381870cf2179c22b40038046261400f898303a606d466f824f19462bd4585897f13020f54052828f054a301c5e38035065206cc4c383f709f2262c4c481df191e126419680ad179e35bc67980030ab206d40ae825480072e3c1de81a1057e339c0358cfd017a2df4143869903220b8417c815102522f740848501013e03c46848d0b109221141ce8567024619f400181db0422131c10b4049856206da011c98b130225fc4c4812b1946261457a828f16160f5405282a50222337c4c38c071ade0af414380e7171e08bc12584f9020a15940d989830046260c4c3898b057a261416e898107be26244bf804919be2bd41478b0b12fe26041ea80a5054a039c117824b0222301c27c81050aca06cc4c38ca3171e0ef40ea8369015a262c15e8989130a0b741ef8d6f0112262c276871b11de227449f869912fe1da4095880303be22442fc845704ee040c0048863043e254c43484bf041603a2044cd1f19e604cc6c4808906ee0afc1a0834319ce01ac67e81cf0886133426b844f0155012616c8039099a0894044837705320c1419e833f071a043c0b9817d02fe01dc12e81d104120a0422c85170a79008e5be820106d202b40248af5050e2df41008699130e262c15e897f0ed2261416e83df19be26246b7889d09da0b4c2268419042e102c15f821b00462f746738315021a01ac1a082e106da0bec2488129083a3624288819f0f820482024cd61032601246c48089057e339c03580f3068a038c5ee80cb021a033c170811f046501264c382d905ba0f7c4bf8559096e1044179844f02c2058c1ff813b00ee036440181df0162128c02480d3026a149c141413385ba15640b840e9832a08ea073c985049e328c57a8b0b12fe26041ea80a5130e0f7c66f8c07131235bc4c5828f13060a2409983a9060613e419481b301ce1a644c582bd12fe262416e83df113a13b433f815b13161c6c271897f131204ac16e83df029607340bc817f0302065c18c830f06420674074804c82b710642b3844f0dae0dd2073cd6103260dac16c8d890112323c0738b7d093607540ad8d1f007e06d4148840304ba0f1c0ee40898d3223d41b281d908160222073c28905ba0f7c0a580e7060a0e340bf825c814b029425e41d785be14ea0eac287086102f60da80bc83432f1c26e411f9b020bec08f84ac822b064c0d040a7820200b2044c8f50d3207643b4812b08f6022408a80a682e312e420883be829322740a441198f76180c43a898b08121c643ad89691006218c447888909561ab4272877502e104562d388f502be19dc36686c6812b24c444e89690d5a0a14483890511da04642af87b9031626042fb877b07f6123403385570516223404a86e10526142408a80910cea14ca0e7c193034107064c081df131506de1ae82ec8353064c0cf41a3910e156a023c15d0ab2011c26541a188a604a40cfc50108ca15740d040bd8ab202f20adccdf192e1184655815b068d06764c5893f0ac21c6c299417785b2043a0a4c967039d02a61f0826f015104be0f88088823f067c0a841198d6a1efc46c40b385f61102035c06b066502b6679830a81072604448829280a3076c3f68482808f0a240d4404182760f7c1eb403f930e0af40f9401f803e2614271803f008e0d040288987057a0f7c0eb8403025e0102028c985058e0b6c059404d85de15640e2403f930e0af4291801f07be075c02680830582014401f89830512) (q (ReplayFast.packedGroup 6 0xaac4c3807d057a038c006801306aa0d4c1208189044e10d42528905194635844b480330932301c02680ad03560e5406f84690112114a009c985000e0b741f383cf130e0af41f580e305a20d744c1808300260e341f68031063e0c6c1908479005603ec104823d05fd004e4c58007130a26041f382d101220b744c4818d01ca260c041869900fa0af41ae80e3001a004c202852d132a0dbc38c833912d20a72009c0e31306020c074801b010200a402f813104c60dbc1d883f4801b13042954007931226144c5818d01ca1a644b3800711ea15ac0cd81d9120a241c0398980800f262c34c80e512ce260c4c2803707ce0b744c382d9000e0e340498031048207ec25288db043e0fbc0698035041202cc23c8405059203844c0400785ba26244c58699006e259c4c182d9057a001c1a98417094a09dc134824104921014043804106360c84173807702dd001e4c4898b01c60b7401b818d1306020c003800d00260d84038807700822604066824d04120fe4175836f012e14b44e6826b064d001e4c1898b13121a6406582bd01c60b6416e80370106001c267824105ae0924043833f067a04c401484050a5a09dc1e2803501ba0362003c9831316262434c80cb057a038c16c82dd07ce00dc4b3818d0106236c10f83ef120a229c45482c5006a0f4c10480b3025a10142968007078a022c07182d905ba0f9c0c68083078a0fb418a8087007a014c027871d06922602045c3ed01cd01ce4c4898707c622a405188f512ce1a641ab81df070601cc20583b30306254c4cb819509b2051c04586c30d7e1cbc01e808d0cba0312074c43905ba00dc05983d307de13ec16b4097806e082416e8439072202cc1e9846f09aa025a014c2dd130610e41c883d3090200a2073c113010d001e4c1812d1316001c140836f043204fc38c80cd00721124193893b028100d64c189891316055c34c80cb0022093c6518329191e35845be80bb053e2e3c2508bdd19e60a1c1d780fd13020bac01a8c0715ee13e41168499086201341ca8469071603cc06f803f05c2123a072c0491306039c0748987130a26244c5818d01ca101413b8073130103964c180e5130903a64c28989130600944c340d984c60a6a02fc99504420eac02f4049930a261c17780d90092016a073c39f130d01ce47a898911220d5c06981b90bce01ca072c2d90822136c17782bd096e016c24f8077016500961f3898b031a136c17782bd00920fac208805b06c201c403b80cd049a0094104812d064d038e138816681bf35bc6b08193095a116a06ec0530911022620780888053152c01440a583560e2c229809f9ade064c04f406b865a01aa030c46900c2022405240cb92ce0f02061c0810186031413e8420817b23e437d86c0803300ec1f88057082a0064040812501f2032202bc2bd082a04d408e8185035a015c23983c481731be419140ad97ba260c056841e816f19ec238406b80c20f9403540b3887214e2035c06b014902c63668476815f111c23c40ad86262e3c5be828708fe0eea055c71d03f902a62028136814f24ec081400b81b6002a044c06b011100fe01f806b19fa049a037c2bd099a0c34182406d80da01ba052c1ab08a6027e256842d013d02861a28501013f016403383a68007000c2aa8983000613444c3409599fa022666f83e480c333cc02a405f80c6018402f408389c20a34075407d801a0d62033cd81074101666c480e280ab0aec185405183660c2a026c4fd065d011e277824a807f13ac6744033875a0e9200ec01d03dd009603e842e80471524054401f838e13d2004c8930011000e4c5800312d2261c4c5803f003e009444e8d8915ea0a3c5e380a10172000c4c48d6f12fe260458583d50bee1dec052806707ee2f3c4c28ca3049e00cc647804712fe2624001803f003e00944c2803313061534011404786122df4194875f050e0d9c0dd849b046e0c1c02c872113062f7423381db00a212640e985151a3e13f467982bf192e0cbc165838b039e110c67e8ce719bd00ce4c086ad131622740fb809506ca062c2b04025930a26042ac804905ca00cc01f801f12fe000c01285511312262c1b3872103761dec2fb875f113a0c1c028403381b2016a012c9811306020c04f81c305ca0f7c01f898912fe15640aa825f051a0a0401281c1009a03641e6808906f60adc1bc8512804b1534132855904f212fc17283df0836015401280770a36011c1e28032813f000c1b3897e806700cc1884083897e0b94258897f1306042c4c48559052e070409e405188ae020c0f880f6807f000c4c5897f0762260201cc4231315000e4c28003131600e44b38d1f032635845ee89830aba301c6b78af5051e25fc4c3803f001e0b64180805116fa016c4c08b0b07520c0c5c782871b120f54077810d09f20acc0bd4097856e0912048c2dd07b608e2044c2dd097e075c023842700660f2c190831880b70ffc1794047884a075a01cc98b000615744b382dd130e036466f8c0715ea0a3c585897f13020f5405283a909f20c0c68f8bdd1306093c6b7828700722df424d81d5056606cc0238bc703a6117464c82d5015a016c4c380031316259c2ae82dd01b201241ff82f280b736240288b8f01ba13ac6738ca300d606bc059811480a30b640da8290808f1a64679898b12ce347c2ae89891ade25fc3b482d30832) (ReplayFast.packedGroup 6 0x323c0008555131600440ab8b7d01760a7c5c784a109f20aac0c98cdf1ade15642ae80ad055201ac6518394802b261c15e83e7130a0b741f584d7000a2c2a007c001078e03fa002cc8f000215544c5801102ae2df405d829f171e128427c82ab03261a6466f8d6f0ab215740568461066200141278cdf191e262c0658d1f194633cc1ca838b07ca114c67e812908860282002cd61001e347c002400f878e03fa002ccf301490006000800506be261a002c983028a00060078989000200144c040019306261400780170f76000412c81cb029e14344c3400588ea262c4c2818d12d21ab41d889830036261c51487bb130a020c000801f044a0ba413683e3071214fc03e835d066a008c080802f005a0edc02180c701820cac190837b06e20dfc07d800508c6023c1a980a90029006e4c28001080e261a00bc3e70002261401d806f130d003e4c18017130e261416e800100760f9c136898900360d741b0810103a211d401184cd044a020c00780570232030200dc98b130a26240c682dd000200ec1f3826d05a20f5c4c08967022e0ff424580c10272006c01184cd05b2040402b401b9316000423a85630291005e000803b07ce261403789868003261c00086f50d32005c13983810025005e4c38983057a261416e8083130e0f8c000809b0d320b640718017099e07ec1208249007a0e3409282c30502096a00bc2dd07c619ec37a809b0d3202dc06b80d1007a09f41cc854107a5005621c82e706a61512009c8f500f1001e34c81db0066241405c4001930a000400387bb002a000400387bb130a004c10189868027000400387bb00921ee43df840b0d3226040098c070eb20d8c19c8045098a057c33b80b08027004c6b08001000e328c0ab8b7d01760a7c5c784a1050e1eec4c28b0b08fe11b4056827b001604142b280491312347c47a82cf03b633cc127804d0356037c229838b065a337a00ac98b0406261a009c001000e328c0ab8b7d01760a7c5c784a1050e1eec4c28b0b08fe11b4056827b001604142b28989130200246b7804903261ee43df840b031a00e468f88f5059e076c5ee898319e61a6433f83d109da2bdc12787d912ba013405e849d021a12ec234808908a604a41a2805901da033c0338501088633f41f28cde800f260c0b5800713060e7c4c34007930a00041748007002a261c4c181b500260bac4c040139306301c1b780011946323c0ab8b7d01760a7c5c784a109f212644c289891306009417482bd001a038c0c687c10f86102c01c818f049e0ca40038d6107ce020c679898116160024056839508d2022402a80f301be00fc170801300c6005c2678336802f2f744c181570d320a1c5be8b8f00c602740838397021a00f457b8769014e066200ac98707ce2c2c4c083cf07ba347c6b08989031a260c03e82d900b60054647818f02ae2df405d829f171e1284143847f08da0aac4c480090326093c6b78bdd13061c644b48367067200e42b08af71276328c24c8061072a03bc2948016802b06d44c18083057a0034071803707ce0dbc00a899506aa14b41f6805f063e007200bc1c9070a1272009c2bd049e0f9c041845f075a124404a4007930a262400082e913061a6423a80070196261c1f383cf09660f7404182bd01c601f41ae800d002600541b7838d07da090418f831b015d00564ca852d00be025a009c43504820d52003c93f113a23bc4c48985031a000434c81b111aa233c024871b015500064c38983073e261c07280070026262c0ab8ca303360fbc4c488f5059e076c68f898516fa02ec14f8b8f094233cc34c83e305a20d840008353082e0d5446c82f112d20f740e28b0b180e0c0c27c80ad0aca09ec207804d002a005c21a843f093d005e6b081ab01be114c1c5832d19bd00564c181b5130626141b7801702ae23d41678c07130a006a000c983036a001c4c280e50026262c4c18001130200a4603836f05ba0052000c98505ba000200ec98304ce095c00e802102dd005e1f18983010610ec21a843f03f200c418c833b067e0c6c1e2852d05ce017c0474015802a055c00b8b7d01760a7c1818069171e128427c89850446328c4c488f5059e076c68f8cf3161602b413d804d004e26141ee898301061a641e882bd093e111c22a852d072204c41f9850c804f35840d580df08a60e2c2198cde8003039400380131316055c651819b07de23d41678d1f130a2df405d829f171e12844c1800b050e07144c08b0b08fe11b408285650052301c0568035130603944c58013130a001c4c0802906de071408b83dd07c6066c1f788f5059e26240c680830cfe24fc44e8001080a00ac1648479088e0a8422581f88003039400380131316066c1f78983130a02cc47a8099017e071408b898513020f8c1678989031a260c34c867f092e0f4449f889d0f32030c45a8027009601d403f842b040e00040b685e70a1a02d44898093029900d601a8d6104f626240ed8cf3063632dc0268cdf008100d623c8485006901060d58369073500d6102801a805705b403688b480530ce44b4838e803735845be80bb053e2e3c250800b050e11fc23681050aca328c4c481db19e602b413d804d0356037c229838b0866337a009c0071a3e26244c2898b01ca260c041815716fa02ec14f8b8f094233cc34c8287191e093c16e801113022c2c004847f08da))) (q (ReplayFast.packedGroup 4 0x1d64022867702ca11dc36681a4801b26144c380010aba15542ac80051312001c16c854f0a920af416e800d04da133400c814f02a6040409d852300f5003600085551316003421e80fe801b261412780010aaa262c008855902ae001465183290aba23d40ec8cdf13020054603801702ae24144c2824f000215544c580110ab20014651832919be157400687bb0fb2347c007400d82ae00042aa898b1302261412780110ab2001465183290aba337c4c3800d1a3e0b8c00740178a1605a468f800e802b23d401483630eb21f640ba8044801f2e3c5be80bb050e154c06d8b0b08fe011c27c898911ea0b3c65180071ac233cc05b81db0a5e06ac04f8453071602b41b4400d800215544c588f50ab2157410f88a9131200240ec8357070601cc069840b030609cc12140079316157c27687bf0f72102a002c981000a261c2038984800b26240ab8b8f16fa02ec14f80db050e00042aa898b000a301c11680470aba0ce413f82eb1a3e1dec38c8987057a337c00883e7191e153c2a4855908ea00242b08d61127633cc4c28ca3049e0fac006832908da126419680510356027c229838b09ae01940034005800215544c58989002a261437c840f0012003c68f80170d3200042aa898b0ab21574477867f06961b0c4828b0b0a8e001200bcb0b1ac2) (q (ReplayFast.packedGroup 3 0x34107800103ea099c00580070012001417883e3057a00c426183e9001e0c6402e808308a900161338004800f000c4c3835d000d00260008008801f099c064400580020012006c0010889002e10680018002000a004c1bf0852021a003c987056a0d32002c1bd03c900064c0800d007600140ab800d007a004c37a86fb000e00042ac855d0d3215544c588f503b2262400487bb100601cc2b640079a3e00042ac855513161a642ae88f503b2003c6038b8f16fa02ec14385530016036c4c486f903b6328c66f80071ac233cc116804709f203542b2852f0356027c229838b08620da2006c6990019003e47a833906c6) (ReplayFast.packedGroup 0 0x130a000407f80028003261c1b089830006261c0428523036a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840001040000040a00000000000000000a0084020000820000044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840001040000040a00000000000000000a0084020000820000044000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840001040000040a00000000000000000a0084020000820000044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 53, 59, 77, 86, 91, 101, 103, 173, 175, 182, 206, 212, 230, 235] 0x840001040000040a00000000000000000a0084020000820000044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11218f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da344668c5)) (.fork (leaf 0x103163) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x115623444))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x20238440861)) (.fork (leaf 0x1da2b45582d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13224444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbc5712e0)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb355f2bc)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e3346588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14620c11803)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1b61742d84b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a22c448889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b635469853)) (.fork (leaf 0x10c16f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda19416825)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1da374668c5)) (.fork (leaf 0xea1a432825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x102a03) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d232462889)) (.fork (leaf 0xc217c2d84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec35863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2023846f8dd)) (.fork (leaf 0x15623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xc05792f0)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21a432829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1be2844f81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x20220438841) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c678cb)) (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62744d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43b839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xda1341680d)) (.fork (leaf 0x1c629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc758730c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23a473869)) (.fork (leaf 0x14224446889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xda19431845) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc3585b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b232463889)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc35863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be35c6789f)) (.fork (leaf 0x19226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11d80a)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742d855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1111d3)) (.fork (leaf 0x1e61d439833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b63346588b)) (.fork (leaf 0x10aa13) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762d459893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x15222414809)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f88e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1a631461883)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d638c6586b)) (.fork (leaf 0x16626c49883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1da3746688d)) (.fork (leaf 0xda19422825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb155b2b4)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b448831) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15626c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11e88c)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1742d81d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1121ab) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3446784f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc60881)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c6588b)) (.fork (leaf 0xe619431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x114621440))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62dc59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a2540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x120890)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc21642a849) (leaf 0x121812))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x105147) (leaf 0x13a26c0e81b)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744d895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c678cb)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2b45282d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5602c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbd5732e4)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e636c69853)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb4561234)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459833) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4d82302)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61742d81b) (leaf 0x122894))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16625449883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722a453889) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1da3346284d)) (.fork (leaf 0xea1b432845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d234464889)) (.fork (leaf 0xc217c2b84f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b454831) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f89d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023846e8d9)) (.fork (leaf 0x15623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc157b2f4)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d84d) (leaf 0x124898))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61cc31853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbe15c27847)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d21a432849) (leaf 0x12b826))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12622c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0xd619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x10a16d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x107145) (leaf 0xde13c1780f)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc8589310)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b61742d853) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c54869)) (.fork (leaf 0x16228448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10616f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3446684d)) (.fork (leaf 0xca18c22825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a232462889)) (.fork (leaf 0x10815d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x72064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x13b846))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbf57723a)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19a32462845)) (.fork (leaf 0xc21742d81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21c434865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842e821) (leaf 0x12789e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x106a0b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14e29451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc6d8623e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a631c61883)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1d439833) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10613d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021f42e83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb255d2b8)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1d432855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3345686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10114b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446784f)) (.fork (leaf 0x10a169) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x85)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xba56d236)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac31823) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x109151) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xca58d240)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b21642b819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a23346288d)) (.fork (leaf 0x10c163) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722d452895) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xba1542681d) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda17426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1da2b45288d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x10b13f) (leaf 0x4f01e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x15224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b616c2581b) (leaf 0x123816))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22e454889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4d897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11a804)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4581300)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x122814))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3346288d)) (.fork (leaf 0xd219422825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x104a07) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1de3ac738e3)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b234464889)) (.fork (leaf 0xc217c2d81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023846f8a1)) (.fork (leaf 0x13623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae324638c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x124818))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec5588b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x20220430841) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234467891)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc7d8830e)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1101bf)) (.fork (leaf 0x1b617c2e85b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x1a224446889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3446688d)) (.fork (leaf 0xea19431825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc3583b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x10615d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1422644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11d88a)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61dc39863) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x1be2844f88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e841) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb5d64234)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842e859) (leaf 0x12781e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e821) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2744888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc658523e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1c631461883)) (.fork (leaf 0x1b616c2984b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1da3746684d)) (.fork (leaf 0xea19422825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x10213d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43685d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb1d5c2b6)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c456831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe618c29833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3446788f)) (.fork (leaf 0x107169) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d636c6584b)) (.fork (leaf 0xe61ac31843) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x107151) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e62dc59833) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbe15c0f817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc9d8c240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21642a819) (leaf 0x121892))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a224447889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1111a5) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da374688cd)) (.fork (leaf 0xd219431825) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422744d88d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a232463889)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3ac738cf)) (.fork (leaf 0x111197) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6388f)) (.fork (leaf 0xde1ac3184b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be36c4f85f)) (.fork (leaf 0x15226444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xea1cc29833) (leaf 0x106605262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4b81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb4d62234)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d636c668cb)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c66891)) (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1322240c809)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f80e)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18e31461883)) (.fork (leaf 0xf617c2d84b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a625449883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19a3144684d)) (.fork (leaf 0xea1b432825) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb0d5a2b2)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d236464889)) (.fork (leaf 0xc217c2b81f) (leaf 0x12681c))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f89d) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11e80c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xba16c2681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea35469855)) (.fork (leaf 0xf61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x10f1ab) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a2334648c5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x109145) (leaf 0xba1540e815)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120810)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0xba16c2581b) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1a228448889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635469893)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a23344684d)) (.fork (leaf 0xda1a432845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2d857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9611421803) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xbfd782ee)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xba16c2a84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235469855)) (.fork (leaf 0xee1cc31833) (leaf 0x132834))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1d62b45588b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a432849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x20220438861) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d633c658c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233c64851)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x15629451883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758723e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1b616c2981b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb2d5e2ba)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d633c668cb)) (.fork (leaf 0xbe16c2781f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c71863)) (.fork (leaf 0x15a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10614b) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0x10c169) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbbd702de)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba344668c5)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dfc46943d38fca0f0a1b9c37315950f4649081c0879b219c51143cb840215d21e4c2b1050d0f1641488a08787268c3378696877f0c7c18c81ba86db0ca41b643bd94f229a21d5c1d30dfe1ca437c43a9850e2c9c14043a587e20fb40e343a383f22b1a1c8ca7714762aba1c7cacf14ea2a141bc43898fce1fbc56d437d91ae2df446d437b94f229f41d7437994de2b3a1bbc9e113c607021bac8e711c2072a1b7c96106dd0dce1ad894b06df258c0e5436d864606ea09fc13d027e071a1b3ca8314f215221b1c5670a810d862a0835d87360e640dd435b9596251c0c6894a86b30e441c781ba86af0d9c1b481c686a73dec7c542c9859236ea1a4c2c91b710d161648db686870b246da4341859236ca115c22b199d0cfe1158ccc867b08ac665433b8456332219cc22b198d09a61348cc0862f09a465f431584d232f2189c26919750c461348cb884ef09dc651430f84ee3282186c277193d0c2e13b8c9c861309dc64d43078016324a182c2a718790c0e1538c3a85f30a9c61c42f5854e30da179c0df18350a5614a8c0a85e30a54604429b85362ff215ac29b17f509365f682b5049a2f7a174c2b517b50b6655d82f082eb2aec0ba4173957605ca049cabb0125013e55d804e85af26245c2898c85ab210c4f942d38cf61f6a168c39703750b3e0e78625121e186a165cdcd108a373a164cdaf000236c2163cca50e06329a161c1f5158d060e55f870f03050b064f289e703810afe52389fc8577304c60a829d8c5e2b2213bcc9703a63262134ccb50e1e32da127cca51626329a11dccd119a608de0db8ac68457330c0eb8cc48243320c6408b0d18ad038e63581208017002c63e8c6b043e002c13382a718fa038c6168c3d189e002c15380df18fa038c63f8c6318ca315c6258c3b057630aa10fcc411612310a071cc6b18462bf4612400b857e038c1538c3f04ce30c414e8c21052a304411b822b0476093c134821f00163e247c38ba08017002c5d7421f843e2ef2134c269178d093e1278bd4847708ec5f2422b84562fd211bc2771805038e153826701be0a5414d8c5318aa310c61e8c2d185e309460e8c0b17fa0b04126823717ba2f7c5ec8bcd01c62f2a160cbed17d21aca15fc2a704ce037c6338c6918ae0ae46278c3d185e0aee60d8c1315f2305215ccc5718822c1462142b5856a2f240e68bca856b08dc5e642a79866075461a426781be0a7460f40df854e0ad4133824d046e2fbc5f88be917ba2f7c5ec8bcd01be2f2a15ac29b17fd0a9e14a8c0c853b0a7414d827718010a7614a8c0e85372fdc0018bf8852b30140e78c0684ef08ac1338bf2845708ec1158be28477093c11d8bd2849f09a41278bc484d309a413b8f871f0a2e7a13bc00b175909a610f8bba84cf08ac1268be0845708ec1158bd08477093c11d8bc2849f093c1338f851f062e72133c00b1755093e10f8bb8849b08ac11b8bce845708ec1158bc0847708ec1268f831f022e6a126c00b175108ee10f8bb6846f08ac5df823704763dfc7be8b968477002c5d24237843e2eca115c22b046e3e047bf8b98846f002c5d3422b976a087e55f8bb080172aec5d1400980122d3c005421d80122d34005420180122d2c00541f380122d2400541e580122d04005400780122cb40054005800a2bac00341d7800a2ba400341d5800a2b9c0034003800a2b94003400180022b8c00141d380022b8400141cf80022b7c00141cd80022b7400141cb95822af456b41c7957e2aec56a41c1957a2b0456941bb95762afc5684199955a002a0cbcaa3001506564ea800a83272154003419190a6001a0c7c851000d063642780068313213400341879096001a0bbc849000d059e423800682cb208400141639036000a0b0c8190005057e391800682bb1c84003415b8e3e001a0abc71d000d054638d8006829b1c64003414b8e2e001a0a4c715000d0516389800682871c4400341418dee000a09cc6f5000504de3798002826b1bc400141338dde000a098c6ed000504be32c8006825b195c003412b8caa001a092c653000d048e3288006823f193c003411d8c9a001a088c64b000d043e30c8002821b185c001410b8c22001a084c60b000d041e3048006820b181c00341038c0a001a07ec5d9000503ee2ea800281eb174c00140eb8ba2000a071c5cf0005037e2e6800281a7001c2e480048193001c2e38004818f001c2e28004818b001c2e180048187001c2e080048183000c2df8000817f000c2de8000817b000c2dd80008177000c2dc80008173000c2db8000816f000c2da8000816b00242d8800a816700242d7800a816300242d6800a8157169400440a98ade0022051c46b0011027618a800481330c440024097861a001204ac3070009024616b8000810b0b4c000408385a20002040c2cf000101fe164800880f706640024079832e001203bc195000901d60c9800480e706440024071831e0012037c18d000901b60b3800080b70594000405381920012028c0c3000900c60608004805f02fc002402d817a0012015c0b9000900a60428000804f01cc002402580620002011c029000100860028027000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x186a14dc0090b51012e02585f31589035618680d51916320464186d8843f310433f8c4281ab197417c8c6b043e0be4635865d01aa0a6c62e8c4505ea180c15d82f1056a18541748bd715de2f6210fcc5718b6087c14d40d59882035462144d19cde1344738469387ca0e941f783eb0426085c56c41db83b62b1216bc99d0cde0b5a348c32d066606ea347c7e10c5a1a6a346cac703620604161468b930e2e044c6468988ea06ea2c2c0090b0a16a2343ca271706287a30ac61517d50be617c8c74895f12bc7a74685895e3d3232ec2f918ed0aee15d8c168c07180c61345db943e288c1eb888b0bb5196656487b90f1d195e7948a491e550dae70f836b1c4119566ac87bd1ab5194e56487b70e021e4a0a1cac90f6e1e4c0a187ae8ca339bc4b28e708c9f21ec19789888c9b36544038d928c97359c6ac8b291ab5192670f88e91c41191e4b88ada8c8b2b2c1bf842f076d177e1ba85df039518be074858d051107f60fe8ac68c3f29dc53a8ada8c332b341768557093d185e28081a109b10c1e394872f03810c0e147827e85e70a3c13f82b9846608c40dd42a78e621ccc0e04277959a11c426f849e84d307342ed426780da02440dd424f8e161edc3d5422b921e242c0e040e387de0fac56c40df93162e2c4c3400b849e185c1158269052a32cc13b830305e6002c06f8267054e324c6408c9518820ae40718c4319061a1460a40e3983630bc0718c431906309435140e3987a30ac61d8c5118c6038c63c42f385e6312c183812118bd0c0e18381210606318c63d800b1929185e11d8cdc849f33c4677861719be093c6704617852a32bc18b833f061f08ec66d4295861e185c17c8c7b052a0c0c632461799220be463a8c6b191e320c5878c8085f30a546308c5f05720a6e1268c46852b09341798c4c849b0be430b8619052a0a6c30a824c8c330aec60c46178c0630a230acbe70bfa2fa2309cda1000e368a308cddb000a3772307cde910f637aa306cea9139e3aaa2accf1f146e3c82257cacd095e3d2c2ac8f48895f12bc567460b9ed608747b643059ee600247ba430385e63144182860304ce30b2179c3030c160aec179460b8c0630aa304c3d1038221b44c34607958e081c03083a28c0b0f4453346039846190c61241f99902320c37386e1039507d670c8e2d1c5e387c7108e131672382a038cac703ea01c40fc46018bde268c25545ff83aa071a2fbc2ff065a0b6a2efc82b115117762ac8a5b0a9517663dc87b706e9174e00083210ba5175e4798ada8bab234c46e85f90b9e072c4768ada8b9f23ac2e745d385c60b6a2e8ca0b13f912b677e84ad1dfd173e47881ca8b9b197c2f185da8b97197432f81c08b932b240a481430f19171e4a28aca8b8b1e2456445c3814e071a2e0ce6f1ce215d44bb8aca85a30e4c16845598ab22b322a3c547159d16fe5678a8f13b2299a2decac50356138c0ee45bb8e9a2b12088c6c9022216e636981ca8b6f21bc43a81c088fb035c06c81ba88f711f423d81ba82231b2408886c48b6b251c56545b38aae11c42a645b192ea25e40e545af93be287a2d6c2b10b5706741d4415d870605722d3c7570eb62b6a1e8c92307a1169643181c08b47248443189888b43198c4c9459d8cd2248c4c444af9e923d2c2578a7b159515de1ba81cb104a229a268c96d12d2072a235cb1503f51036523846a87af27744ed81c0831b0e741ca86630aed058e6868d2280771b5436b850a8073270c4c940378c6a1eb201ac035006e00e401d8003039a063456284d1158a28d44d184ab081a055c0a28163159218841eb81c082c7291c0b1418d958a10344d18a350cc61a6443386d1114622845bb81ca824b04940c6869488932a1c22445139346144a2cdc4b315b116664fb8b7d13f5056e0ad8ac48b2f3ccc0f98f348a2f268c28b4595964609fa212c2ab08491646238854a8aef21744c745759cde0fcc73845739dfa3bfc5058a0d039515c60e5882b129d15be1c185468adb390c72b452d9d6e079475c45119eaa1442293c4710a85058e41f816313f1146e0ab814513f1145e42e84168a2b0dfc56545138cde21744c544a5894a3d7a288c4a51eb90ed61da8aca8a1b198c34c450b95162a1456d45098aae152a09ac165026908d611a850315910bbe1778acc8a0f2a4438589f28a071edc3d844eb9516200c55b414d958a1d340a6874a82af055c56244e593ea2e544fc43d7958a1ca437d874a824b04941eb415b82b605443a443d787ae072a0a2c1451589135e32e861a82bb155c2a2415782ba055c3a444d1934610341f043d787ae064444f44c18cde263221fcac7074612c42838a3510ce10fa1dac3b316660ed21ebc12507ad12ee0e5837510b6209445244b1958e14041d144af9e92157c7a544ab91422dfc44f44a992d62b6a252cf5904023d6a24ac863124220944114145828605143a444919346198c4e3844c8917268c20b446d8b1e268c42e841688d728d442f843e88cf1dfc3be81c0889b219c4c5441f923e107a225c6c516c21b1a224ca8d15b5111e3348696887f27645144425845209f220fc91d038107fe0ff8ac6882f198c207c9c3131510363f68ac8825704ac0a881ca880f238c4728ada87c31a5c5b0869487bb04b40e54135826a07020c6c12d06ea072c0c6889e87b3128c59984a487af06340e543d591aa) (ReplayFast.packedGroup 6 0x15ae2af85570b51084e2b3856b0cb90836106821307491fd6112816888d72b1c23583a28fcf157c2a1468988e61a223f1cacb0f961f1c04783b485c30b8416d40db807a036c0cf86e08fb305bc0f047d5959e159c2a0822f045a06ea3e6c2e505b51f2e101820707491f260c086ea83b3076458b81da8f8f080c10381c68f8b03a422e84268f8311e43dfc5570a991e96155828f033a0a222afc55f15991e8e5628047040e077a3d0c335066e06ea3cdc4070f7e0dd21c8ce7d1cfe15d47318e451c9d08764d0821d0fde0e423a5ced91dd90d0e7658e9f06851d0673a8e888e7f392c73247399c96397a39bce251c751cd61658e0e8e4f37ec70746139bf63852307c6130c1d1c966af8d728e47357c6bc464d88d23522323cd351a91185669a8d4e86730ce4691423b847633fa308cce519fd182e11d8cf88c07339467c45978b261d0474545938ab21cfc73b455986821ce4730434186821cdc726434186261cd471e431385e2193471342f18596184470842cb85960bc418983411b890b2e1658dfc85e3143c17887271b15143e28787251ae9143e26b87231ac1135e23486471a9511a623486151a6d11a619c860b1a490ce618883391a1d0c4611d831119f508ee184823b19cd00ce007800d039a019c1df8032810f073c06b808d044e021a162c91f0c42073c3b7863d09ad05e6162817885ef11a417b409b88d2026a02cc46900b1015e2878056830b164c0c2424d849a1d2a15dc24d18e20aec3018c8886130934184859718e512be2ac84ae8e8f15643a347438e861d1a3cccefb1e1d1e5e77c8f0e8f2b3bec78647939df23c323c8ced31dcd1e3e7698ee48f1b3a541a4478b9cda3a0a3c4ce6b1d051e1e7368e808f0739ac740477f9c8639623bece1b1c611dee70e8e308eef38747194771867a381a164cd7f05911da66c082c88eb7355c6b547579aaa35aa3a8cd571ad91d3e6958d408017002c68d474d801634623a5cc71061109363a5824d18911d2e6228c5c860b3d8c182433f9ec20c1218bcf631ecd0c3e7b08f6681ab035468142e981aa3402005c0d50016341214ac2e919d103563a5830f067e0c5c06a829519611d2e1748cec8e930ba467543059eca0c12252cf57094912be7a384ae8e8f3d1425746859e861a123a2cf410d09156678e85588e873c6c2ac45d79e32175a306cf170bad175678985d486933a9c1a443459d4a0d12296cea30a5a1834758452d8a5a3afa3a0ce730e7f397439cce490e6f38e439ace230c9b3834308c2cb1bf10cf66e5833c8677372419d43159b8e0c52307cdc306250b2e1a0860f0c2237041658dd08c2318446ef460f8c1e37b2164cd9105910c2e6c7830a85eb363417a46139b120bc21a0c7270682184c6c3864d1b2d184e3098da48e4f35c4392cd5d0e47351c323cd330c2b3484305cd0b067333dc188c23b19c50c2664382ba8477180c11d8339062232a46428308847708ec66a460398de165e6228c58856b2f6415a435397ae0ad2182c353060a182c7b84305860a3de21a9c3530b2e182c7b74597860a3dda2acc5971e62156479345978b2e3cea2ebc5d71e5e156479245d78b2e3ce22eac5d51e5a156479145d58b2e3cda1a4c3490c1a3ad21a4c52d1d850d161a2860d1d650d162968ec086870d0c3068eae868714b475e433d867a0d0c1658dd8868718446f3433d8c1e37d219dc33b067a0b2c6eb433d8c22379219dc60f1be50c5618a833b0596375219dc6111bc50c563078df086270c4c18a82cb1ba50c563088de08627183c6f742c985920c4c3268d9e8627184c6d6430b86920c2c3268d9c8617184c6d542f5868a0bd43268d9a85eb184c6d442f186860bc43268d9885e3184c6d342e985d20cf406a8cad06290ba611d8cd885770aec19d8313061632aa15dc23b19ad0ad617a860305760bc415a82e90c29173e3da87b90f761edc2ea8839039617e446b85cf0bad173618385b7038217ec2e64361959e159c1b0416983a606c40c081688b8339bc73885c10c8d174641c85d08bef0004436883f1045164600085f68a972b3c2ab859082bb2b3c1c1855702ba2c9c2a5472182ba2b3a38fc1cd0b991c760e780ad010d1c6e0e7808d070a021a24ac00109291c660e784d689d700242754235845208d215fc301057d0e76567839d06c51c5e1f48afb07c51c5634c8b5b0d3d1c4e4c48b6713211c4613f8b1b05051c1e564879316ba1e422a2cacf0a962c9c2a243d987b22b32065c1d5019515262a48ace8a83150456747058a962b3a37dc78f15911be63c68ac88def1e4c56446f58ea22b121d7c3af15951bce000882284030804554459f843a167a32dc1d50cb51bc64a68aca8ddf252456542db80020b6a376c94b1595127e24f8acc8dd7074c0b443ad875a2b2a1d8c3b115950ece1d98aca876f0edc565446f83ca11ba374c1d70e491b9e0e780868dc3073401941fb83f62b1a253c4a71599127624e8acc8947128c56644a189422b3228cc1f30a3107de0fb8ac683c7078c56241dd83ba2b1203ec00300f907660ec8ac483bf077c56241e183c22b12166c1d30df1001e00382cc8d9f1d2456246c78e9e2b1235fc74b15891ade10e8aae8d6729ac56746ab94de2b3a351c009156d19765338ace8c371e2c56445f394e22b3a2d4ca6d159d150e5348ace861b150c56742f9839e))) (q (ReplayFast.packedGroup 6 0x18f633a863c94bb2a4432e44f789b613da1b1cacf04520d8a52dc37f01ba11644ac45b98da216e2366c2ed159901de0ed807703b91b263648b5f0d99296642e8a579346262a04ec09d038d26c643889b08e3702b438d4527959e155c2934a558cca1a6a529c1a903b5294633b872b149f17ec2f343ad95960eb459d83ae9363270c33d89869353075c0e548f7959629e44a0485985de26c437946578cae23da14ac2c719ea2b1c5628ce104160a5467e8d108f1b195c42c435393521e321a1c35313520d0a2eac6570ba914b64d4852c8e930b1c3a4460f916a183a165c2c7116a0ad41658e14862b22d418a433b916a0cea3b8c8b50ee10ba616382e894970b1c14a423b856a0b1c11d40d5858e03521a0c2b5116a0b1c1a08e5e85e30b1c45a82b505e11cd615a82c7116a1cd2326c2c7056a193226bc2c7056a135a2acc2b5116a0b1c2ac4313856a0b1c45a83131c75182e15a82c70c15143e16382b50a1d0ce616382b506710c4616382b506210c2616382b50611048616382b5024111a616382b508d2353a3a7c00b0e9d1d0e32b8742895f195c25747478cae1d1a2ebc6570bad183632b860c8f230d4c3c8478f86a61e3a1a2c9a906890d264d48e97069129261a98ece935b0d4c768482f935a1ada177c82f05de2b2a51ec6751246261a51dc1af036606ea51cc0ed01de1a22517c28516160a1a512cacb0382286441485b4837b06f40df81ba809b2b1427781db009201341f048c1907e230250cc913122a070250ac1f7163a07fa49fcacb06fe0e941da43ff933a24fa1fbc3f707fe2b624ffc321064e06ea4facc830db232024f4cacb1c8e15d447649e3836a275e155828493ab2b142f186bf8fda1afa4e9c2b5058e33d419c49d190e6272e4dd8992938f26644c449a7894a1d1428889a68f531ea45b787a6937b291c4f9883f137909363ff8773049926f64d889b7854e287a4d8c85b10c207023b2c7651591224651a8890933f1ee431a87aa8e9b217c512400b858e1d344d88cf3116e267c00549b185d2002a45bc20b19bd0d4e76289df1d8d0b1e5668ca5194e0d4c1638ac886a705c456242b5856a17c41a948b5916a22dc56549a99d3626bc74c49a79ed20c124cfc29501a9265e33a863b05f1260606882b102bd25460d98ac5051e25440af494d81a206a44a6497d959e2a444ec837892f7299453189f292e306a4365405f80be00d4370496f887a111456c496d836a06dc51047d984061f624b4c44f084d25964d284330e25215e068885692c3233c3e181c692bb2a444ec8a7291ff23fc4fd49598866109a4abc6750cf207024a8cac50d9600f40f58812929f07041eb870d0755253603386cb807a1b82081c6cb02061b12084c6d302121a724a5c6d30bd620944a4cb590d31211e31a8846928f18ec2dd49458daa1b5c56d48f991f228b44544941959620bc49fc62d0b6924f64ec8a47152220e44fe819311b924ee14e862d076904460e585f9022124de36886350d95017601a805d0dc122ce22c89cf06ea22cc4064933914e22a42f88a3703b51c6631d871892631fb42f783e092531b543f4869e924f1fa43f88406924b2b142f78a35060e05320c4c8a30312228248fc5f10bde1b840d48ac4923b1fcc3f68281033a2b120a8c61b02a21bea480c0410dc1112e320844a8113028404448ff830e27ca47eca91103122c645888a891f7136c56c48938556224a47bcef70f32216447acf0b1dd23bc2413c8270de523ce7788f048433341c10c8d0891e307b440948ef8aba167a476ce4f11d7398c73c42bb95921be45b486fa806f0dd42ec8036849b18ec3d34121849a048415d48db811e1f1a46ac1d506e91d5668387551a112346562819d1199233e565808f07e20ed2105cd0704163422201ce6f080639c2466cac5038e1f1c464c0431025231e76e8ef0918b0c3c19f48c39a6234e22d8c9e5118104be73785b11ce1048e09781230dd9230641486f2917b0cc419581ba9177089411381ba85470a8c14048b991ae2dec46c44e58dfe07020afc28f033a0a020a4c14902be139245bcdbd05de36fa45acdbd105e36fa459c9cf06fa17e2457c64307bd1ed63da88ae91632d5445348198f6e2062457c7bb15b522b67338e7c81130224373489b8562224e0da827c81b701a406d483786ea072c41b88dc91230c1c510488f8e1e1e9a446cee110df3bd478448639086291c46e48598e8618342528745061e144419f4857851e16b242ac7b90395214e3dc865a90a30acc56c484f86620cac15c484d9a723532425c8a316f22292424ca351589211e3dc87ac90671ee431c87ac8b77188417c428384fa2c64141410b8bda228c08585ba8bc31784134482d82be052c3d7457191420424454437395960dcc1b7862b0ae120962f586d30d39208e27086168c7b18f417c44f789ee1362410c9ab0bde207e31687ed0d2d0a3614682a10751157e541855f1595207636886270d35206e527850111a5206638587ae902f290440aca2d14511f9e2ab87e690272b140ee8b1103c51f0e56582eb07da0eda3cdc3750f861e6a408c5e504d1069e0d381ba86030b6c2c8830111a5179e2f38268901f18a4368869a8a071c2c281480d83960dd441c88dc90171f7c404c72d0fb52006565862b0df604bc37647f98c6a1ee43d8c7b116d61eb23fbc8290bed) (q (ReplayFast.packedGroup 6 0x264c4e14ba785ea358c6bb4ba595d63b725d1c957130d17ce2f9865c974327a45754b478cb22d1a45ac16d093d164e2fe806711b114b61d78051076d0b1e565862d17410ad65b4852d058e22d415a85931d1d0bd65b482f4867b2da419e460f96d2183a185cb6906151da65b4876885932da416442f196d20bc239acb690e690c4e5b4831297432b2c53c85b48be72dc42f94add8cc62b725cfc3bd15912e7633189a3132526a64d481c697370e045ccc2fb05b5236e4ec8457948e28a20a7c457029e04ea32bc5970cae3b5476e46e1959218b458c43b3855609f2073c0e700ca1b82173c3b707660b9c46d45558aaa167a5cbc58b160500b61f4802d07bd2e46217837f084d2e36034891e970f17bc5624b8587a2074c5584b8186fa17e44064b7f935617bc34b43bd959e24341de4b7d8cc21f843ed46518ca2396a461cd670c9619544614b0393c62c0c44947599a0e1d646844b559aca34bc3234a719e0e3b543a546f59dfa3bfc5068a708d8f1bd45aa86c696f7127c0b8c17115912de6566827709be01e603c84a696ef1fcc30d4b75836e10925b9c76d0ede0702479cedd11e5271e43389c696df1d8c4ae4b6d959e2c1c32e46e38abe155c35546dd8dba1b8c2b94b699b0a1fcc6c140d581aa33d467e4b679c6e38d41c38911159529c677e8a711dfd2d963358810859f2b243b58a790c5a05c43f0861a827319a4167410f821e04e40e04b63907a17ec0e0442d884e10e42168ad88cef2b1c0d082c28ce719cc33b81c096bb08241028ad896b7188c17c47bb95b61eec5acca7f0df52d465148b6d143d2c665648a790fda1db458c4b4f85722be43754b4d99c218445628d111a26082c67986029697037414785958b2a0a02381c22b0e052d261c18ae10e062b2a351ca950d452d1e0a881ca91671ee43db88b29683201c15587ac90131ffc330880896530a9c3ff86610fb5259e73c8e7b0ca2396c39c44a992ce12a2583c387121a2b2a38fc0bb0e3d10d621a8ad8960b047c582444b8c521b4434e42179392112a107c20f042e0e9238fc3070e3d1d6e13f8b0705091d463ad87511ab2356c6a88b291a892cf657c85570a892cee1c3837f0d1527b64cc890d132526b643c8a20823f1a6408f86968f37004400b82d105fe11641ef479198d6087c090478f8ff20df41ba879b0e161ebc4f789ed07a90d4e1a9879086930d243c8431586921e3a17ac2f506290ba61748d1481ab035468b4791935a1e422cbc9ad1dc50d0e2968e751d1d0cf61a188b5056a0b1c2cb433b867622d419e8e0896730cec7024a498676380a296c52d14910d167498344961303b458447f38fe62b2259acacf0eca2972558c69103761a24558480190022b2257ecafd15910b5e1ca82d68fb31f6456248c190b6230248ec7e1123916c643285b08fef242c3fb4af38ed62b22284c9d9159e277c2848acc9237030457940cf80ca033a31ec91b0c7929c625b8a70966711cc1c082e50b21285650a8ac692e303644b846338ec2187431982f8872f089c07683970e39024e14e80928c231d243084b31900e1ffc1d44b2f933a198c4c64b2d90f221dc0e04b2b951e17ca0c4ca3503112c9653c85a8963f2a4c2d44b1d8ed6150a58dcacf0b160c3223dc47b05b52c6637f861a962b17a40e54b139d220d12587c9df13b20c320d9c1b3161b01a43704b0b946a17bc4504b0981de06ea582c18903952c06567858d0a8d1ade54086b695fb1bf43db86f695f72bcc0e04af988ee11e40dd45c59592171430d4af781da1b9a579c0bd01721d7c4a74af181c203940dd46cb86a61e3a067c0cf033e1b2a16cc2ef05b12bbe73c8aeb94923a34296464f9332193a10dcd0704363422574c69b16a21a72573c7ff0fb5261e43889c3130d2aee4388aba95cb387c4748e2095c7387c59c8e208e831d041a14ae192220e0c5654aa595b213ec10483a290d321dc15345a590d216922a4cacf061a2cfc2a44683958e06d455246818d061a041eb4adf8e62277450f4add93862b5e4ce899295ab217c51b8a2895a72b140f18af103c1157e2af8ac895a32ae40e08877130d19c63388c43024231ac4fa80d118ae0c2216aca4705a92ade33486210ec22ada561c1a5035206ea2e2cb6f0b890b5e1c18acb12220b5a560cd450caa35346b146bf958a17bc35f4abf81da1e82446c9ad11192af6784860c94d319c45344abb93222d8c4c343ff87fe2b2a329cac90fda194a55cc9171236070255bc91b0c7e0be247dc4dd11f5192e6b4864b1a8a353255ac3830ace16ca559c285160609f2558c2ff07021f32557c7ed15552ab607286e0938f24344e34aab934617bc34c4aa9921a1c0e4ce89888b373bf477f84ad0b351826562828f03b9088e3048986844308841118ad882e305c43818ac4819b033406781ba94e312d40e38a0b14e12a9e4d68ee0954b14041614aa3934a1a5a550cb2f07652a7e56582eb15352a764d2899907651c5e422871687c70f9459a83e295372b2c1db8af707612a363ff87a6951702bc1f24a878e02072a542c7e10c5a1a5a541c76b14f229ca53ec00307fa071a53dca790c3529c600181ca94df21043794a6d80c22852304c8730c1129ae3378a6993462622418ca3514550f4e2f783d2892b20c424a4a67958a077c0b8c1711599298e3248e2894c322a42b881910395) (ReplayFast.packedGroup 6 0x20d441344c9959218b40518ac509921b845c08915122628640e68b188b9b17340e0480990be20c23b9c775101117360e685cc829b2b142f78a3502991a86074889a8c7f1dcc31f44c989921d940518ac515921a84487890b060e253c43885e304d217ea350c87115b913260518ac509921fb456444e5900e2aca264cac90c5a21c44ce8acf01462b1426484cb123615242af85c50e022b342ab86a1183e243c485822b09ca0c1c13485fa983f18b41ad85b88d4317bc3504b49872a2d22051c0a3159930764388c1b9386263a5adc1070d3518fe31f8b5a9833175c4d348c5895e1a144624bf18806071c1fece6f07fa39c249bc90317e1044649b811094fb39bc738840314fa04ba38cc6230e31061e0c38c10982f2cb4601c9bf13252ffe54b82d48bbf212c2f585de97cb07540e54b8190e22b7258ccb190b992a563f887e915b5251e574869d0b9717c40ed40a39592028c53c890d16dd172638685c90b9607042dc85fb0d911db660181ca8b231db43b78a248147028c2c848b3981e1cda0c6c9c303191bae73783f91ce116463318be4899f280c5048ada88172ffc0e043018cda179434b42fb86ea2e02051cacf072a2b1c26584c9099e1334261894706021d94567822905f6164452384f909fe2f5c5fd885f159e102c5fd8acf152e2a642a2855315b2113c4b480a307d22114375440b93862b2431689ab0cc6305c564840b1166113c5bd8ad90fe62a5260bc42d1296305c3f98b310ff220644064c179592252c5bd881d0f6e203254ac5530b3d249e4ed87f68b23132426184cd0996185c56342fb959218b411482310eca26ac26484c3099a133c523866504aa0374584882105b616444228ac710be0bec60885d916f62a5460b81710df229fc49388051829305e60881e103b61f1c2f881d50d3a0dd46008818982b206401b4c1191b22d5c46e46eb90be2b2431689c307aa23742fd85d916f61bac487822b07ae1c344f98a95952a2a2449346eb90be2b72180cacf072a132426589ab128e130c267830d0abe2b243168c15128e13242658541159226ac3168ac7099a217c60b8a9901de03b42678a471386242c4878c1101ba19942f285fb0d2e0c043f98b090dd60a12608c1c107ae074c3868c110375305e42f8ba8982b0c0c141827f0fe61714563827f0fe607b449883e10be2299a609c28b05420a12608c9f3108a0b6a375c16d03e21baa408c5fb10212f763b0871897af0a2c150828096d3240c4dd898e85470a2c151479f8aea39123cec79f0f3a27ca462c4a50a222312538cee91de229c23a2c7450a212d9e33189bf131d2cbe48189bf165d1cd63168821180a076a10fcbd7043e315c63589f50e69195e5ee8656856b2d9c5eb821f05690cf65b3821f17ae0cf24e9cbd7043e274a3c6cbdd0f191cde5b3873685972f5c10f8b6905951dfe5b3877e8adb2d9c2b6423b843e08ea1a0cb67043e2f5c5b48340981f087c5eb87348c9b087c5eb864c89af087c5eb84d68ab32d9c5eb821f16d21562305c21f0c15143e10f8bd70a1d0ce610f8bd70671048610f812082c72f5c0b1446997ae087c234474f97ae1d3a005cbd7001634ac6a144a597ba1292288cbdd0a2130365b38e3e98172f5c6944c0997ae349a603cb671c8130164d585f10d2d2fc64388bf0928f2b244a38c04980720e4601880c980b1d743f0890f12160a9c18987fe98072d5c46c4c018d521ab44694837939217e441b4bff87ae1c344f94bfd93922fce2fd88d2928f2fcc564866f0eba1f844a387ff054e1f6a5fdcacf0a9e15843824bf9908627f25fbc6610b721a8242ac7b710a900ce020803297eb05b43754bf393b623025bdc6fb0e0e157c5bd417d82fa1baa5f8c99d0cde272a189c66f0fb502a65668acf0a9e1c1405484a685e32f5c5b3821f05e21cdc5ef8312934f2f743a389a697df0e0c5b64bed874a2b2a5f5c20d03f92fa64e185f590e2262a2f0c5f50bc12f9e32387238e460bd25f1cac500922f8a5f2c9c310e2037a5f1cac502da2f8627781da90171ffc3ae880a88c3118414d41e380de078a592cacf121a2c925efcae31c152f767a88a991ea5192e6a9864a841f2b3c4ec86aa841b083410780e28fcf155c567855f0fce2e542d4469f8d362d4c34f4bdb83462b1a272c5e309c904ae30d812b0df51f260b687c897b32b2c4158bae97af34743b28d1e97ab2b3c2ab838b06192f4e56783950ace151a293cacf0b120e2c2934547959e151c2a04bd19e0a398c7788ba59cf22e925e7caa71de92f36436887303812f2e56784710e412efe5058acd09be2efa390cacf0ace1c825e4c3a507611fae4a287eb155509de56682ed04ed069e0d681a6978f1c943074bc5959a0bb45e24087815a0e140434bc58aae129a5e1c7390e812f061f38aff07d12efe2ab82ed08e2129a1dcc3a507060ee25dbc58f176d0ab615680e905052ef60b781de977721c45d94bb983822ae43794bb781d2224a188c21f18d627d418843098612087a5aacd3b1a9a2d522b7c5670add2ed611587129767270c46f4bb19492385a5d7cacb135618b42e34bad90ca21ac0e04547968a151a377cacb0b8e2e2c3774309861227d258dc7651635294e320895e886b2c2422c8b90859b1cc4166442b885610d24d4cac5007a294a4bac3fd12ea26a25d5c04b0092229a5d4c67f1346)))) (q (q (ReplayFast.packedGroup 6 0xc0208ec7a7023a1eba65dc32b185132e614183a918b61fcc1478aad0c5a301265bc23301c20a0a65ac3010455301e705864914dd047608e882c958334e4560482d93f623fc41681ca862f351460342c793560b1a182c317060932ce4338a2299631f84189481b8bfa206a657c335195532564ce8c1a8dfb2b243db875f0dfa1be261fcc95159130c618a8e630f2630c25bdc62d0fc22dea464cac517e230fc4644cad8cca1fcc34f4cab8572314a654c03d0c111c8e32a8722994f21141f34ca593861ffc3fc8ca2807319ec01c4ca386ea20342fc837c994339e41a24c9f9612109264ec10f0689326e0d58b4a99332ce470b4c979cf60d1264ac62d0fc20542649c9c50d45306e3318c1a97f319fc4e1898e8c2b18544c0433f951e2fe2187c30f067d186e533861a8ce30c24338815f18ad324656082f4991f26ac2f28a8498c718ac31c865a873f03b41cf8b09117a0b6a62ac1210c051f5670b83a19c5a2f721cfc39f07422c243ea49d7833a275a317c2b90c5d30c63c68e7918aa3c22605c75d16f9301e5648d2f0caa30c25a7cdf70c7d21866048e66902317fc784478f9cd239f231fc6130c923122173c6670c7d005e565844305cd004e00b8013169d1dce3f287728ed302dc3c742cd93ba1d9c166465f90c2197c408433b8ed20cea164c2c906751dc63b48770894b0b243b84317894a0c5a187c4a5061d1dfe603877e9813301c72a4bdd980e394a174c2e91815035606a8c0a861735f41854ba99a26302221ac31b08692e6e6318ace8b232dc42c8412382462b2a0c6c9a303192cf642e8ba894a32cf45674859921a2e02384ca470e1115be2b78ace8e3f02dc38f4625817e030442c42998fe60a6223fc9df08fd15e64878624845b11e4116419b8af2066a4b3c62117b90b7616e8b9a8b63218452841a9922616c20b9c17102e505d60b88174821f259c4f440fd81fa043a019c1a900652d165a28acc991b26644e54c8b8e1a2a32267c4cf1dfd2a363208a8c99131c345ff4c3d987a3bf2501ca031dfd321e4388a1e990b1d743ed4c839ac61c8a4c6c999114f26fc4c6489f914e2e0c44f4c818e1a1d7c3d54c7f95f20c32431c9bb10c5132642184c898fb247434d4c7b8cd219b40e04c798f521b143868c7781f6070263ac5570a912aee4dd8aba98bf26fc60746378c6e196a1accacd0aae0d64587486f8f2621ba3f8c9ab14621fc20b1c1630c291fc63f886b69887266443389908b43219c4df85a0987326fc4ab898c918b2c4c61c45d58c1a17544624c17933a198c60b45118c1a1442475c8eb06892bb614e871c83bf078457681de97c71fcc4094295852a3022425c04b10952d365a68c0896232b1414781a517c5260632a8d6290032b241ad859102a22002417cac719ea082c17847c994621fc4417479193fe2402342c7910612260462b4511895e17542528685062e144418244a189422b323c7c0bd1885129e0ee8a6718bd12862538b11094100ce0728032844308840e344398bf61e3a0f2c1e516b9066e276855308720a5c2cf415583361f220a9c15302a931ce1eb868698e31fe440c81ca98df2d7c12748f195322a4456147bb8f762b22128cac5033a09444784ac3959e0e542a34725928a1a7a307c7250c1d17fe77e8eff0ae612dc25a85fe830f20e40c389fc95170a0c3f98a548fab2b0c13f422d833608b2133c45d151508be567839517a61f54117826698db2b3c114858d0a8d23b64768aea98d312d42534c678b2e3bd24dcc7b51372173a016c8450059319606e804902be07b43044c6395f22f52392cc370e493186114856e98b708cc11882b915f2316a62fc7f30b892d162518b4509393176784878c8ba72be42e94c5b86ba30a262cc5f90d91315677a8345154d28065008944988f03ac34b4b5b96b61a5a606cce1158a2b1c67a820b188d2f86562828f17c1298e5318c0c98a703741814c519c263122200c99910ce26221fcce6f1ce20fe42008ad897c32b140248be0989f0dfc07183e8830f064c0c3494d86622532626cd7b0615312e6888c088c4b18946204c499c523032623c60302c5311602580491141310e334870298831d844cb4c3f9cde39c45f8840107f208822efc9ab0bbd30f66118efe8dd31edc3744c3b82c634ea61cc34915d6195a61bc1630c8d30d61bf8975874a170a2ccce6f1ce2100c4ba434d8e1628342cc434b869a0d2c0ee4c339c02384a4bac97912e930c63238bc6985f38a46068e4e934f2a9c79f89a68b870fa41f282fd0b850bd66bb82f4985b058c69d8d4c805b0fa4016809c9857315c63589f50c99269e77a8f090c1a269a0aac15515b130a617f82da81430fdc05083e68e6b1f8439a450f8a1e183a613ce7d062a0d14612c793154e21be437878c984712d425b81c68bbf0dd42ef49679ca2398c4b3879f1cf119ce33d89c3181d09a633981c10bf609a2384c9d90e1130864ed88c08e131cb440442cd8dfa1c24166422d845a1f22383c7010e0d307e53c8b6e981f26644338992963b2a0453f8ada9633303c178873706d637da541c9d9151e2a0a537c7270e6d28664148a6e92e725cc1004123959218ac09182ba929f1d7c3b081c08fef2b3c53c8b1c899316dc5fe40a3959213240518ac5123619a433681c107ae1fda400c801039520c6548840a8e2b17a43698714904f) (q (ReplayFast.packedGroup 6 0x17da00bc7cb002d29f60d08a7c916b2b3427088b515992ef63ff87a88a233ba476f8ef114e23c2c2884bb590ba27b25d7c44511dd0f361e68ba5972628820c9c167032627da028c7f3051e1a5a015c05100560f925c4cb2d176916ae14785aa96f728ec5864aa195962a841d848c39a72354c4614a5790ce295a5b5c01f003202941d283e496ab18b44ce869a80a726ec438884311a500c602980310761229e33188a6963f07044ab85e695bb0fc4052813d019529f627087d8930328dc51a81e084d316dc134446986121d2467e8c4b1a7611a44c08ac894cb29f45d240c7818e17ac5fb472389ae1c8a267c4cf1df9077e0ef8ac494bb06ec3d080e6946337dc603480b959e0f442a1421990160674562417b9a0e3424563821902f5280e567877514b916fe56789190b7d16864d189190b4127e61d28a9a9383081c031846a93672b141d287cb177925ce42189c911a523be27688ee8e7b217c51b84e111b51cee39e873b114125c633d892e88cf26ac2f786948427119c109493990ba3232311c62316fd127e4818c0280df01d40378b4480f301e424f49358cf61cb456487df125d18be158862e8f17201c3c5492f8ffe3212462c67b101523062dc8ae887270e4c65d48618c462ba2428c17f038d0a8615088508fab2b3c3b583bc88c315a4230460f8c1e18fa3c6cacf0eea2c7a108cbcd15b906e60da858f09b105ee10881c6802705ac0bd8012836306e40d8478b8e1e0b0a39bc64106de20ec54b895e8e4f159456c46818aca118232fc4e30c2d18565018efc836306c40dd45af88b2109a2d4cd2f1a72185456445718cf62fa2265c9e1118110e62d48b950a8505966b1830a81fb0a9c63940a190e2291c07e8b810142132c21c8a3715aa05942d744398cbe02842c680a117022e2c52380fd0996242c2d7843906aa2b245168a310eba1a044c589b313821ed42b8466b93fa2dac4fc465f970224345674657952e322a326ca490fa9028643880a1148e03f40518b81146e28a40b285af921e0a9c65944399216243c4db43559216243c15385ae869717ac3698698841f19ac64741f1826a1712050c871148e03f45c0890b0146243c15380a10cde287c1eb8c8f159102865648b811206083c5c089110146219c52380fd0eba0d2c5668ac50c9a066c3ff8ac71216243c33d8c9312fe0a9c34380dd051e06742d78cb307ae1f640548a31039a178421c84fb0a0a116465d82b911e20a2463881f1054200145fa842d11a206ec1aa80a08697245448982a7069519363ff890b121e2e2c33d8c9310ce0a9c343898b19660f5c4da8a31145a178456487b50eba1f6c3ee8adb14fe2a243d78c7113d625ca2b8cb7b159110f64d58cb4877321743ae8ca4841f2b245678a79148e03f456787751522083a1a5ca650d0d03f65c080a301fa21c44878a1f07ae197a00dc01b06950e7e5c48bae86bf0cdc657434b8032007446643179c5a1dfa10fcc2b02832f1c32a8ac882332b24326811881fb03f45c0890d159e16345c08b8b10e2105a08cc655178d03f66b78ac5158e082c67086710c22312c6a28a4b01aa34fc6a888c3189a2e044858c0d16aa0bd459c83171c0207d40058751067638643bb877f159219546978cf5121a3cfc56789031cb62e2c0518f11033a3ba407e8b81198226144c18d6f158a2b1c1058ce10ce218446258d451496035469f8d51118631344878c0d16aa0bd459c83171c0207d40058751067638643bb877f159233d44868f3f159e240c72d8b8b01462b3476a84ef18b618b408c835f0636116456284ef18b626144c1890d159e24440ce81410fe6311c0f68ad310260d2c0b68041084e32fc0768af9073d046656486551a5e382c709862d1e222b143248c491812399c3c58391062a087c07482b10b5a247465e869707ae227207ecdf710ce18fc6048e670f160e445668ed5062a0464742897f130a03f457a83b90c5a10f407482b11972213c14140fd9dd21954562819d041635146708e0b180e1924393810f0e6e0d141478c5301ba057c07e8aa7166209444628ef5008603143cc85ff18b910f662b8ac5033a35bc1058ce118d620944fa82f1021e0d145538ef50f321e3478485730bfe112c40782070be22f8a1dccc53109e25c208ccdf70c7e30244818e5b1cce1e2c1c883151dd2243479f8ac710c22c4c2828aa70cae3bd4575879918ba240c72d8867159224345678b8b1dfa3bfc5058a0d096e29f473c8e631c9e391449a8939125e31942ab8efd1dfe12dc25984b5158a067414788cd0032023c2ff83b90ae2046421e8445146e2d743044c658cc616e4412885518ca15ca623c285050203bc65f41419716311c34b814111391cde3168c571dd235bc39b810f068a195c5538ef50f321e347848efd1dfe282c50684b703f229f41a1834118d616e407482b118f9227644e8a28843f3ba4562819d1ade082c670821f104a1cdc0878345154e3bd43cc878d1e1217fc2b98207008e2f8c4074cc197023302661cc4702661712660cb8b10e2105a632c6350cb5057e06e815e98b72b140ce8c6481fb1d9407e8c5301bd19c60908671056231aa462c2fb0ff1218672d8df7118a18fc4308788918b37dc31f8c071812043c733839111892dde4098a6716ed311e5c58c47045525c64b88c5a997f08c411983bf18b532f63f9828f0c5a) (ReplayFast.packedGroup 6 0x2dfc0ed42df85be2e62117cacf13b208ba5a3cacf121a2674438803890571fec169468f81ba05f64388ba4820f2b245668557159619f43478a85020e18b43f0855f158a28dc277875d187e2d1c32c882b17b2219c530416b82d605f252ac62d14a91e6605b80b9179a26ec46943d9959a155c611879907b205bc0e34799959a0bac63446099596155c4b04043838e1f1c0218608802f005c0ee46cd8f3214421d6cacb0abe1b341d646778cee08fc4ba4b71958e1f2c57a435d95f206ec1ae8b6185c630a20d6c1ad06522402547ca99151e151a078c0dd01e22082233c8210fda18b45b08466969702dc2d285e6960724d458144e5977a13943d446e98e021ba21b7c85506de318c0e5442193b61082595c86716551db631c896312bd00de3fc8819006e1db240ac3b90ffe206201fc0d9007e205257acac703fa2bd40ff4b2b8e5a2c5a43cc877060e2cac43c8b1690ef276c43b8a2896570c1c1eb8a2695cf1d545f2817a8eeb1dd45734b29857215324d6c92112460f4418389ac9643246432e4ac184522b246978ac08b3f0a4c2cf4b1f938621745ce4b1b9206310a579c23117e92b7641983748f1b351432a8be68b0b157c2ab878c88cb11942c24a8389f213fc56c46178d22185a53ec8e706f929760dd868917e91a564458694867f291c19f46c5900e19043624a4d93b228765238a1e842f085c13e49b7817602dc4ec8a47136d085e40382168cbb2a3c1178b710cb92866387868290e72bac2ba8e788e5724644dd89a310e619b44c945e78e56179a4f6cac517b6204c3e58ac681e703cc07c83ae939b1b7426748ab905622aa4e0c6611041251e4f282c10bf61b9a499c935158913ae52684ea8b07270c5da45718b060a6a275c9cd09d50a6e22d829a870f0e1c3ae8ac8870f28745658571070e0dfc53545718e5a2b1c5628bdb09c2244c565893314361ccc398880b12c2269421985708e4f1584393480b8abe155c40549398ace170a499c72d158a2f6c563828f0035244e562816f0406077a484c05d037518c630e863105f1007e00f8019160e24345f683e2920b162c2d9427f8fe61f8413f48b188ba2e42174c2e91a0e03545258ce119be2c8468444f3946e13ca027c5f1009d21464288ac6915f169458f47238e462b22435c903182d21263ba8b2888d322c44994269854e09a219cc33908d120560088b7a836306c452e48038672316a063c0c5018d042e0858ac48f93266465e47799206317a35fc0c10d7d132605b84c88dcf02dc43546a993822b1a338c7631635197e48189388027003c00945b1863a197a163c2c71595132e3ff8c0a8843241450c441b920e2a0a1cdc08f15b902261cd823301ae022214bc297175d0dee4918778865729f456240db8662036a193c91309950c8653b87c885cf2424173422f96562b3a109c01d003205ea0fac021003e05ea012c025084207d40128ac70842108c43d89d9042621ec11789d91386291c50f8adf0e660f445ce4213876625b40ce884883eb2f4c5664091938a29142754085947e2052040c69b0fe6251a012c22f0842108c43d8081039a009419883271bee192470587651e222b1c5238085148e2b7c4e18229159e0f445ce4085884a2b3c56489d918e6287c1de8ed51dd207d2040c421083622ec0488363045e22ec042832b064237dc705808108321044210841b084621ec2d889d91dd22b1c5238b511daa19243b28f110ce200043b2837b0e621ccc153867b053a0f4410982f90c7a22ba338cb75173e07d22d8c22f148e21ec4ec8a1e8a5308ac33941f5959615d47238cf5158e2b1410582e9001633845258cfd189634fc3a88bdb1ade2dd43388b4b0b2a129479e85bf181a2b2469787f30efa396c2d488c31346198c2b6878306160bd440e8c5d149237fc2b981f51c262f746248e6713d2309a1bdcac900021d9433d89c3176a2b2c1d7837b0a5227642a18923054e291c50f43358f8e077a117cac70842108c19a83370d520cdc19a84210b6208bc56646a99176224a2d8c337066a22ec563887b0d52074c566847502aa2b144e185b11919084e1e882128d530cbc20d842310f61e8405686e7053a1aa238dc5690ac62d72354c1cf138619ec4f68acb0e362bcc56489a3173a31743f089210d3e0c040e086d70daa323c40186a906fa2384472861f0255323e564873116f932361e88b9c83b3076456245dd9532177221cc439159d30667828f3d1831322e2c78c9a990b11c44114c7d8d12208a35fcac5060e28d435f4c77826e31da5b2c43108522d7208fc88b06ea221c08f4abf85de0eba454c8a91591181e56382b10c0d1bfe55f80ed01de2c2434487cc8d7f1bfc35f408d959610cc04683ae9153189c32c486b90d60a9c5b244c9948e13220c9c193031e22a2154cac7036a14041558850828f0aa40a3800690a311ac0fe806310a131ce4ec8a24804f07f401382c2974b19ec4e180de962f2e9451141f78f162c5c0fb4c6d85722bc444d447b88f606ea632cacf072a31b260dc87b18352896523887116a1265e4e7845d13151b865648acb14f2208431686e10cda19a451247798ef2265a62ec9a312950de6567876315220de262dc46905e92de656682ed16f129ee53d8ac8988f26d456d43dd96b60f72615c70f0499301e2fe88d2980726c4398873307a12fde1bb81c107a2))) (q (ReplayFast.packedGroup 6 0xa9c38c863b0272140c3d88acb0f7a0e6c06340cd8572253401e80cd0e062b2c5358a5707a21af428187b10f7a0e6c06383d7159a204c4f6880b153e1f1a0b9c7651961031e31087e1158e268c06381cb000a1f1c57a824b02ba2b3209fc9c3107e2f3446940cf8612180a052c48f0926077a04acac91152177442340838cde26ec52c4021814a04ea00ec53b0a46020c04a8295027a16a4606812118d60c2462b89a3158a2b1c067887b007a19840cf89df09a6270c2fa8b1f148e104456a8355027e008400e89f9159504fe562852d075e1f1c08b81dc812b0ae423b8acc81072b140418095057203345a68c0d0b5104f66b78ac105e9033643d8121061231ac62b80cf158d025604a8c6b02422d3460685a8812b020c15c8ac5052a16a4606830918ae2b1c067803d00ca067c29b86850f1a14bc29d80cd00420254563808300da277c3b282290562096454b8a8d0e1e0b0c52384c7145228dc0ed848d08fe05cc0bc8482819b2b1414a85a9181a0c2462b803d158e01940cf808300da033429b86850f1a08a41588259027a2b1c1588ac5019e00f4032819f027e02943e381e3158a1f1c04181830316061417b848111a211fc2de82d8827f277c1618a47098e28a451b81db091a2b3209ec13b027a04fc3e381e303fd025e4818ad6812b025404b83e88f1b1e340908c6b08ba12423f2ccfd18951e365a68c0d0b510c2e560830a8b532b2469785a904521e323eecacb01c62a6a0ccc99d0cd22182015c383005506560cc8195032e2b6a3ebc911072a1c4a3e9c22913ad1f3e3b18ac88a1b16e428647af959e1624561403990ba00e20c4c5ef03111e9e4338ac5146a042a3cec99d16d11dd66a88d66829b382c3248c508217268c2f7814d02162c123b9c45507d62f023acc75915cd1cd65628207008e16f238cc7e110920dee310837a80572b2c1d281c700562a82126c7dd1055092e54c870f04960932170c2ff05c105fe0bf820315e91b3e42f8ca28d33243c38c468f8bf229f232ec65d159d19f650d84ca86271f941894105820a2372189c72d062518a656285ef0d9d0b9e54b82e7081503ae31480ea8b8f0a9c2e346458e1e2bd231ec98b171e2622312c9bf03522b422e3ca47190d01362e380ef009a03b457c8acf0c4a1ccc39883d1167918de22c8c348c4b171c077804d01da2be456786890b9721c452645c78cfa268c5f44279958a13bc13c8ac488472b2c1d28aa0881f2b1c1d2802700c213fc1068a1484f31f643e583a5008e204a026c04d084609e21e2c9ab07890afe1bb81c1107e1bcc4408c1084f7278441f862484f3268c33e816684e7072c17788f884d331d4567425d946a2caa026c04d159609ec139825d159e155c2a4425d84ba1dac564425d84ba09a442f8517009a2b2c13c82730cfa0dfc2e385cb0f9e1cb45638ac5081e2c243e68845148e13ac60888e111ca2b244ec83210c421a7c4a285b90076281c15f45cb93b2097413485c70a2e0134565837f10be09e4139867d0c7a172c31b463d96121f344228a4714563044445888715921f8431086968b97103c56345c7958e251c28b827904e6171c3e9872d0e620a9c5628001161205545fa8a910e1e26f43d387af142e172a2e3c67d0b8e1dd22e5c83f0f39171e3f08ac8881f2fd40aa8a91185509a612e867d01ba2fa44d88c0310e22c1c491892113b2291c5158871009a2b2c44c888704d230440e988450f9a11f212ec25d15910d2e106885080f7155c1c1807a859f137c28084d884bb171c026840f15222b1c13982790c6e27643f0867d059e037434f862102aa21243b987ff17ea1c3c0e98bad0c4e172c3b589a3103209741a584ef0396064c41a89f68b8f219c2e346378ee62b122e5c7e1059e28dc51a8b8304ba171a207c40f1595097606e8ac5009a2b2c13c867d04ba13044d18b090d3205b42e545c78fc229a44918921109101ee2b3854c80eb01ec03a8af4859f0b3c2e38a351589171e56489d915220b3c36886d3009a2b2c13c82730cfa1dac3f08ac708d218dc58482e50ed6171c614463797ea055438787ff0eea283c41644698ed6295c4d186ad08d22df22e3c39916d9103e2608b08859f0b3c2078ac704f6208c4388b16881f2b1c3eb87d3081e0b3c36886d3009a2b2c13c827309822c240aa8bf50e1e2a444ec8a47105916ee176864489830b941c944bb95960dfc3e1440f859e09ec33e840e88d31ccc39883d109821c4c35285bb10d1103e4d188670b4616741538ac710462c5a167c7731589083e41f851b097506a6310863c82cf217420741438406204a083c4df01461362026c68f04f219f412e8b7f009a2b24167873d0e6903ae36889630c6d013613d804d01d609cc5e9404d81d609ec13988f1168e1a3c13d8ac90c5a1f8413c82730cfa097402680bd018221242a4855f135627042e2810702e21cd2026c7ff0d1e2dfc13d80eb15921d743f0862d0286211c13c82730cfa09740b3816d17ea1c3c126804c82cf1a3c5a3827b01d62b243ae87e10c5a09cc33e825d161200044d589c1041e30140e08719122a15242af85c5158e05c408381d8809b18b43f089ab1382083c4a58b7b175a01340e081cb146e20a42348a6102ce06a45ea85490abe171a075c68f0cfa2b244ce87e1150a24bc2bc80eb0e622e225bfc68f158a27045644b7b980a) (q (ReplayFast.packedGroup 6 0x8e62c78099158a0cbc07780ed18fa2b1a091c1bf13b20894113812301de2ac41b28aca8247089c112876501322b14645858f037e06ac078832f0b2a1fcc0918ab1158e140403481151619048e5648ac503562b2c53c862d121a267440d815106b605c42dc8663010104560e2846a813303c404c810b158d032e2c78569055e13f414d409988e6032c1cb81bd08ea2c244ef80991596163c56382ab126a0d9413e40cb81322b2c4ce84750b1e0cbc2398b09019616bc16881cd053a06fc04c8ac90b222b2c564847113be0ef2065c29d037e0264565858f08e611d4584890d08e2277c4d780cb0eca2c8c1138ac9037a29e41ad812304720a743f9811507c2054458a42398fee0a02065c0cb05562b1a065c47308ea2c242c7893509aa09f204ccac90a6e26f41bf8b33037e163c22c832f0fda14544ef84751612109c4d784310bde131434481bd00be198c4998aab053a1b645638501055601a423085a101320b0c038834b12ea071c57f823901951456078810b158d13161cb829d0d2e261454885f282170cbc28081b881e3163c2708b4309ba2b1408580ef01ba03b44d184c516660dfc55881bd159203c4498829d158e140415587f508c20d2c24b84990761131608584e1158a2b2c0788ac88217163c197810b134a266428a85ae89871dec44944258b4a0f140e0410b89c22b140df858f1592274c56484e1158a137c26e8a37037e163c22c84c5098627644338ac70556118408584251269042e35f86e106fe14dc1a58bc10cc61fb42f781890c4e2114085894b0396285c28d49d3926214dc4ec8ac70dc32b2c3708365160506fe567856718c9017e0df805e9397198c4d1898a9383268c5b349bd845218c24d8c58b08e213621b2c76504520ef4564427782e22b342ab827681330bf41b28099178126262db8b5086130c245d48cf5019d258e07482b104f925264a48ac8929b30dc67a8c54929319545d349478b1e10321a5c34b158d24fe563806b056201c21f6cc6b13ea182a1a5c3f107da0d2a499c433135e24c2497c9b5132a264a285c61f0a161aaa48acc37116e191a1fdcacb06fe25821fac7c707ea0fec5ae448f958e0ac4247490f816e2f345f948f9819e30da451c5ef1346228a017cacb06fe24fc3e1802f038d02765e2807901391d3e6a68164824304845d48cf518a91a0e3088c3b0d06337a1f4c74f07d10b2639187490ea21dd416441db83b62b1a085c10b158900ae0158aca847720d411d48d59c5e2f72469ce2f18111dfe717877e915338b460440cd96720332450cb391c31226652480cc85d3292470c400b85d2002a06ac0d51a791d2606a8d3e8e470354005464793a6191a308c9d31a750c261848610898f0c243a4412182421842021c19d00850c762c684c6827f030409f42cf863a0b3a1aec3bf06b90ce619c872286bf2cdc1af488b96122fe2255c4df095514de19785368aab243460f44658aaa2b1a16cc67505b10eb653c83ac86330c645b042b7856e1192362c47915e50c7e15886c4807f0c7c01f46e781722d2a35fcb21159d007e48c801e87030e0456745f38be62b3a0b9c44102e510864328420899302e426441af81761b9a05ec0bd0d7d004e0d7801286c308b41b04881937e2ae44c9487581c60f8a430c85d13950e3e33d876b071e21840488c4690c32b6c226c995089921461e88b1e909302340dd484790ce268c1e8871287d31d441f442c9989a0b221f4c3e90591210651a886714411c7e43a871e906b04843a4471f8bf61c7a3bacd450caa1dd2075c7b901d50e064ec8a0285c30e04170482d965a28aa415cc6f006d20a64d585e500a1206e564862d14f5050626b81409017268c337863c8d8f1b1c562478d880e2b6c52188dc83ef2b1c403870f03ed1dee4118932873b0e7456545078cd6141c46a83d8895728dc2708b8709550e761f68a9e834f069c52e438d921a0e7204fc08b013e0e341138af68eef26844c546b995960e0c4fc469d9cb627a2082c10511a51a163ae87ff0ff11a0e1058ac68c63162c55a4605959e0e542c487048c072b845838ace8beb19fc337827c8b8f2b3c1ca8b00812714b404983ae8b7b2a5c52945b584ca16ba2d4cac703fe206c0fe459d863a06d4167455580d612c229dcacf0faa2e5459245378b1e296a278c9490d39134e36a87e914a9131e22f80e90716109a249ca3f145a28aa247cac700d61a0a22bc9af085e2fa21aac98306a9051e4388456806300c40a3448195961204051448385de2282240c2ef0b690f260ce83c888ff157c37643e9918631320bfcac7033a05fa1d9ca3b07650e6e05d80b70b8d0c361928c1a85ef270c51e42f593461672173ca910ec6276448d860485b3248c3184265809a2b320f1ca9913f5076e0bf856703b5077e282868083b70e0c4ba41a382fe2b1a0cfc70f16e1062e4208bb882e70a442bd84f10aa904e6567830d13be11c450e40cd8eee1dec5ef8e16803b00746358121169a30342d440c79a5e230a04ac85f10861084173401d90e20a54564813d003a1ffc3b28cb1148e08a439983b9148e1ffc28182cd0c761ae435e81c1107e234a00ecac9052a16a4606830918ae04f43ff8661158e007456287650fc22c9c04a87ff0eca2b844b38cb10cc221a45a4409582e6068c3988733045209641328095019a1ffc56381a30002) (ReplayFast.packedGroup 6 0x5a1fbc93907ee0fd22c8cac50fc6204a126c76b049911364da844c8adf0bbc5d545638c920e82294c54b148e14a22a6c54b148e14a654c8814870330dc1c0450f9bee2d3c30988d2815b02b457544ab9596391c2ba8bc2871f34bc287430b95960e0c221804909de0d2c00d89b2818f1d24063830a87032f1c51843459626094e79f8c2481172ae404540f581f603d43ed424b86ae08ac5c0400b8ffe002c2fd83570a5107761158c0e801719bc0058acf0ed61ffc3f087db01f61cc456783d1070105865488036823b2b3c36b86d50a1503f62f88812801719bc2a6858d0015022e31981c080171534125875d15960e0c3ff8acd16ae17e4342800b08e203f4566800b08e21ffc125875d0bf21a145ab854d153220640458c7081fb152c47e81cb011720e4523867d0d9e19ac08589a3031e12aa005c24b148e217c5658383011614245148a3519c2292c14a87490eea1ffc562819d159a01347888d450caa33d400587570bf21a142b98b570bf6155c76a854d0eba19242ba8e471dd217f44d1838f06ae00e44c98e5b1e7e171c0ae8231046600741858af9067603342b687830f2237dc6ff83ab1cce39f418a886f154e0d1434e8c491c26382c45f805b109e03f45c68161113d022e566824b0ffe217c52386850bf217ec2a6875d15960e0c2fe8a990aca158440c803718e2232c1d7805b1346001418983d708162b1408e8a29033a1c3c51b86c5086a15dc2f881dd0f962d943e383b50b6a022c45e41dd83fe094c0ee454d90ba122a2a1c1631291092e566824b159608a4318424b8496163442f848a84972b2c56685570452217c2b789b7071a00e20ddc9811889016e1c187e10cce09940e783af14760c4c56281bb0d8a016c12587c08377073c0dd800d117a036c58686210be2268c34b45419a5e30da28dcb8d07c1145654b8818871f19bc1ab8cb101f60e3a16ac843148e27f40a582d48a0f11c408344c18caa05921abc7670e6232c21a7c32f0b12321203ccacd1596155c27782ed085e0d2c260831b00f20d5c04e8047069d0e7e56589ab05de0e7c4a044fd9892234a193c66f064d135652383d71455133e4d184c590ce2202261c8671015130617685570a590eae6ff83aa8943291c4c444739876058a234c6c118d51186562861b07cb012434f43af88ee13021d5c8a101210e9e6978c36871f2ae411c438d948e2b7a1c2ca670ded0d961b684d886972b2c1768557076d0cde43e889c86572b2c1768557075d00e64d183d100710c9e48c823885a7277c5ed84d5143d0b464868a72859f1b742b986e5099d0abe56284e112250aa65238052851315842a8854484f71dd469888c284df11c4167423d870624120fec58d12c5003e41f885b001e291c608400f801e2b345648327159626f447288e311c2239c54887630bb231c44028b5f0ffa093c30f83750c4e0aea007c1fd064e2b2c1c5885b159a11c4563883f0b162b140d08a471822003c13d8ac5047a2b3452381a1107e00044bd870f04dd09ee1448ac5159a0c9c5658557071611c4000892104f622d44244289924223844738acd064e2b2c2ab885b13c220fc00086f304f621fc44184a115920a241f086270396283415c854d153227f2144c2b904fd09be3628b08847b2b341938acb0aae216c23889e1107e0004379827b10fe22d4445400f948e0004007833716122b3423884e1064e2b2c41f81a113c20174283423993462182110c8070ffe09f20feca4710da02ec05f80c117ee0f4441f8c1110fe1c4a0fbc5971dea1b32091c55716510456488890d0a81043e4d2842f131d03c652286a281971eb40fb87aa815b396c087409f862e021c3bf40998eb230da048c3a111aa021e5ef8e1280ef00fc0dd402388da099403b8b23044e08940118ac90eca08a429d8acb15621a4402f8acf04de2b1c2808069161a276403882c30fc216fc1d2823f047a0f8c301843914ee021c1c382d30ff60242043c67b08d217c44d184f080ef2b1c03b8acb010e277c1c68265098619ec327408780ee2b2c56482650faa11c41c68ac7098619ec32740778cf601dc0438bcb04ca0e1438e829d15921f8401184690d3d01de5998265037a01dc34881bb01322ccc03b81bb039a06f40118ac917961dac5638501055601a44ec82c30e1e0eac1e8898681332b145638501055601a4586811505110246048886709260e3a03bcb33037a008c5648bcb0ed626f4007847500ee1f7c563850105561fd40c081550d1a05c40fe85fd043a1b9c5c284390d1629d44da89c50b4e1cb4363407788ea2b140aa8ac680472b2401182390a6e0cbc091858f06fe16d40df8099158a26f44ec81ab019603c43f086bf055210a421889af06fe2b1422c80ad072e027c26283a70be22f041f2807703ba0bf42b1822085530aa411c89bd065e11640df812304ca0dfc2c7809913b21afc011805f158a06ac5638501055601a4195867705110aa663e8ac6804708e419781230b1e0dfc2da8459037e26f404c8ac513b22b2435f8023072e027c1d38bc105fa2b1c3e382a880470cbc091858f01322b1412981ab055e0b4401181c509610b4613281b3158d0abe63e8ac684732b241978123159626740df890d01322b144ec81ab01e21dac53c88f70a86028c4d841238b1e048c11c8893158d0a6e5648acb0c5a29e42f585e51001))))) (q (q (q (ReplayFast.packedGroup 6 0x1246257846b9dd21e5a22dcedd0721113670586490ef911163c98b13066a2f3c1fdc3051e120fea21dc793179e0cd4784830f07f7183419842b58ab239ec15a43f59cf20ad21a1ce7906850f0e3a58f06877f165c3ca43b98b2e3bda1cdcaa70f290e465538ef6871f39a473f438d9cce1e221c3ce671cfd0d8e391875686b31c8c3a843359e7a1d0a199cf3d0e8d0cc679e874486173cfc3a142f99e7e1d1a173cf3f0e890b8614e82f885bf2a945634077877e01da123caf5048d0b6633184ce8317062c0e041fb88d607ea167c00d0f210a6e5a9829a859b0b9c56742598ad20962144c383051102e605c890e854b15f4152405f8666017a15ec76f05b106960d286c4807f003401f42af86121842132c105030e072a12fc2eb066908ee11d8c4a84bb15b43c3414d9bee0532126ca970a2a2b720fdc1fb07461c3c40387a8848f07fc5238c06813b02741a5406180c207fa08fcd450caa1d3a07ac7e1035e1ffc07a4035939a1b7c1674023823e00d401189df1406248438c4035804600d42388acc823f00d40118acf08e22b3203bc2e100ed031e03281ac809b038c13240238cde008a021c9c3176a2b2c10c8b3b119d008e06387090046031c566803504be270c5da8acb04322cec46789bd048e21c4275876b009a06d456282af09c2010c3e1855b0fce248c490811f158a1e9427082a5036a0974012845b089e0b7c5ae8ca91175047e3bb811e848f008c01a80c70b162b34275858f13862174345877705ee248408fc76b0a760e1c4ec824d048d008e01a8acd04be008c52388711386031c58f85131242002c08f42a589ba1574222859e84bf097c38480c684cb10ec1a5425f84be031c60184ca84bf2b14566803509c2042c52380c715221dac40a411f835e27643f0892312fe0f44153837d059a047c51540c7818e2b3c01a858b06c621c43378b48818f031c462424b836a140419989b0818f031c3ae8035159e162c56681b5158a0abc270824b159600e41348383011208c430b854c818f21c412f800b0cde0f4c2f38621018d097e1858acb006a2b34567858b04d22b1427082310466185c1c1875d0a5109761bf802512b1096615e8570848f1dac43382a7089a124c2854219934a10cc0b341db9bee382c324864c83472b2c2b5896512c105366ff814c82fb2b3c1c1854a82cb34bc2a140c78e5a28d426a40a7934a265a02dc03f06b900d612e803480732b141478acb0706155c1ce88d0806b00d40d18acc806b1f8402d80c705562b140bf8265033a00e4567822902fa2b2c1c18567014e2b346328547092216042bd825f03b6059440985f1006a0f0c5768a5083bb26d44ca898a8347031c02d8ac500722b3c0be8acb0cf60e0c2ab839d0ace029c10c828f119a244c0d184e709da0a9415e824710e9021e72d808682cb081c0b2417d959a00e4567805b0ace31940be416587ea170a046c9cf08b2037a02dcacd00b6219c245405b958a016c0638039159e163406d808d10ce15e433d87ff0eba291c4e1838d03ba1ccc1cd85fb0bb617845d9883913de31c202dc35919c2315c18486551a8a2b141058cf5019e30ec6a6816519063b5402d416599c2315c0678ac50416150202dc30b159615d472d8e4719c2292c62b83090e921dd439186551a8a1d5c562820b19ea033c61d8d4d02ca0cec063826507220d546fb88990ada1e0c3ae87ff0d0a00e4567867b18ba268c433800b1dd232c4399835713ea067479f8f111bfe0eac73385bb148e270c1c7833100b609641fd81c0866309941aa83af0d0a1ffc3ae862f00b60cc40e08b8d09e20ee42bb438f8caa3514635838e8b772d3c62e85730c350fee41f88f1182a237a1dcc6a70a050e4601c8acf0b1a0d66433848a811b2b3c565855707062b140ce828f0036036c1d7843305720fec1348b9b0fb212240464335891a122419a435588b20c6c5c8430b89961ccc3ff83570fc219ec3ae857916aa08ac4ce8869054e0f5c3698993104e215435287b0810f0e440438e66827f396c3c487831cce15d472283aa810f22a404388d2818f031c01c8acf0ace2b3463288710915031e12e8acd0072171c30f830b027e3b543248df71dd2391c567858d0aea351432a8ce114961c8c3ab8ac50416291c7058f111cb633d414a87490eea031c3b88c570efa033c2b68c3b0f0635340b28bb10742399c69780cf0c9237dc72386551a8a382c79f8c37190637fc7098c490c363bf477f8a0d077104fe567858d009a21c42ab800b158a06741ca8a470b7609e412c8b0f0a8e2f541dd8479172227fc1cd81cf071a070409f430b959a171c01c8acf0c3e155c1ca8354818f391c567858d10e22b141478433033a15d46708a4b072a291c7058f3f1e22396c2ab830b0036233c3e185911dd237dc3248961187a1f8c01e87711daa1df4009816f130215b4514878306b200740638dff0ac6384c7338c490c350d56523875d0ce620541aa8a990a89187e565824a8c37396c727839118610ff600d8ac508060ff45f885990f8e244c4738813146e212a2e3c87109150c2e562819d051e0c2a125c7ff09961ccc12545639c1632642b140a7814e0fc41f145b5807e2b2c221838306ba004c304414b91b227f44f9814b023d00e643889b7148e2b7c01c45a7917a24222d2ce011c26298a2cac6491165005e5658ac50092) (q (ReplayFast.packedGroup 6 0xbdc5d1822317ee20fc24a887f11be17e435a8c70808b291c00c87631522276463989c3001e2024183863b057a093c3674019959a291c07a8acb0512023c2c080f102ba2a64774858d1d0a162c788857b00ba246c2ba8e470c2235bc51a8867079a165c43c887714521cbc76a81cf0cea18ec3b08cf50fca1d241648775189a006407a8d6f0c222b2c14480f119ea1f943a48775189a0b240ae8a991dd2155c1c185751c8e07543dc899f011603dc5a0870f1cb62bd41068a9b05da37dc44c856d0f061b2c3c9830b060a0b9c3068f09179e2c4c45683ab192234bc69c4019808a37dc44c856d00c600643c386cb0f260c2c18282e70c1a3c245e78b13115a396c4df85ba80332b2c2ab83830031018e6fb83ab192234bc69c40459596155c1c185b508860bb40318369008a0d2c10681fb00fa13ec0ac87dc80333bf477f86f50ae612dc00c88cf0bda1ae44d2848281e3341c6848215022d023e0478acc81a320144e280f0811f03d43088acb1a5e03543ba8d450caa0d8c6b78c4d0676017448d83830aea391c134815d0aae3ba4118823300b62a641ce860b1bee3a1444c856d1daa02fc72d87830d96023c06880d904c209ac23e8c6b15620b947888a9b07e205ec07f8ed51c8e03543ba8d450caa0d8c6b78c4d067637dc44c856d159615d43c186cb0eca267c3878cf516e21f9466f813d18aa0eac6ff8c37031503fe37a87930219023e76a80f5159609a4118805d0466182c7428e470c2234bc06a87751a8a19541b18d6f189a0cec02d8df7113215b42ba891b02ba02fc72d87830d96291c4338a350aca3ba42ab82890706023c56580f500b628d411882330c163a146fb83830aae0e7454c87651dd215d47238611036a06dc51d8f11144e0b9454d83c707e2396c0bd87830d9603dc3c9830b061e0b9c3068f09179e2c4c45683ab027a33d43f2408f851a03fc07a828d0aca2a643b28acb0aae0e0c3dc87f91662023c14984fb0e4e1f74071896f08aa0b941da82b9022604040d9835108dd03fe04e81170f26043434882a5156213dc0d987270fba038c4b7804b08aa0bbc1da88a501fe0dc20c5c8ad178e2c4c5a788ed095d043656585751c8e3c44185830f05ce18347848bcf162622b41d5813d19ea1f9205fc7651596155c1c18641078e2a6c17282b9039a043405f83d6822f2b2c1c1821303ea086c4b78608821b219c32083c7017e062c54d409d813a2b2a07bceff0dea27ac4cf409d895a1bd44b788ce811f1d9456585570706201c5af8b310f560a4c387878b15ea01a410684d50571017648d8acb148e01742c5858d138621c45a88acd13b605744ab8ba31532262c3478a35134215a40ee803710f21ff44028b5f021a173c12787ab0d9e27c404e878d032e0aea02ecacd10e2270c56580f5148e0a2448d838304d205742ab8765046208cc54c856500ba276c4ab80f7123601744ed89571596057454c8269046608c43b28871148e0e0c221834b077610dc4e1808f131503de3478a35006e1ff44028b5f049e1b3c3dc899f13e2237405c8c0111ca238c57d861d0cb60aec1f98197032a2a6c1c482ef05ca1bdc23e8a3b13161cec146844f1445027631a87b90ff2267c32d89f11801023e4e1868f1112268401b88dd100a2d7c4f885cf0f55017656583830aae0e7407a815d0aca2a6413482310eca21c44e18e470c2234bc06a87751a8a19541b18d6f189a0cec226856d148e15d40c387591daa045c56583830a2603dc565815d0706110c1a583c10a26023c1768269046608c44388a4716a206d41b6809d00ba11ea08bc1db0d1e1e1c42a8037100e2d7c67a87ab0fca1c3c09e814d1c9e1e3c18a811701ba09ac23e8e8505ca2c4c54d83c70782396c16d8e6315de13342574117959628d42ab8383046e06d408b8b30846f28d4523874d046e045c598444f854a0e0c21987a112d2113c54189b089b7145476e8a710bad10de06e8436899b3c4415284cd17d5113e26d88fb089e10b2170c3f903e6170202dc2330462016a05fc675017e2ae461c82e115391846525883519be215c635453b8a760c22305c8bd14b51806788860c8bcf21c450e44e58e16093c3b284e48bc316344df8b1a8bb73c242eb45c78cfe255c598870d0f51170e2c68c528b771a2c1e6872f1571167e2ab8c7e8b2f06d40db8b168afb198c52b44518bae1452059c0b308a210b22b8c69110450e0630583808ad719e452745698ec21d7c4a7855d860e17ec457451585f2145218fc9c90cf217ec18f4437886e27fc213455b93361fbc35b43cd946a219c1e6454d908626ec3b645419dd22f3a275c343095d10263db8706880b192445442b789fe0ada08dc40508122b6208bc11b022e2afc30044c58e720d0a1a9cb1315de0d4c633879309d512be76a84ae888b3b542a043578d96111207ac9a30ffe1d74330802306ae03d4262425f84be2b120c5c2ef03150fee19a83fa86e30dc42374541872223d430682e709231244182409d959a11c456585570886137c176809c8a7722dc3f2452985ce1bd455e44cf8616133a28ac2e7061d13b61c68e630d960e3c27645139596110c195450b824222dc11d44ed8f262c4c4d344af9dba12ba1a2c783115a1b2c1a244eb86163c24267c4cf061d13561728a9a899f18341734445915a1112257ced5072223d430682e7061e) (ReplayFast.packedGroup 6 0x39c446489791256075c4898a3714c1007e00f858d002e270c33180de803f21c400b8555003e005c4cc87d6803f2b3400b801f01ba19fc4cc8be8803f006456280f5033a0c0c3b2828f0fa62cc402185ab0ff208c411985711e22005c159828d1ade1844670885718d6048416487490eea313400f8df7113234bc69c8c911bfe228404f8bfb00362b8c1fe89c30096157c2a985570a3a39141d08ed5005a2664481807d08422a5c32080f706e500b672d8ee9005a0d14742884f01b6116421682f309ce08241c9849b03c1012e00f80f500322b140ce8017051e0ff418187650fa62cc402185ab0ff208c411985711e2226642bc82b3051a35bc3088ce110ae31ac09082c90e921dd46268df7113234bc69c8c911bfe228404f8bfb0caa082c3828a991dd220641ba8ed5009635146358c3719ea3152025cbc7169e143c0258a470842210c18f840a8097396c043804b1d0a213c05980db03362d7417988130ade0e4a025c05b051e2cc4305804b1cb60d1477e8eff141603fa02dcb131c8a2f3c727805a805b291c77e8eff0ae6166c25b88e70bf211540168bba80b7398c01f404b9206263421086410b8d010e00b804301ba266433f8be880872b344e18017133203d400c8ac5051e1f4c0ce8303003a007c6fb8d6f0c22338442b8c6b02421d243ba8c4d1c162ec40a684051bfe34bc3b28b310b5619241648899062e19546a2820b00360ff43c38a470ff21a3c65180f10bfe01f454c8e5b010e05743828e451c9e3b54081831519420e6c0258f1109c2010c26c835f1d0a2bbc76e83b911ea11447828ee91de1012e25783430e7228c45e38c3719ea3152021cac5051e0674050825103da0bbc24d81ba807f1e1c57786cb1dba1e5c7788f0b099d007e00b89991386007c48883951321007e01f80171332007c02580dd0cfe2fa200fc03f003e010a01fc03f0032016c06b80771599016e07a8019158a0674181805b159901de588835c8097157c07a8019158a06744e1828f0fa6005c1818b310eca291c3fc8ca3159a1edc5f081710c5a1be2021c0f500322b140ce89c3002e266414787d310ae152438287651532291c068868f01e200dc31a862b0f72201c3fe8b311902057c4c8867f045617ec364837d025a1b6c44288e5163a1bba00fc9c3002e26641c180f500322b1414787d3033a152438287651532291c3478037100e2cc40af867f17d1005e43880f500322b140ce801f002e14e429e852515660c0c0478acc802f007c00b80d901ae2be4566401781ea027400f85210af616040258019158a06741468017159a2b2c1c18ac5051e067402187dd04be122403b409d803e027406b80d915f22b3204ec0f500322b14147804b003e067414685ab0e220acc1198523002e2b345658383158a0a5c0218af90fba00f4244848d03b1012e00f8019148e027402580d901ae2be4566409d93be2b2c1c18ac5051e06742c5852115aa2b3400d839d12261ae40e38077891a02244d48af88097391c705864901ea35bc308801919c22b1442b8c6b024216ac15587490eea31341598807033a0a344e1868f148e007c14787110eca00742918d2f0ff2158c00b82fb0ae637dc0eb8dff159a391c07a8d6f0c2200646708ac510ae31ac09082c90efa15b456585750f0e0e0c147819d0416006c23886091e223ba42198e8501e5007e00f858d0915010e00d8acb07062b1427d84e70412244c05288130c121ae428c804b134a0bbc474889e803f006400f8043159a03645658383158a0a3c0ce855702460b9403b404381ea00645628043033a14cc559801f0a3e2b34047cacb07062b14147819d003601dc172847d0026069430481e701f2204a03bc01b15960e0c0868ac48087007c00c8111159900e60ea899f0f8e191200fcacd01ea0064562828f0e221d943e98077011e14cc00c8ac5033a0a3c00d8a9115960e0c39e89130072068c00f80431242190c2e34077959a03d456582891c8e35bc308801919c22b1442b8c6b02421d2414787d30eea31341648711003a03342b685750466023c11880771bee0eac3058e850eca067459887f90b560acc1468ee9070605742b8809d1e223b541a28e5b017e277464440f39c263124727878f02060d4a047c0191596023c33f80f301ea023c4e1868f00322b1414787d3033a2a6408985330ec62acc4038a47006d03ce10c8acd01b22b2c1c18ac5051e06742ab839d0246164417280f282270064566811181b22b2c1c18ac5051e067400d855704d20ae4172810d81e6050c35c408f81ea0064562828f0fa606743888b3113861d94347810d01ea0064562828f0fa61c440ce8b3113861a3c047410d821a291c0b0410d9596057456641038caa351439f8a6f129a2f1a052c01b014a1ae2080c47d05e5005e5658383158a0a3c0ce8173002e0d1c27487dc81ff270c331811081ef171c08140f18d1e20ac651408f8eca2a64523803681173b547278e63194212bc5e783430f2e1ce41858a6f061e2f1c1738c370c1a084c408407d8c822a5c2724063937e240c39b405d952e153200cc0190af2249c43883070ad62bea022cf091c9e2f442284019959a291c00c89df08e221c45a84019959a03d4565801904522e5c2b38c7302b9006600c8acb008a276448d8a3510ce291c5158a290e5e14dc43383d10e261d8c54889d91386))) (q (ReplayFast.packedGroup 6 0xb842754211959220845628ac710ce03442bc819d0fe218b4388827f10522d541eb86d70daa02143dd875f087a0842132cac5017a17bc51a842484a7021c18a8c9d04a500fe72d803e82af055c28b4251958a0c1c3d341e3891e1af4361888e834708d4589415795922b2c0d186630b12268c563838b10ce055c1a78acc82af2b143f685ef146a062456687a70a1a16cc50d8a1702ae05140f141cf854e132a0d1cac904a21d8c19081cf158a276443380490cc60344042895d125e29d40d1426190be236a128c251039e2b1451a8acb0b1a2b345ea89df10ce291c51442598c42111a0e7c1cf0a2d094643389a3082d073e5668251158e0674565858d075e09940e78acb04b215d472d8e4704a235bc6fb8c57098e2b1c67a853b0e920d64252820b033a07f407c8c3b0c96313444c856d0f061634566855707062c3c1d78ed51e222b246488763152237fc1d588ad062a268c433866318ba09843f68049155606245ce86ad18e10986564866318ba268c32a8d450b1a2b2c7748ed50aea35bc7238df719c2087c5a78e4f1cc632845e7879704c23514670858d15962b3454887630caa3ba476a85751c8e03b40778b0915f22fd4387899f0ae63c242ea8f051de23b741a187391a5e02fa130c27f103a34bc2b980bf1e120982132c22d193d098639c85d5068623ca0e7cacb04b215d472d8e4704a235bc6fb8c57098e2b1c67a853b0e920d64252820b033a07f407c8c3b0c96313444c856d0f061634566855707062c3c4fa8c6b1daa3c4456481bf013a3514648827f0caa37fc1d581cf1a5e22b448a8315178e2d3c7278e63194212bc1a18739017e338448d84a084b309640cb425f8396189c1f042598b42163412c8acd037e2b1c1288ac915960e2c2c68acd0a8e2a6404e81b703fa09fc13e8807039e19043d48137137e0b6433180bb18f109665658acd17aa277c52386868287163415881fd0506050c56241cf8b1a2f5423c838b013a268c0e786210b3e22f428d4251959209440118ac684a3094412c89d9148e1a1a12cc7330e620b62128c4c3159a06fc564875d0996195c39982d8846f1cfc43942358aea1e3a111c5750f0d086e05f84c481ef393c731838f19420d2439c834301ed08664fa8c6b18ae34e42858ac6842b28140fbc5b9140e07da109cc5718d603e448a409185d20242104c4ff04b107ee16a8c890b6e09920fbca010b71022642f89a31386198c4c980f30112012201fce4f010e398c01f41f58da63162079c923163d00fe7748ed5159a2c4c5e7879701e600fa07ac45301e90186103806083db0d340e541eb948e078651a887881b70d0c06d41bb90ce28d445141b3833a0c6c03480ef1201068e33187eb15b5012651a80491081066e3318778832f26fc2be419590ca0f120c5c2b5068239142ba8342828728d40a141598b1605620bdc3cf07b615120b0ca37148e28a20afc9a30b46219c17a889082b311c42ce414390ce25b2090c89b10ce29a208bc0d506b1044e177829d12860ec207ac429084d01167748ed50c2601147748ed518ae184c6248e4f1cc62bbc76e8ef111ea114478283c31dfe1d045068a0b01ea1ce2022cc491dfa0112088c6690c45005e72d8e4f010e005a086c0630b71040e408860c820320f44af40bf98ae31ac05f40ff85e21ce207ccc5707d903de19e81f681eb07e417840f39cde39c4201830b12f214a418740dd8b4a393a00bce63002d036e76e80b681b30fe419e40d786ea22ac0e5408f9e12023a05fc9f505e102de1dc83bf07f502ce7058594814b1b4434f405b86663c1402d409d81da03bc5cd407792322aea00dc2a1096100360068acf0aaa00345678a9113b21d8c03b828f033a2b2c3558b6d0abe2b3439e804b0036244c4b084330a2d023e1cd8c1880972b3c4ec8a350095006672d8575003102264f289e70aba0b0203eca790ec62a441684077801a2b3c4ec8ac500ee248c4908307146a219c5238a2a80ef003456789d9152217ca02dc5d706620c12025c2cd1236291c05b872f105900b65678a930059012639489ac807b3b741dc88f50c1a0cc4248402d959e24642f9401f959e24644ec865c80331e0c1ab401799420c5421d400d90e2007c07a8019158a0a3c0ce800d05560ea406c80d715f22b32006cacd002e266420b80f50c2200646708ac510ae31ac090874906b235bc0248df7094a1dd462688990416007c23c847708fa16ac0068cf518aa30ec6488dff1142027c0ce828f0036080c5f882b300962cc400b85551dd211c478886551a8a16341ca85c303360404697876501b6254461b87f91c16053420c8bc71daa270c3248a47080a29bc34782fb0f0e3944385807d046a1e3c72d8643062a022c3498e44801b03d400c8ac5003e11e423b847d0b560acc00b85551dd211c4788819d051e006c02489990c22338442b8c6b02421d241ac8d6f1bee12943ba8c4d113219546a2820b007a0034119808905e6170c61e857b0bc23a1476a87131cb600b467a8c55187632446ff88a1013e04fc365879306160c14173860d1e122f3c58988ad0a1e2f1c6978c36807b2b14409803d15f1012656680f500322b140ce8049003e005c147847908ee204c23e85ab03d6016c64a8b8b082d016e23e858d059e32aa025c52f0a561c4200fc871003d010e1038203041208141fb402d9cde) (q (ReplayFast.packedGroup 6 0x2b24566885f0b1a03dc5268b7501de03b457c807a81ef0aac565862d1356243453c846706b62b142dc8a8b13ad02363b18a9118de23f2021c08300862b2404680c510be1d8c5488a47105502563688094813b2b1405e85cc811b02340218ac9158e16340da885f01061d8c4ec8a91148e061c2dc80951386328a04ac6270ff2201c1108cad050902360468095011a010c42f808315920b141608c8904c2291c20f82be812b010c264408d811a2b2c02186491c1635bc6fb8c57098e2b1c67a853b0e920d64252877d15921dd46268bb1062e391c0ed82231e22217c32a8d450106396c2ba8ee904c2293451a81b7158a33840fe81210416087c6358c91146227d40a68d2f01ed023642c80839592023404a808300462b1a04ac58d10be023408f8095159a149c238812b17a60272095c11f00862b24563808d0016025456684710eba149c565862d0fc204ac32c855f0a9102765648acb135618b43ae8a97013a093a095c3750bbe284445c4121958e315c2638cf50a7634bc69c4095823e02340218ac905ae2b345e9809500162b1a04aca4710861d742a38a9910be1f840d788b907aa025412689551596161409c8b0f0fa2052c514411f811a2b240118ac6822334bc46140d99a5e058a046c08d159a2b2406c84710b1609a40658aca81b3023456285ef15921fb44d1825903d5032e56287ed0bde268c12c862d0602099204ec54912b6254c23f408d90be122c04e804315922b34046884308e2162c523885f0a4e2b2c233897317fa30442fe8acb0a9206fc1ca855f151e0e7c32085d90142032c210894e813b2b3404684710b1609a456589ab159218b42a4855f0356217c5638a47013a1a843ad82b102421da43f987c90bea242c115811516b62d543868a990b8a253c09a88ff02550276566808d0356010c238858b10be2b1c77482691c8a382c3248d6f1bee315c2638d2f022e12943be856d1cb6035467a853b118631340ed838d176234e4609820b159626ac2a4855315923b5463580f913ea119c20b8ce1037e1ebc0b281411a8a15946ff814d146219540438e4f062a32747318bcf056a1e5c76e88f51de211447828a71095a0362046c85f091602342c6804310be2b34564839515862a645238843013a02340cd409d9596155c5ea809d161e0b4c51482d504fe2b1c4b18217106e30440c385b90c4e221c34a408d8b1a217c5668395148e02342ab809d0aea2c3c5a88ce11a5e04440a18ac68223396c0218e0b0c9235bc6fb8ac9159a06fc32a8c57098e35141b184a50efa0354184827b1a72047c5d88c911bfe027c3c18ed5029a021c18a858d1e2231ac4fa8647178e28c47288c9d1cc612bc1a187390cc60844723408d959a06fc565858d0cc60842022ce5b0aea23aa021c043159201140ab841b00462b1a022cac90086023456680450b1a2f4a046c4c300462b1a021c15713562b243168043158a1fb4088830104c9010e0ab8043025e010c2c68ac902ae011456683950ace074c1d787c1161202320e9c58d1356243456688f7011a03b40778af907262c241168ac6825f271c331408d85060aac56340438086055c0cd4043808a219c0978acd03a6162c788857b0b023b547428ac90caa159c6b781571bee315c2638ac719ea082c0ce82ab045a14ec3a48359094a3ba43318821011a33840678c3b0c96313444c81f110ce2b1c331808d10420aac0ce857b0b02162c3f885671356277c29a808500862bd412483e30496096c40985f103ba034426984f10f6a2b6c58e8a8912ee085410041f19692010c0b287210a8a2bd46ff8e451a5e157c12488a1013e0eac1ef813f05fe1b2c146863f178e07c45788c6b13ea135a0f8c66308020aac0ce88670ed218b4143824b0fe61f240f880848497198c200890b0556067443387f10c5a0a1c0ee80d10fe61f2439287b5129e2d620e9c5670a8e2d24331412f808a06fc566404582ae01144868ac914f22dba022cac902ae18b4566826b008a0f4c5628ac700460d3c2614045959a09ac238815713562b243318821158a138443380450c7a042c563404582ae2b243318821158a09ac2c58acd08e226ac2a482690abe0a3c76a8d6f18ae131c0ab8ac90cc6208467083090e9209ec6268d450caa0d8c6fb84a511322b3413584710b1609a4722856d1a5e34e4648813f158a219c2a48b490a8e15941498e850d9637fc4508ee90aa6157c72d87f1035618b45638cf50416304c0678c3715ca2f1c5a7808716262f3c3cb82970caa35bc6a28d2f1042338462b80cf158a082c61b8bc7159a11c42c58823065a13841258df7061234e46488dff0c5a074c37e8c6d18d631740978044852f1c0c21e87c90fd21d6c63580d105c20112147c64f12820a3a149c4e108e2042c563428f8356138405189b084d7055c564826b0cde2b1c32f802284d7055c331826b0b1a26ac0b3428d9cb63b5456680871c9e2c4c73184ed088a3bf477f8a0d096e2992135c1570336055c331826b0cc608440ab426b9356059a108cacd10ce2d242a385651cb6351462b84c7159219541b18df71ade12944108ce106121d2413d8c4d11322b143f88f111daa26ac5638cf5033a082c06789631826087c61d8c6b192227d40688dff1142027c5a7813f010e0c54108809d01da03bc2698e4515f2393c69785491cc620bc2a98c9d0e72) (ReplayFast.packedGroup 6 0x2344cf88450396010c4f98a110325023e1058acb0aea396c7238df718ae131c29d874906b2129413d8c4d113215b43c18ac90caa3514567832110ce268c63580f913ea3174068808d0d0604bc07b8c9119c237fc1d5821f115a18fc18a8e4f008a398c5e7808f1de23b741a187391a5e02fa06ccac50fda094204ecc5718d627d4323409599ea2b1c4fa82128123082c47c40499cb612aa021ca470cd5009e0218027159201240118ac680930c9c56740279592009c021801e805b2b3c160802c807700d427885eb029d009e0218acf0a2e025401d804900862b3c0138517007603a433185831c8e2b2c62e86491c1602546b78df718ae131c156858f1e2231cc5638cf519c20a5476a820b0792033c3a48d2f0fe630ec06c83e91186150c05284c10efa37fc0a685731762076c2b680871c9e088c18a804507360cd418283310c1a3c247748bce80932b140448bb7158d00ee0218acf163e2484079809d159a009c0218acf0e7a31ac3318583159615d47238b1f12422c1c04a8517004a270c62e89f510ba19247058e5b1ade37dc62b84c7158e33d4155819d0416142c07c8165145e34bc3a483e9118637fc0a687f305220a2c3be8c4d114202440438e4f014a15b41118e63008a15cc1a4803b08da08241418a4701de03b420a8ca30d1206e40aa84f916121bfc07182e5108a24ec1db80b90292157c5b986fa80772b3c7888c7319c23b540a08a310e72036a013c0430092268c56287ed0bde09645678acd012a198c557803b12620a7401385a304a1009e563846715962ccc1cb858f076603bc013403b959e2b1410e81e1017a276451a8a3f135a00ea0a7c4f10be215cc2ff8627040e2f8c34d410b959e2a443b186631346295c4be86c30d621af427885e5108e1c343d987810f0a1a6a024c517159a0254563816b18ae131c67a853b0e9235bc69783e91bee230c62688991a720aac0ce8a2f05160a443f98043159e05fc4ec820b0cc6116472d89a30ec62a442aa897d16da3b542f98acb1c8e157c2ba856d0f063ba40248ce1019e150c6ff83ab115a0c5408582ad015e03a403584130b0e04ec36c802f0d361aa40a7893b09f60fbc56c403b807617ca085cc5718d627d462e80a50ae61e4c5678f1100920cd4670830502820cc45a7810a82d7163c0b541818be2129a085ce4f0c1a01144464095808602540258ac4812b042c5638043033a0604567885d0ec6198c62e846d011a270c04a8a47101906060858043159e09845168169948e2b3c4ec8a91064221743b189a30cc631740688037137204745af8c8109e21794428410b8086042c0afcac50cc62abc36b86d5134617bc3f68259159e087451a811904a21c044f289210c5217cc3a9844882172b1c0218acf0ec6268c0ce810b056201ac548816919c210fc0e483c9145e19940af88671316078a0b4c043159e1d8c5488ac7033a042c0b481810335057e4ec815e8337078c2be41818b1e258a0b4c043159e1d8c54881811596391c0858f1110ce27640428ee90a2e010c5678a9113b217cc3b18bef12fa29d41908d6f18ae131c5638cf50a761d243ba8c4d0416033c61d8c911bee351432a8363094a22646ff88a1013e04fc76a85751cb60eac4568315056206744d18acd12c628bc4c284130afe161c0b487f305162d3c7278045179e1e5c19a83050662183478484ad01c624ec34d80d112890606567890d14f22764359410b80862b3c085808d0233198c62e89a310ce04ba085c043159a35bc62b84c7158e33d429d87490eea313410580f9187632446fb8d450caa0d8c25288991bfe228404f813f033627d46358ce102322d3c04381811daa2b3c5658e471c9e01141a48e5b1cc615d43318c5d13460c840688ee90a2e2f3c2708ac70416067467a86551a8a35bc08580f7011e3bc4697821b1db9066e0218acf0112010c567832110ce3c446b78c57098e2b1c67a853b0e921dd4626820b01f230ec6488df71a8a19541b184a5113237fc450809f027e198c62e89f518d61d8c72d89a319c204645a7808703022b2c72385751c9e398c022834912fa276454880d11daa29d404285f3128a248449184f10bca0704386899f0ae60e6c19a83050662183478483911dba0d0c39c8d2f105d060642c8ace82d70cbc4498a39104505a662b80cf041635bc1d38bc6804f2b2c1bf8689158e06d4155850113462ac40858931030205a40b5829d004e125c24c8bc882cb08ec61d8d6f1292200c66f80d9841603620abc6270da2214a0a5c30f186e0b9c5e3860d169e3c2472781a3179d050e6708558827304b454340a58c4e029209ac2b30d0104be2f787ed0312097a095c19d056207f42fa8b6881ef15cc31380f680f727d46358e5b1bee315c67a8213178e2d3c04383150f260c2c18782e70c1a3c245e78045193a393c417807b1c8d047e4d188a70cc6245c12841139616044c49840f79dfa00d424284870101020e218829111dd01ee2338ce08087145c041804315922b1c1938022808716340418ac9158e010c07b807b13c6224c3f98665159a26f4095407b958e01ec56640f780862b1c2c680831592047c07b89bd159904ae565862d1356243414d869680f7217c06282ab0b1a09845268a3516ea06dc562866501de03b41428af900f61fcc565862d1356243453c88291001047e56380430106)))) (q (q (ReplayFast.packedGroup 6 0x88c00c8027164e2b3c00d8f1118ba16842b9804506923b541cd8335060a0cc43068f091dd22f3a00cc01915922b1c011886713462adc0e780c1156e19bc0e780bb11010066564804f156e015c00c8ac50fda047a00cc663004e2b24565801b0032013c02a80571e22391c6b78df718ae131c6978117094a08a406a8775189a22642b68ac719ea14ec09e83ab159a168454b8ee91d0a088c76a86cb041606741588dff0caa35143b2864118ba093c01c81190f26338418580cf0295015e02780191596009c1148acd152e2b1c5648055056203a448e884f156e219c4d1806b0eca19043318c5d014a093c0e5883b075e0ae452381cd123e15dc205405580aa00640278ac5146a2b243f685ef004e08a43208765023205140ad8a970f5501560278197004e00645658ac7033a01546b78ac90452315c2638d2f01aa1dd46268df71c8e33d429d813d075637fc32a8d45012a2f1c5a78e4f046a013c32089f518d6045c25288990ada088c118823300363c443b2866318ba2b3454b8ed5062a015c774824f02321344670882f0e7e32845e7879706160c3c1d782e70b4e040a02bcacb075e2c2202ac5a1009f35bc5648027003208a462b84c71a5e03543ba8c4d1bee391c5638cf50a7604f41d58dff022e129444c856d0caa3514118823300363c445658e5b0aea01ec15889a310ce0224027808900362b2c013801900f615d46b78ac90452315c2638d2f01aa1dd46268df71c8e2b1c67a853b027a0eac72d8117094a22642b68dff0caa3514788820b1dd201cc742808f0c7e2f1c61b80cf19c23b541a28efd1dfe283408c404f958a337c2f787ed16160624067825905de00a40008acd1daa2bc451d83a91dd2013c742808f068a18fc77e8eff178e12d404c404f958e009c1198a3b04622bc415c806b056208a400d8acb109e0c742d380e70862013c02a805700b2061414f84f5053202d403f84f303fe01bc0c14073958e067415881df08c601ac1c182310466213c074831d01ea0a8c21882df016215442b083ef189e2dac17e82ff0f8e169c0ff81c700ea01cc1e540898036219c4d18ac90112006c5658027003201ec28b89d9158e06741c184630a662dac11882330a7a0ac40ef886700d6213c074831d01ea0a8c218816105be02c41f78c4f0e2e0bfc02185a707b1022656285ef0fda096401489e5148e2d4203dc01b1e22391c6b78df718ae131c01380191a5e045c2528ac9045203543ba8c4d113215b45638cf50a7604f41d58dff0caa351404a8bc7169e02240478e851596019c1118e4f008a0d2472d8e6313ea31ac2ba89a310ce198c62e80b7158e0674564866318ba006c0448e471ade37dc62b84c7004e00646978117094a08a406a8775189a22642b68acb19ea14ec09e83ab044637fc45086551a8a08c41198f11159a0ebc7748b090b4e17fc76a807a816f2b1466f812f095e1d5407f8342811f2b2c03382231c8e393c02283491cb62e84257408980360224563819d00362b241908019004e2b2c6b7822918ae131c69780d50eea31346fb8e4719ea14ec09e83ab00ce045c25288990ada088c6ff86551a8a02545e38b4f1c9e01141a48e5b1cc627d463585751e22268c3318ee9011a034408c8ce1105e1ce41a18c670f2e2b3401d8f090baa3c147788ed51db902260448ac48033268c00c8ac515921fb42f78259005202ec16640199592007c563802700322b2c591819d0a2e0dfc03440718da2053a00cc9a300322b3c5648919156e00b433689d080733bf477f80390ae500664d18e471ade37dc62b84c7158e33d429d874906b2129413d8c4d113215b476a801b1e222b2c5648071011e0314064857300322b1c03582b11ade131c67a853b0e920d64252827b189a22642b68e5b0aea1e0c32a8d450416067456780e91dd20a046978d39192237fc45080170c7e2f1c61b80cf19c2072421f40199d0a34bc69c8c9107563ba400c408f80e22b240858ac700e20ac47238d6f1bee315c2638cf50a761d241ac84a504f6313444c856d1cb62b2c2ba87831daa082c00d8f11159203a448e8d2f1a7232446ff88a11dd22b2432a8d451bee315c3318c5d023202946708573019e183c00b407195922b3c0468e471ade37dc62b84c7158e33d429d874906b2129413d8c4d113215b472d8acb0aea1e0c76a8ac913ea03e4635868319220eac03383151bfe19546a2820b033a2b3400d8acf06423c446978095178e198c08c8b4f19c2393c05f80451cc61ce41a180d11dba00ec05b4039896a00e2034c241048609145b883e280532b2405e8ac50fda31ec128401b80522b2c5668071158a009c593823104661a4459981bd159211c427b8ab10aae0e0c4d18ac70a0204d44388069136213740898ac707d60fbc106801a80e3009c1198231164e11c42b88ac680db198c27886a70d5e1ea2014c0290a2d019e72d8575115900a6014801f159100a6564802900462b1a02fc02716462b2405780670276247c36c84f080532b2c5668b33004e2b1c28081b5005222ec59180ef00be01a403882c3047e18da014cacf13b22b240138b351242248c4c280d9004e2b3c56385010b1e2b2c566832f036a276459a898515222b244338cf51dd235bc599845906fe268c76a8765104601b4584808f00d60ac449f860708ca286414083a5038a06c401483e718ba) (q (ReplayFast.packedGroup 6 0x8a462b84c71a5e03543ba8c4d176208646488dff029a021c3248117094a1df418b813f002e2c9c5658e470aea393c0228349159a3b540be8ee9179e1e5c54c8e5b00322b240138009045235bc6978219192205347278e63148e27d4635885f002e19546a28b270c92382c3b28df718ae268c56386631386082c4a580f1105618d40ab812d0232053c67a8ce11e120fd419e84da803716b45634017804e00245938ac90452005c4ec807d1596396c788801904c228d45628ce10aea35bc62b84c71a5e03543ba8c4d0c92382c6fb8117094a1df45d88317003a04fc76a8dff029a021c18a8e471c9e398c022801b13462b3442f8a4d0a7e14cc32a8d450eca2b1c67a820b0562033c61b8bc714621ce41a18edd077223d423585d50a22012474280e908ba24745b58ee91de23c1437a86270f720c0437b813310a1006e5648027001208a44ec807d1c8e3b5432a8d451a5e35bc00c86491c1637dc62b8c6b13ea2b1c67a820b056a0cf476e83b908d6144200bcac9002e276403e4017801200640078ac9002e2b142f787ed1346096401440179596009c0048017152214f429f8533046208cc5938509148e145c56382b1056e06ac3d080e908ba1f141518b6b08622b3427089b109f2038c38b804313e60f64387801a802f006442e89a30012003c013822915222b243b2808d163e198c4e180f314be252c523880d01a6189c2e4899e8013002400b8ac880132b3c0138ac90eca002453c890d087100260048acb1346396c2ba80191c8e35bc62b84c7004e34bc06a8ac719ea14ec4618c4d03b622b45678025081a33840678d39158a082c2a1814d1c9e01143248e0b1bee045c252877d0ada1e0c76a8315159a3c441368ac90cc6252c7748bcf0f2e0cd418283310c1a3c240388572804b11b4004c027159e2b24004876513b20ef2004c517004e00243b285be80372b1c1038a6c802f2b3c48c8ab7005a19b411c4009959e2b24190801b01d22b2c2ba8e5b1c8e00643248e0b1ade37dc62b84c700723384184874906b212943be856d0f062b145638cf50562082c0ce8bd7019e0a0461d8d2f0522192c0b18c4d12922ec46ff814d159a3b5402580090036012c5658039158a2b1c0ce80e905620a041488ac9123a21744d18a4706fe006456480270cc6270c4a580a5101a075c1208245081e099a004cf111dd2005c562819d134603a41bf8ac9004a03d42cd80090076198a00dc9a30035013e5628ac7041633d44fa8c6b19c235bc62b8d2f0281006e5678ac90642396c723801918ae27d401c8ce118d62b14563820b1ade33d4401814d1c9e398c56585751a5e050451887390686131c184874906221a0c3258c4d03b622b40228ed51dba0ee456688f50c92382c6fb8359094a1df42b68783069206747748ef100360344331803a80972b3c5488019148e276442f8ac9004e1d944e1816901e22c7c079849311ca267c4908c7711ad00fe31a81568073012c564401b877e016a00cc01b0032032c564401b8032006c49b8ac90036008c563402f870608cc15c8af905fe1f3200dc01b004e08a4567801915921d944ec83bc803700e400c8b2f005e2b3401c8e851ade2b1c62b84c719ea14ec3a4827b189a009c09e8df71bfe22841ac84a51132027c6978b271a8a006c788819d003204fc76a86cb1daa2b242aa8ee91cb61fc432a820b1356315c233866301a2338401d80cf186e2f1c5a7850f068a1e7c01f403d959217bc4108a351236065463d4039803200e400c801b1dd200bc5668867004e35bc5638c57098e33d429d874904f6313409e8df71bfe22841ac84a51132027c6978b271a8a3c440ce813f1daa013c5648027164e03a4158891d00321fc431689ab0eca198c06883e1104a02945aa803d0d5e1b5c35386d508ee140c3dd82730725013e72d8ac90fe2155432a8ac7041633d44d58df7012a119c33180d1178e338401d8b4f017e094a01ec84f04622c245c682b880732a5c564862d1356009c3b286410cc6093c412810d00c60dba017cac90032009c5678a790eca25f200dcac70a02067400c8ac9004e006c11982310d222b3427089b080372b3c4ec807c8033009c00d82750031006e00c8ac9004e2c9c01c810b004e00645938ac9003e006c00c802700722c9c5678947158e009c00c827100d6098c22f80af02761b641128227117a268c565837f158a15fc136825715922b34331805f09e222ec2f882ff0f36204c3b9871a80372b2400c8027164e006c01c810a803700640138b27159e006c017840d158900be00c8413004e2c9c56689a30072117c563806b159e09b412b827104c62b243b2897d1522251c2af802103fe204c38785f100d9008625d8203040e1f1c01780208073145c0138019164e2b3c00d8039081a2b1201ccacb004e00e400c8b2704da098c564801f083a01a201cc019004e2c9c564815f0cc62b1c1058e4718ae131c67a853b0e920d646fb8d6f094a27d463580f90d06192c62688990ada2b2c5648c910756088c6ff86551a8a00640138b27159e006c7888d2f04262f1c5a78e4f046a168401c8e5b008a1fb42ba8e6306923384178873906863b5401e4039959202946b78c57098e2b1c67a853b0e9227d463580f90d06192c6268df71c8e32441d58acb1bfe19546a28d2f04262f1c5a78e4f046a0d6425288990ada) (ReplayFast.packedGroup 6 0x31346168ba70ac60e1c1ac803700ba3b5418a8e0b18d6012439c8ee900d9027e0df8acc80e32e04565406d992e2f3c036879700e20d0a012cacb121a276401281468133246c4ce8c7b00422bea048ced519420e6c030830f05ce1504032408f933a19a41ee8198811708c4119835c80e339bc738840300c225e418786f500e1022670580dc810f3b5403640818b322fc4369816f0101020e4ce8b5509e21fcc07e406d88b611ac030830f05ce01b477488c680ff1fb438a407d8c9213f2025c649009501ee0f9894480eb1e4c4568061162601ce1878bcf00e3019417340158672050470082ca8023004400a85d280df131c29d8ac680db3c2c30040699e120be2032cf090c01018e70088a080c33c44185405f8efe0e3202ec56d0719016e18b878280b31dfc3c140578efe1e1a02ac2af0c95014e61d864a809731247284049963202ca021c409159100f6519855a80730a24567403786761132014c061158d009e63d8020804b002444a82c68043178c40f401d8a162b1a00dc0e5018d00663f685ef1346096200bcd450caa22ca004cac700122b240058019002e210c52389bb07a9005e0048ac900462b1a004c0191592009c004822910be006c06280170eca2a5c523882a8037006c5628021002e2a5c00e402186ea06ea00ec01b002e2b2455b8029122e005c31c80c300362b1451a8ac90fda17bc4d189bb156e00a409281008037006400d837510be218c00b401b8036005c481805c8037034c0fc801715922b3400c8c57004e00245658e47004a3c4401b801d159a00dc0128f11003235bc5648027001208a47238acb10be2b1c090820b192205347278039004e1d94004822915921ee400b86391596155c54b87ab0c4e006c3f986f7026203a4563819d0e1e20cc40389a313762adc18081c1000220f415c824708ba01940e2802108222ab201cc0190c92382c6b78df718ae131c01380091a5e045c252877d159208a406a8775189a2ec418b81db04463b5411a831519ea034c0fc80170186134432a8d45164e31ac04a8bc714621cfc65084af0232050c1a1401d9d0a35bc11484c71a5e03543ba8c4d03b63b5442f86491c1637dc08b84a50efa2ec418b86551a8a2c9c3b28ac719ea082c29d813d029a393c5238863049a014c00e8469070100de0128019004e00245648229002e18e43dc8765152620cc3d583210c72217c4e482c502ae1ff4402896b0952101c5168a4111722374511813716c500960138009159208a4565801710be08c41198b270eca00940d584e108e208a431c87b903aa1d9454988330f56201c563870f1376276419f884307b2081c2d44025804a065c00b4025835613842388acb0aae18e43dc81d50716020c3d08a970a9626ec26c88330f5602ac4038ac70e1e13e442185a9040a1f1c08d82eb076e02a45b2401b81d2006a00ec2351626088c18a8237095d005e0138ac90eca005c56287ed003a194c31080c9018a2b142f78a35124a291c4ed820e803b005c5628ac90231005e5638039006e3c4400c80170c92382c6b78df718ae131c01380091a5e045c252877d159208a406a8775189a2ec418b86551a8a2c9c76a80251d0a00f4670801d1bfe053409f80870d962c4c25780ad146200b45e340258086009c004802501d216b45648b27056224743b280390c5a2bf43e4843d1842070434c40439592009c0048b27004a0ac4074891d0072006452389ab1386198c40786ce80732b1c00c802700122c9c00b8d6f159208a462b84c71a5e03543ba8c4d1c8e076c01b8f110c92382c6fb8117094a1df45d88317008600640138009045235bc5648039029a04846484039802e2b2c5648019004e00245938229006e3c4401282b101d2247401c80c5019215cc7748e5b1ade315c2638d2f01aa1dd46268e4703b615d445686491c1637dc08b84a50efa2ec418b87831c9e01141a4879306160c3c173860d1e123b545e740439d0a023c0a6813d19ea14ea01cc019148e2b244e18663014a1b3a01bcac9003200240128037159a11c43f8862d10be063433189c3148e03442e780390fe6010c07485ad158d010e4e1857c8073009c0048229164e006456487650df602942ee80f0806f291c5658027001200944d1885f002e2c9c33189c3006e2a640be8acc806f2b244a580090706009c1148b2700321d9407880370c6a055c40e88070d822b1c1f9891d07aa049c0948ca6805b2b1c67a8090804b006400b8e5b0c92382c6b78df718ae131c01380091a5e045c252877d159208a406a8775189a2ec418b86551a8a2c9c635821913ea32446ff814d027e021c0128f110072119c6708ed5013a0c545e38a311ca2327473184af158e082c0164039804a3c4400c8df71c1635bc5648027001208a462b84c71a5e03543ba8c4d176208646488dff029a021c3248117094a1df418b813f002e396c32a8d45164e2b2c72385751c9e01144d186630692252c5668ee9011633d407c40259cb600645648027001208a46b78d2f043232440a686551a8a00942338ce1013a2f1c5188e511cc637dc7058c57098e03543ba8c4d176237fc0438c9d0c92045c252877d062e04fc76a8315159a26ac0d589f518d6005c59380d1158e1fc4331820b00760e6c7748bcf1e1211447828ef11dba00b667a818a804b06ac6fb80191c1635bc56480270012))) (q (ReplayFast.packedGroup 6 0x2443389a3010a04742788a47066d0006000858d0cc6268c0b34011958a198c77e8eff0c2a282c5068a09096616e45aa808303ca2a52000c021070600240008acd0aae004400a8b0f0116073400c83d6802b2894008c9f518d6315c263801d0e92338402a83591ade313419d8ac5158e082c67a8803019a000456680210aae00241b585751cb6195401b8c6100223514742821f00c6016c76a86cb002a13f40338b13010e2bbc7318c2f1c8e00ee33188711386037a00acac5158e082c67a8ce113ea31ac6b78c571a5e005201bcac50002002401083830aaa00dc29880790a2d00de5628ac70042000456680090a2e0c6c0d9802f0069004618d835501da03bc0178b9a800300044e18871139500060008acd158e198c4e181f5007606fc6a28d2f006e1c7c512801907ad00065628acd008a00842ab871f18e600242178a470706011c512823104660f5c2848049085e270c1c180ed01de2c245288001002221141e080b9069615e4205404993fe15e45c883bb069501160108383153214245124037804235bc62b84c718d627d400e8749022231347058655109a2e9c64c8095178e30cc03e80671daa15d472d8359006e016418a8cf5158e082c0ce8663138607d467080490096398c0228091010e15cc2ff83430da2081c39c80831c8d00ee0ce8021001210bc4e18871148e0e0c068866313b2155463987631522051c51b8acd05da0cac1a5803b053a0fcc13c8a77007e1fcc2e786f702e22d1449e81ec80a7210c52384c9152e0f5c0fd404f801203ac01f83f30695011e4388a4707062c3c5a84035806a0e0c2c683550f822c2201dc383158a0674004834b065609e43e5829d0fe6054423081870b7100d623b8399063100ce56780e501c22be42a4855f06b6171409c86ec804b198c4604021959600943f68663133a20743168ae90daa1b5c010807f007a246c2bc80d1045602641eb8b2d104e072c0fb87010e161ba43a98b1d0b8900963318025159e00cc565858d133a2fa2019cacb006a0094566804700ae2b3c004808b19ea315c67080cf00de131c3a48ac7158a082c02983591ade313419d803513be00945668d2f08e625240668009008e0dac565862d13b6277463d865509de3b54567819d133a391460985490aa6153c01d82b112c632dc03580330eb6077c742835d05be013c77487f302da1bac6a28b5b0f4600b42ff8bc700c60e8412e86cb0f26018418782e700ca2f3c58988ad1cb62cba01dc0351596276c4ee8c7b133a15e4596849f1c8a0024023836b18d62b2c3168025006a277c4ed89dd18f62b3432a8c57158e2b141058ce11ade27d46978cf50af20f5c0e6804f1a8a005461780cf00de131c3a48053189a11cc4a4814100c60e841ac833b019a3b540ce899d1cb60174731838f062a00ec01a8009008e2b1c56289df004a2b34565862d0af20f5c567819d133a0e5418c83010f9209fc5178b0902da06940f38ad280773a14589808715de00ec60e405793ba18b40e6822b07ae3102027c361159d011e62b84c719ea01bc3a4835919c2033c5638ac50416014c6b78c4d006e382c5658025006a19545678e451a5e11cc4a485631932011c3b282291a8a00b45e380891866015c027887113b6277463d8b93133a18b42bc89c307ae17ec05c837d107227c44f7810910aa31c435d87aa809f195476a8acd18ae31ac4fa857901660f5c39f84c9071e396c18a87391dd201b2023cd6f19ea315c67080cf00de131c3a48ac7158a082c0298c4d1c8a00d44ef8025159a34bc23989490ac621c41ac8037159618b44ed89dd18f600242778ed5159e06744ce85490abe011c4b1812b0eb63a1472d8ee90fe6014402e8b5b0b8a17c4365817114ce1e8c1018bf10bfe01d2023cc57019e01bc26387490416014c6268e0b1932158c1ac80370caa3b5456689df159e31ac4fa857902820f5c0448c33039a132477480571cb6398c1c7831500da1ce405983611a8900ee562800909de39c4040892d008e081c25340359596198c01a899d17d100d60048ac7158a00d40d9836b004a2b3c67a8c5719c2033c03784c70e92082c02983591ade313419d819d159626743168e4513ea198c02f89031306396c56681bf011635144b18d2f0caa0344635804f1dd20ce400a8063019a13f461780571cc60e3c76a8315148e1fc401d8817066e1e4c49480610b823284039405f80122b1c562803503660094567805f01162b3202fcac7158a009401a80d1033a2b2c6098acd00be157c5408a7f0cc6002418d8acf072a2b0c2b085490aca11e423b8b0904fe16bc5aa807b0855017e5638025006a2b145668acb133a0ffc4a08009133a18b4438805f159e23c40ce89631386198c0fa800909de06cc4ce827f01da225c44a8af906ba112c06b816d069a128a02fc89707c1015e02b865100bd00d662b84c719ea01bc3a4835919c2033c5638ac50416014c6b78c4d006e00945658e4513ea198c03889031cb6027c6a2865501a230b45d3856300ba2b34697802d178e0224731838701522a044968ed5014a39c418a82b101d2024448e803516a902a656580711206396c7228d6f0c5a2b1c56280250cc6179c04f865518ae33d4037820b19c2033c6a28c2d174e2b34697802d178e022473189f5014a0ac4074891d198502966b78c57019e01bc263874900a6) (q (ReplayFast.packedGroup 6 0x14b41db87c3053a1f1c1f98279007e1fcc02240059592000c5678a79159e1f3c4868438800700040048ac9158e008c2c581b500221fb4566815908e2137c4388a4700260ac401080150eca08c41b683651236006413b855705da041c00e815d00722a6430c8bc516f200140018662800b005c4ed8c7b000a1884005400580120bb42ab83831592000413b84ff09f21fb437b869f0f7a21540028bbf097212f425f809b02f2024c0ba844103a2070c0038048802b2b1c5648023002600042c58acd148e004433186a1113600945648009000209dc3f6847104d20e0c2ab867110361efc54c84df161e0052012c0010b16198c4388ac90fda2b2c4ce862d16b62d5448d8aa9004e00ca003c153000d00762ab8ac90012000413b891b09be11c43f68a91001e276463d801480332b2448d87650002162c2388009148e1fb4565899d0c5a041c021802705de0b8c37882b9039a011a00bcac90ba20d3401a4015978a2de42e8834d006a000e2ab83830012000c2f48423074a0a74551834a802700045648ac7159a11c40048159148e21c400887ed1386004c3b28229002a2b2448d87ed133a18b402185790132009c012802f104d00565658015002e0004007837b0015005e0ae8a9901e1004e0048ac700022b2456681591386198c2c5847109be291c00887ed002609dc1c189bd0aae1efc1348bc50ce22a64046837b03ea206c00a81cb1072174405c837680272b240088871148e2b2c2bc86630fda2d54017803d1236034404c8027104e20fc0fb866a802300045638ac90046162c0048ac5003a15842b28b3f159a11c40088013056232dc00b801906d9005e0008009158a006c0b982ed0aae11c427181b50b1626c40838049040a304c14582b90e6a1f6416e8031038d004e00480010b1621c40ac856700260c9419483230572105c4ce802a8027002400081590cc62cfc2b3847105da162c0da8871020e00ac22b834b077609e44d1816704aa2e42008c00115922b1c011858b036a002456284e3159a05646b78c57098e34bc06a8ce106120fa44618c4d003a159c32a8d45109a2e9c0668ee91cb62b2c722899d0c5a158c02e80110562006c65b8017064a0c8c1b68e85057205b400986630eb61e8c5f887f3115a2d6c5898ed50bfe0d245e78793005a15545e38069011200a41874017958a00042c582b1196e002400d862d133a11c427181b51362041c2aa82e30572069c331875b0a9207a4028855f03010046004800100220c9401d8aca80230024563800115922b340ac801d0ace198c4e181f5159615e42c581b508e2291c4388a99020e0bbc17180110eca0ae40e683d7030e21546388b5f1902070411585f68023396c5648ac7004635bc62b84c71a5e0354670830907d2230c626801d0ace19546a2884d174e0334722800900022b340ac856300ba02745e380891cc60e3c2c581b5158a138c2388acb133a198c0838ed5062a03442aa8c6b1c163ba42b2820b0a92154c24d801115ca1e8c3c98cf5002d012600084f900120134541402b938600042388269011a24f402440299cc60b9c57788f30bb500765638009003a00040ac8acc802f27d43168e5b18ae005c39c8c97179e01a418782e70bb63c144638343104a166200ec0010012162c5668471003a0ca419182b9047a2b2c4ce8115061900760008ac9158e162c0da8009158a138c5668471148e21c44d8801d070626f42ab82ed02ba08f40b9850901422a44007823304622f145bc85d1069a0124158801b024611ec16e884513e61c3c3868029081e31ec01580a7069500760008009158a138c0da89b10b1611c44388acb133a18b42aa80a3003a012c2af87050c0a244464a404b958a002417182b900821d94565800108e2138c0da858b09022ddc48881ef0e0a06b424d825503b101261c180090cc6270c22b81f50696072c1f9803e803b2b2c1b38acb003a1362023c0470c5a26743f6808f04b205dc0c885f10b262ab2023c3d70bee026201ac8550396189c37b4027933a242c013822a805f276c04c401d822a1202005c71f15f5000656480010eba002c18987fe801700040248871159a2b14005804f00aa1cc43998ab9158e1d7400f866f0012012c312801d03660c6c01780470069015600087e112e1013e0008049126e2b2a005c00100922b1c00582a8809706a443540498002008c5634047878e26fc087834a804308cc070827c80330024277816d0c3100561c18663001200fc40e83f3134a0d2a000c0010e3e289400c83d680032b140048acd09de008417680d10cc6000452388711386115c0238021001221c45628001158e067400a848a808f2b3c4ec85550ec62a442e58ac706f22fbc3718bdb05620eb429687c3076e0a743e383ef07d60fcc13c803f0fe60a44145804500d60b7c28283a2808b29dc5488763158a00242e786f7070a05c41f2849d0da6061c0f640158562163407488b103fa32dc11889fe8003000400f8021159a00541c18037956e1c7c1eb8ab712362cb44df801f152e198c0048a4710861c7c0fa82d50cd62ee455c818f021e013c0e5401d8716180c4e04015800200845668ac5003e0e0c4df8ab7152e198c0048a4710e2210c22b8097009e2b1c1a5819d078e0fcc2de8919122e0574205805313be0c7c0cf8bfe8003000456789d906f229dc3b180d10cc6) (ReplayFast.packedGroup 4 0x5648001001a2b1a000c00300022b24002858b003d00160028ac9003e000a002c001159a00240028159158d00160018acd10e2001454b800b001200045668003000a001c1928329064601dc15c8010800f000c5668ac7148e2b2455b8005001e00441198231000d002e564800900022b1413b87ed000626ec4218a47020a2adc00780110eca004c509800b07ad004e00084710012137c00b8bc4800f000400484df036a26c427f800502e611c41768557000e2b240018383007205ec024847b0516081400d8041006e204a008c00108e209a2007c00310860004007872b1061002e00188430f3203ec4ea40079592000c00080070b16007a003cac9000e007c00140078002001c0da8ac6800f00045668003000a0024003887b064a1e743314007800200241768506800b2b240038001158e06d4004858b000a09bc566400780062b2c567890714f208ba002c0031596240c0018acb15922724075896700a5000e0028ac51592000c38f82cc800b2b1c0008007000a11b4565800913862b340008b330b6211d443884351395001e0018acf13b22b1c0018acf15222b242f9892106f6270c33180051596002456682ed0ec61aac2af8b6d000206842718a4710e2002c22b80d1075a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008900800a00000804000a000000000000040008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008900800a00000804000a000000000000040008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008900800a00000804000a000000000000040008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 102, 157, 159, 174, 183, 205, 207, 219, 228, 231, 235, 250] 0x40008900800a00000804000a000000000000040008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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

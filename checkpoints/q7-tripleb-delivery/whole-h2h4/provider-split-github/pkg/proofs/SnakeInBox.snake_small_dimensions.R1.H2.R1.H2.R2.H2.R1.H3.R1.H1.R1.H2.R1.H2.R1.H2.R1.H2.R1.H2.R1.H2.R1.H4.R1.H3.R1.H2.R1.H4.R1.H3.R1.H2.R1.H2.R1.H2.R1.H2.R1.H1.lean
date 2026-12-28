import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x161ebc296)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x101153) (leaf 0x7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18bf102ae)) (leaf 0x1e62d459893)) (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d479875)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x172ede2a0)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18628c41803) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xda1a432845) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d42a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x168eca29a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x12222408809))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2844e895) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea2e45a835)) (.fork (leaf 0xe619431843) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1141df)) (.fork (leaf 0x1a62cc49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2744688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x10216d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1be27c4781f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x104177) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 52 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x164ec2582)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1aa1642a845) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea35462895)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2bd)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x104139) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b63346588b)) (.fork (leaf 0xee1cc29833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1776e75cc)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c632c61883)) (.fork (leaf 0xe21b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2844f88f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e234466851)) (.fork (leaf 0xf21dc33837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 56 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16ced229c)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xf61742d84b) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2022043c841) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b43582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16e2cc53897)) (.fork (leaf 0x1c61cc33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1857032aa)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x10c15d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1131c7)) (.fork (leaf 0xde1ac3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc5583b)) (.fork (leaf 0xee19c31847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 53 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14c868)) (leaf 0x17a2c4568a5)) (.fork (leaf 0x1aa15429845) (leaf 0x6704e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2b5)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1021842f821) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba3546689d)) (.fork (leaf 0x14224446889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1518f2)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xce595242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ca1d434865) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1a233464851)) (.fork (leaf 0xea1942a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14e86c)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043f841) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xd619c31843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x112a23)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x181efc2a8)) (leaf 0x1622bc48831)) (.fork (leaf 0xba1542681d) (leaf 0x20230440841))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45582b) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x165ec4586)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021f43d86d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xce19431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13625449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10e1f5)) (.fork (leaf 0x16629451883) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17aeee2a4)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2a84d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1be3746d85b)) (.fork (leaf 0x13a2444688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722dc54839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722c454889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 57 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16fed829e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b617c2d853) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x14622c41803) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61ec3582b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ba2744681d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1d432863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1aa2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1887092ac)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f460881)) (.fork (leaf 0x1762bc5588b) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1626bd296)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x1aa1642a853) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235462855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18ff1862e)) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2781f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c23746689d)) (.fork (leaf 0x16224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c434851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x173ee02a0)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1696cb29a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xbe1742d853) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744a81d) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea2d452835)) (.fork (leaf 0x1c619431843) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1548f8)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e6354698c3)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 33, 113] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1656c3584)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1aa1742a845) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3544a855)) (.fork (leaf 0x102a03) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x63e)) (leaf 0x17a2d459895)) (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3545a875)) (.fork (leaf 0x10e1a1) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1528f4)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21742d84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19a324628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f81f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1d432825) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39452865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc39837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1722a452889) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(finish h)⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14f8ee)) (leaf 0x1de2fc578ab)) (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x20220438841) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x16e2cc4b837)) (.fork (leaf 0xe61ac31823) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15687c)) (leaf 0x16e2d459893)) (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19231c62889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e434839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc558a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1646c1298)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1aa15429815) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3746a895)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21a433865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b9)) (leaf 0x1e62dc59833)) (.fork (leaf 0x1021842c851) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x176ee65ca)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1be2844f89b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1b432845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc39867) (leaf 0x129822))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 56 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x16bed029c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xf61742d853) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c63897)) (.fork (leaf 0x2022043e841) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2f45089d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a23346284d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1558fa)) (leaf 0x1822c456891)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x10d1c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1a433827) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13e2744d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 53 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1686c929a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf21642a849) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722d452835)) (.fork (leaf 0xd619431843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13625c49883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1538f6)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2a81d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x13e26c4781f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10ea1b)) (.fork (leaf 0x1d22e454889) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 52 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x150870)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14624c41803) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023045c8b1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca19431825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1181e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10f1a5) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15787e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1be17c2d84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x161ebc576)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x103153) (leaf 0x87))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235462895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x18c7112ae)) (leaf 0x1762dc598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14224447889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b234464889)) (.fork (leaf 0x108a0f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1736df2a0)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xda1a432825) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da39471865)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x168eca592)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x108159) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2d452895)) (.fork (leaf 0xe619431823) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023846f8d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x154878)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ba1742d84d) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b635469893)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 52 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1656c3298)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1aa1d42c855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea35462855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21c434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bf)) (leaf 0x1e62cc49833)) (.fork (leaf 0xd619c32863) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x152874)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235464859)) (.fork (leaf 0x13623c45883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4781f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1b432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622a452889) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 51 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 7 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f86e)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x120810))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16e2cc53837)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x185703604)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc217c2d84f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1181c7)) (.fork (leaf 0x1de1bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f62ec5989b)) (.fork (leaf 0xce18c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7c881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14c8e8)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x1aa1d42a853) (leaf 0x79072))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b23544a855)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2b7)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1021842e821) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba3546685d)) (.fork (leaf 0x16224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x176ee62a2)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19226444809) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14227c4d897) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc758db)) (.fork (leaf 0x15229c52889) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 56 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14e8ec)) (leaf 0x1de2fc588af)) (.fork (leaf 0xba16c2984b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2022043e879) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744681d) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1722dc598a7)) (.fork (leaf 0xd619c31823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15587a)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f62f45d83b)) (.fork (leaf 0xee1a433847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x14d86a)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642a849) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021f43685d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2e45a895)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629451883) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x153876)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1942682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45b899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d22c454889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1706d929e)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xf617c2d84b) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18622c41803) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x114a27)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ca19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10f1e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x10e1a5) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x188f0a2ac)) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d232463889)) (.fork (leaf 0xde19c2782f) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c460881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1626bd578)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1aa1742a853) (leaf 0x4f01e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b3)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x10aa13) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x151872)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1696cb594)) (leaf 0x1622bc5388f)) (.fork (leaf 0xf617c2e85b) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a432829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe61ac33863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1816fb2a8)) (leaf 0x1e22c457891)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2744888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f62f45d89b)) (.fork (leaf 0xd219c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635469893)) (.fork (leaf 0x10c177) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x165ec4298)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1742a815) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104a07) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x12e25449883) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x14e29451883) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x17a6ed2a4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xc21742d81d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 51 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 57 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16f6d729e)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xf617c2d853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x12622c41803) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x118a2f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2744681d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x128820))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1568fc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc217c2781f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a232463889)) (.fork (leaf 0xde1ac2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee19c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1aa34c62855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 54 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x164ec2298)) (leaf 0x1622b44682d)) (.fork (leaf 0x1aa1742c855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1822f45689d)) (.fork (leaf 0xe21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x11219b) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2bb)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1021842c821) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d636c668cb)) (.fork (leaf 0xee1cc31853) (leaf 0x12689c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1776e72a2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11e23445883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63d4798b3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc39837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1722a453889) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 56 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x16c6d129c)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b61742d853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043c861) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61b43584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x17e2dc59897)) (.fork (leaf 0xe619c31823) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x184f022aa)) (leaf 0x1e22c456891)) (.fork (leaf 0x10615d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1101c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 53 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1686c9590)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1b21642a819) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744a88d) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722d44a835)) (.fork (leaf 0xd619431823) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x16626c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17def42a6)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca334648c5)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x123896))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b839)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x10f1fb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 52 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1508f0)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xf616c2984b) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045c8a1)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1b434865) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x111195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1171a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1578fe)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11718f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822f45d89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8c3d487ed0f4111be10582b888db0ae463282b288d3242c4898c1688c7029c16280fc88bf28e45d384950b59116e2eb85a088ab2a4c54b8c1688472904211445394f229cc60b442787f20fec15b4205840a2874211ca4505a510862eb85d9117d107609281270599106e5ca8b870b51105e4eb89db0591081650c820514390fde1f883ed056d0fd61fb83f5056d10561e583d105991036842909486af0d5c774440b86ae3b9a203c3571dc90fce1ab8ee287d70d5c770430b861638121f4c30b1c050f9e1858e0087cb0c2c6ff43bb861637f218dc31b1bed0eae18d8df4874f0c6c6f943a3863637c21d0c31b1bdd0c7e18f8dd8872f0c7c6eb4395863e37521c9c31f1ba50e4618f8dd0871f002c6e44329865235da1c6c3291ae90e2e1948d7287130ca46b843198632355a190c3211a8d0e1e1908d4486470c8c69c4315864634da188cd2906220c5468d43858622345a1b4cc0312d50d865ff87b886bf2ffc35e435d980619f20becc0102f902f660080bc86b721543d7882086b3046c60343579dba000476f4355918e232446588cd05a60d4e4e589cf182d0d0e6038c0900be0f1401f811a866b0274049432b95662ad416443259042323440f431f9b9a0b8c6e7431b9bd61f246f643179bb631246ee43139c0e1fa4704430b9bf20bcc6fd43099b7236dc6208d8e8017002c6d98da480170cac19a83291af20c9c6b583251ab60c846a6831f06160c4c18b831b0612002c849909119b9002e0058cea86130c2467c431b8636340a18bc3171a210c4e1898d2086170c2c698431f863e34fa19acd7b1b150cae19483270632367c6d08d8f1af6361c6bb8d691aae353c61c8d5086230c4468282d51a0d0c461888d08865335b41738d6e864f0c641928d5886330c9c1948319062a0c446958d2d1a4a346468d8d151a1205446834329864634ea193c3211a910c961928323063e34f2192c3211a950c8e69980031a690c866a082d91a850c7e18583191a5d0c2e189830b1a3d0c4e18b83131a1d0c5e18d83171a010c6e18d831f2122423c66d431f801633a218dc30919ed0c6618583151a390c2e189830b1a190c4e18b831319fd0c5e18b8319211e423466c43198016339a18bc30919e90c5618583111a150c2e189830b19f90c4e1898315211a422c66b431580163392189c30919e50c461858cfb06220c4c844908719a50c4e0058ce086230c24677430b86160c44845908919a90c460058ce2861733c4184cc0119d9002e5fe8cde80130024645800a860f0024644800a86030024643800a85ff0024642800a85ef002463e800a800f0024634800a800b0014613800685e70014612800685cf001461180068007001461080068003000460f800285c7000460e800285b3000460d800285ab000460c800285a7300c5ff8c12859b30045fe8c1085932ffc6018c0e856f2ff46008c0c8553002c5fd80088537002c5fb80088533002c5fa8008852f002c5f9800884df2fbc005426d97da002a134cbeb001509965f3800a84b32f94005425797c6002a12acbb3001509465d8800a849b2eac005424b9686002a123cb3f001508de552800a846b2a8c0054231930e001a113c985000d08964c18006840f2604003420592fe001a0fec97d000d07ee4bc800683f325dc00341f592ea001a0f9c94d000507c64a3800283df250c00141eb927a002a0f4c7dd000d079e3ed800683cb1f6400341e38fae001a0f0c7d3000d077e3e8800683bb1f3c00341db8f9a001a0e8c79b0005073e3748006838f1b8c00341c38dc2001a0dfc6db000d06f636c800683771b5c00341ab8d3e000a0d0c69d0005065e34c800283271a5c001418f8d26001a0c6c691000d062e346800683131a2c00341878d0e001a0c2c681000d0556329800282a7194400141518c9e000a0a7c0070c9a00120a6c0070c9600120a5c0070c9200120a4c0070c8e00120a3c0070c8a00120a2c0070c86001209bc0030c82000209ac0030c7e0002099c0030c7a0002098c0030c760002097c0030c72000208bc0030c6e000208ac0090c6a002a089c0090c62002a088c0090c5e002a087c0090c5a002a086c0090c56002a084c0090c52002a07bc623001103ce310800881c3186c00440dd8c32002206dc5ef001103662f6800881af161400440d586c20012069c35f000903461ae8004819f0d6c00240cd86b20012065c355000903161a9800481830cac00040bf864e000205cc325000102ce1918000815f0c7c00040ad862e0022055c315001102461898008811f063c002408d831a0012045c18b000902260c48004810b061c0024083830a0012040c155000101fe0a9800080fb0544000407b829e000203cc14d000101de06e800480eb036c002407381b20012038c0d7000901be06a800480d3034c002405781a2001202ac0cf0009014e066800480a3032c002404f81220002025c08f000101160428004807f020c002403d80fe001201dc07b000900d603c8004806701dc002403180ea0012017c073000900b601a8000805700cc000402980620002013c02d000100960028029000d008e0028027000d00860028025000d007e0028023000d00760028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x30222f6ca43147e17b421146238b72172c33644c5931e2654262844682eb0b6405b862282af0b8c0d2817502ad1bfe161816b04811bce0cf86528d1f117434746a385b21a9c35146f1860e2edc5f4409385b2026c049463b85c612640b081568b0f216431d458185c6160226bc50b09ad0cb60008331092e0cb225dc2e3034605dc0ab4009801212ea269c2d909a514de0048536860b0bec182450f858a11ba17fc56705fe143c1eb85868b530ac462982b48b4b302c2d48c7b0b49046e08d811e81bf0b9c06f46ef8b52302a2d0c5a118151bb600389408dd700044a946e985fe2d1a180c30117691876183861c8dcf0b9c375417d8f9205f205dc6d5180202ea372c00106591b8e171815689230bdc24846e185e61f7a36fc2d901251b7616a803686c700141b1419185e6064236dc2ff0b0d021e00180868db30b8c3d0431d800e0c721dfc3bf18111b5e1838be8878f0f1c60443bd877a3022369cb6f18151b465b98c0a8d9b00245f846cb96d6302a363cb7518151b165b88c0a8d832db460541198232301a2d1c5a318151af616c86a28c4f002431345158a1e145460a43958fce2c9c40f438b90b62cac40f4323872a0e2c6e08dc31b7236dc184812d1b4636a46c98d7b06450e2e35e838b1af60c8c6ca8d7d071218fc3238387062a193c1c28d13185a345235ec38b1b1e364c6bd83228d73082c358c2ef05751abe1bb837f056d1a962338a7708951a8671c885d1c75127e24f82b6823b0474603469f825603ea34eca5114aa305a34dcb11197e2c22327c64f1a4d16ee2dd90588d3316ec82b438b871636ba323c6471aa518fe31f8d608d2f258c5458a188c7b085431e4695a06615f481a4693847e312c12146918af2159c60a468f88ce1a364b18a2087a73d341e98f4e8c7b0b641f8863c8d173a1c4678e888d133e645238f9a8d0f3a1c46a8e888d0b0fdc22e844e841321a410482d3000a0b32341cec305f63b02340ce951d0e319c744467d8c160aea33dcc0906ce11ec3174679948628fc60b467793b2277422dc45b181519d619b850909bd19c60808c2b01f919b64ec8b70833315dc0cc853c8cb7264c32bc663137119563f687f305910bee17d8c068ca70b2c158465185960ac41e1c22b04520ada1c7c16d0bd50c9e1e18c08863f200440182c886370b5432b43198ffa1fdc164431793c6277c164430b9e9a0f8c7a7400b862e1944185831b064237a418f800b1af60c646c1838f0612365a005c38f06120c9c6cd8db10016372a328c3131c250c5e7128e230ca20c5c70a4651864237941d583e9072f0c4c7084321872e19441c58db106420c9c6ce46519b8e0e2c6d68da487170c846cc8d7b06470c446bf432186220c646c243118716194432983210646193c18846538c8e3552328c63f1ac5193e6038d2300da3492326cecf000e3b42325cf09000a3c2a324cc091e2e0df478c4481980e3f142408fc68b8740a4594902a8b77170c82a85bb20a5170e2e18c0a871b41d41839076865341f4004907e864f0c646c483290c7e0c9c6b34319871a192432383188c9318fc6b246479a9e02a46a8464598123bf41a88efa8c87124c24746419d0e0a2c744463f9aba1b546af463d813e024a31dc665104518e65438a83182d18de000836d06620cb20edc84b03b6063c1694635942e331c50f41db908e076c425463398162dac6638b728c632c2c6568b128b4f169c605462f98121054166805f078918b65558aad059118ae23d844a841f083410782b68c53107402480fa8c4b241407e45c18b8209e411f4623841e024a310c549093a136a30fc4970c37137425ac5090a160b32259c4b509660ada30ccc0907860f1c6188c068c0327244e982d28bef287465e8a1e8beb020c04784fe8be709dc16645f194a6295c16945ef85a61a9c2118a1e8bdb219460b45eb847a30d412044d782ce135a2f4c50b02ce137a2f1c503189a13f22ecc2f30a16059c101819080db01b460445d5981211ec1e245c793160b222e1d053171241522d5c8d711a2305a2ccc98d15662c2a1e0c3c11811165671f8e5484f73a1c13d8e888b23255c50f411f823e301a2c7ca3d193628ea2c2c5bf048116063d587a08aeb40f417f903e8ae7318415841218242301a2b6c2d312ba28822b5c92d06b1046e6038c3d023515a65b78cb916e915762258c77088d15563f38b0e8a9f3dc47c1454d9fa20bdc7e94539a0be14e22a5cc0705ea046a2a1cc790b5115066048577078113c627890688a7313c4833453797862fc226ac49509a914be1598c5d055d078640e81e1103514b6604856f0785078e0f381e31031148e2de85a689ab302c2eb84d48a332c3c6688b0c8a27215c42d8c1689e74024286900a89e3418c180906489df224444782c889772f045f842639116222416440c38f92098c25d401b8036030a274c7e71629139e4238ca7109113964ae89b689b3206c653881889af137c63684e089ab302c10885b90b51134e4fa888b0dee1a8a1e2cc09078a31bc1e044cf97b2263c58643c5878a3022265c8871815131e18085f6898b11ec60444bd85ea0ae225dc887091512e648287f1097102f636a80bc897319ac593881a896f0dac1b282b6891f136c271808b0a120b32246c66910b2208a245cba3117105ee0bd84f889130b1404d80fc88fb0b1410b82b488e3) (ReplayFast.packedGroup 6 0x209e73d88179cbe399a40ac7c5109e0794461481389c2137459487dc90231f1446081e5109d203e0b5823a901b16e42d6480b85ea0aca3f6cab30fd9202674388dd1d11201e071811e8be33e642f88f9a900b073c0e18a1c900305ac27047f9917e077445c47f592ca13723f9cb2716151fbe51081c714311fb64ab86ea8fd70b9417c870e8fbf302410982150442111c23d8c068fbb25940c547db85a20b2c593835a84430dec1ba82b6843f087c11082b68fb3084c10a82b68faf3ee45458fba8fab3bac4b28eec8fa71b2451c81cf117d1c3e283870e8fa31174545856c8f471e8c36c47cf8d8a334436947bf918e1efa3e6c95d1382089451047cb992226fa0a1c6bb0d6e03e209ecdb91b6e04f40a182cc8f871b6416447c1980e0bd408c47bf919a305a3decf911f411eee0c7818710a11ee604a86de8f6f1b3c16447b3829205140c381da869f0d3c37247a98f52302c2dc85a28f53085c60547a79036062441047a596362c9460b47a18cd22c9c42c879f872a1e76650881c8f3719a4593885910391e6623d84468e1f141460a45c38b861c3a3cbc8cb05a51e561bd837507851e4e2268c7508911e463f087e505911e3e7338e7a8f1b19a43c5cb270f1326ec65d89bc8f0f1ab435e47858fd2207a354c6a90d790abe1578c5105691e0e33489bb031e20723c0c149060e19a41aa89ba8eff197418d477d8f8a2324460477b83d2077c4604779963e258c0c5c9b9031627022b6c20508461ad42b6477788460b4c4ae8a1e8eeb16f42d141998a9206623b9c66b165e26e22b2c5650a791db6482876c8ee3301c17781188edf2e4c34b476d8fc623ea3b5c66106351da63f787eb05911d9e331831a8ecb126424b82b689632adc2588c0a8ec705dc37147618d5a2e4c3afc9630ea1127e48087f111f5055e15b820f02ad127624e849e8ebb302c2dc821b0b451d6e19986e48eb312bc25682b68eaf302c5c18aa90d811d561c08383056d1d4e5578ab105911d4653b8a188e9f0a2411c474d820230dc07d474b859a12d40b784fe8e37028c07e47159eee3e3a388cf771f111c1e7a98f6887130e2479e47059e523cf2326cf291e85192632686488e073a3475047019d1a3a9a35fc3bb1ced1a0e7318e768cff398c73e4313862638c2325ce191c6119161898e2a87d7386471543a7874e1a0c7aa43a78712192c79f43898c8a0e241d383eb1de519163228f2a871319b41c487071d7119b632787051d45193e1fa87031d1d0fd61dd87011cf10eee1dd866d1cc90eee1dd864f1cad0eee1d083bb1c810e8618983a11c590cd616c801307ea0cd2189c3910626386a314c01f003a18a201bc00f001a0b5403284b7006d08262428a9e8407218c101820881871b5417d80c2860f244c1838a8716622e445f44617926e1efa30ac9370cfd178659d89708b872ea435f458397c225ba243cbdd17310c3e5ee87ba83070c3c0c140c9890e03221a2c583068906e62c181b88ac3185c2f042918c2e0a420c0c6170301103630a8560867f185419f428f8c2a0a3a188c3110e350e161888da9070a170c6df439186220e442068daa8b771c442dd45758aea1c523a4c7110e291d1e80290188e8b401c80b4743a00a405a3a0cfe71fed1cfe7f38ff48e7b3ed4205473b9f2a3e9a39ccf971f491cde7ca8fa48e5f3dc47c2472d9e923d7a395cf4b1ec11ca61f98f3486af3ab41ab47279d5e0d5a392ce851d311c8e7418e988e433a1474d471f9cba39ba005c00b1c991c760058e4a8e3736a41c843118e360c446c0471b9afa3652194d06d06510fa68358328875741b48384397a0d641c2190c3211c690e1e1908e3280170c840058e3686470e1c70e43218e360e5c1f483ab06460c846f3471b870e388238cc3871c3d0ca6837832889e3418427845bba0a216ea38ad04f0b751a6682686988e27412c34c4575a04e15d2388d0250ae9191e81186468c7f4084323454da03a18fa205cfc30815101e7e0840689033efc2a684811f9515362a68fd68d073cec325c6451e4d0fce77c83f287cf3bdc1f343e59dea0f92324cef1074d19161f586490c963bbc3228efe8c97192c78646498c923c6a1abcebf06ad0e8e75e83a287273aec1c9464d9d6e0e221f5c70707d6193475a86831d8919363268ed28e0f3a7c382ce8b0e0739d4380ce610cdb394c327ce3d077738a41d0c3131c2d0e466de83848627170c18983bb0742377c6dd839086270c4c70545c39b4e10366be8d90862b345418a438d9a260c52194c40d06520e3483d43298652420a206c40d0b860e3483c45c3865242022bac5752076170c81845758aea4112323c6472072170c81746478aea410a31fc63f206e170c816463f8aea4102205c40b09023f3a205c54d1fb5101e20384811f99101e2a68fd887e70fcc20386451e0d101e3258f1487e7192479143e787ce0fcc3228f0487e7192c78943e78c923c821f2c3e507ce191478143e78c963c421f2c6491e3d0e9e1d383e50c8a3c021f2c64b1e1d0e9e3248f1c86af0d5c1d386831d990e9e3268eda8747102c1d186831d950e8e3268ed88727101c1c986831d910e4e3268ed687130fcc1c486831d8d0e263268ed4870f0e1c1f383231bc60e9a1c3c3131c1d0e161c283e507460e4c6f043858626383218ac3890c7e191c1c38315070a193a242cc07090a))) (q (ReplayFast.packedGroup 6 0x29ec53849818d9223744bfc8bf194a22f24bec50b02e602b2354c8750d9e1aa21bec19b033a0ada0a0c37d181104ee387813b028212d24bdc4b500df08ec037824092f339cc3458e7b1d21224e3358892848b172405382448723363c1c845f384ea17ca4bbc8550f8a213a4bacb35166e19e24b8cc0b0bae08442d2496f8d9e222c245496b93d61b3c35e49699d0e3a2434388df182d0dce0d8800d06e6010c4ac4515825204ac28a841c89d7151427546819d2e1a047398e7a92bf26ec0fe87bb05a5170610585c092b31b7415b47e58fca255632f831a86230c4440482d292a724847f8495182f202b24a7c6b305a5253638587090591252e05380a90ea11d8e0d287629293221c4a3cba316ed15060358540928b017c08d494380be0b324a0c05f023d24fe024887e8b2329dc2c8493d82c608ea0eec1dd109924ee0af893985ae08ea49bc3df182924d616e823a92670124166493185f62302029c35900a60462112c9c103160892497c963163e27043bc8225844a0b4a496ca8b151221fa2eecc0b0bba27a436245658a7e1592044c23b011208fa494c12902563052493c15b105f05bc37147d780e601a411c435186a230221c8c309072221246d1473d8b7217b238cc60b0ead16ee4178a1a871b0e342dd46958fae1cf22a6c38d0a9912063eb84808c9f1a5438c46498faa19221f2c7d507c90c5634a83150c9e3a9a1f3c7d507cd1ca63ea8728870f1a541c343238d2a0c8a189c3150d2a0c4a190c69506410e2618a86950faa0e2235fc695062a1afa1fac695062a0fd21d3c3150d2a1f541d38f688c8b0c5434a86448cdb1a5418a866c90d70c5434a864f1d410e8634a831507410e4634a831507210c2634a831506110eee34a8315077639f238fc00b0e3d1d261c687488aeb0e342ba4647871a191a31fc38d0c7d1d0643587408e7f21ac39f44078fae101a205c7d71f6e102a492c86b1fc524864358fe4923f1bd437c82c89233115c07e49158dea1be4195490d82f21b8a287c2ef0a1d23fe2988b290a3123ce0d181a7056d23c616684b5066e1372477c53116521462466c1af03620ada2c3c5870cca216446648ed879a124460a48e781fe30a407e48e3943632ec50e48cf90462336651881c918b118402180f891673a1c1448e8891630b1433848af8c262f342d448ad9816221c5d186ca91432e8c44fc6c9146d227616285a89137066c32948939222206a448c2ef05690f3e18a869507421a842ca43cd879a0f3c60a488d882a0d2c1e34881814e02a450c487f81f630d407f41d982d607621c2c5c907090766026855b03b121ee1e98f411e4a3cb2437c5b9042e17aa436c8bb196222e2434c6130c1618ca38ec2c50c1616a2005c6950e3a21b471381b910d2002a436c387001506e60dc8e1490d73f742588fde8d2b376c0b68ddc871b1a546044315862a19bc1c6486986460c823cdc7e70f3503de27c84fd01ee1c3a432c19d1069218e0cf88538ade14f22bfc6010789017602e80390db915c62bf8571161921266dc812d1b6d065e22e845082a7065c0a982c8908b21643cfc7e70f3d1f7653b87dc906b019441a483997962aa45bb48378f96302241ac0410db920ce6058ba30f9d20be64a8a2080b700e402d86dc905715c429e40e189ba136c070870e90272c1457f86ca900b06a43fac2f50a5d1bc659186f08fbf0ccc3e541fd937607f44dc47d18fce0d6a3e5c34d0dc907e611281f9146d1ea62d785ac8f4321543e288508f031f2c4e046bb87b20b322f6c5d70b590d6e42a87af06b6324441144eb8a7e30521d9c85505a5025604a879318110e16053880e86e33ff480743119d0e2364744430986220c241c2436d8cde19ac07c41f786e20db43ec41c59e5a3d0201dc0fd007603e20dcce3903ee38ea04ac0950fbe0b1415a82ef180d059e2f6884a815b13f4637850081573fb47fe40958f52302404a82c50fbe16a415882b50fce20e4223845d170e2e0c16285cb075202445d180ad06ea0dec1bc846108ca115c05580f301b6059c04880db0d21059e38784ff06962c9c41885df0bca06e41a2833d09c613740e2807b036502ae41c846508ae02ac1d983b5106614043f58c06812b30243e8800308c22a2c3bc87df0f5220143f3879b05622e8c3e7882b088e20bc59a8b370afa21142c5883509d60d2c1a8881300f6088441b846115161de404a86d5117e28dc4638679176e2c8c3c0409580061e84545845d0336088436f80950d760b3450c81670fe920de0498169013620dc1664835900a1f9c3cd82b508ca115c41a87eb180d21163d487df174620343e7484391ba0b4a420c0a109690cf64b28bfd067920c65aa8b5116150ea63498241013601ec11040ad8f9201fc45c82210daa024a055c2c508ca115c418857907720ea441984fd0a12142c38780ad015620f41668091010e03bc349483d814209fc349483397461f2441986d5117120e623d8c068f3b1e7440f483780aa1a4a41ac46109fe1f243dd878c8f370b44165879a906701fc110811f01c61b7a418c5030fd6301a417c4610fce1ecc3c6482b88f6301a402c2c50b511f466048a8b08ba1ea43ef82c5100a1f445d1877c900b20143e28ba30f9e1fe446085b90daa2364120809302c60884415480597462012415c799180d20162118a2112ba0b4c3648805117d) (q (ReplayFast.packedGroup 6 0x1d3212ec9e9128d093e12e824f0d2527f6603806b0f8126766058bd113d21b2a3d6caad0f5924c60b4850b09c1205e74a86810d16205a2b9c2b30ae624c20e3c1c7140627f4112451d8b9208ea28dc51b0a3a0b32410cb29158612c426d4815902a326c40847a78f4e26744104aa3948a06ec51c4a9f8716115254ec1fd07650c2e7a68f4f06161aea54dc823153332444104a95829205343bb4a8f91fa241c60b4a8590ae216c22a4a81800a0b4a4a7c0a1020524864488c06810b0214281424184ea09023f0c94f04091eae52089208ea704bc09987e10f561f1c3a9427384f209cc60a4a7d802e004421340b5816a0482539cc09078e30c41934a6b9e9a18047a747af8f5e232442a86e094cf30242bd806b0779295e17d892308f929561628a53824a268a528c57d0a522c420bdc57b02f509de13b80a113d5293e60589f10d951f7e6058aa917961f7a526c95d149e287a38cceb305ba3ac2190c71906421f0c71743218642391a3e1ce391c76316471346f98df21daa3a9c7530f85292e1ec8c089493029c16b8a3b847628c662d8238945f29dc4e04a2988a2119422b8c1486930d24372417b8bae05ea513c9910efd2896604806b08f60ef235ec6ab0d7928565198cc31469029616685f3014a01a60348a0980e6269c06f49ed962632ac58449e78c1e06a415d45738ae60aca4e1c47b044215724cbc2c30fb20ac24c5c6891f3d25ee16282b092c321543d8882092b719bc36e406d80da301a492c0a7047524864b085ba8fdb0b1415847df93c21e6a3eace87050a3a223e7c9971332098a3cdcb830e7d1c9604d88cc8e431c943908e871d1239fc6338e728ec729dc4f08a708e830b1410b82ba8e7f302c3608cb70d8d12ee0b184ba8d533d344e88f4e8817102c35443e588161cfa1c9c39307c90e1e1c38e468e330c8472446a992421d02240c9211fe50fce2408f9d1f5d0f9e1f387d507e63cda325c3e71e6517761f38f308903120449244079f66101a2bec57d1811134e53b8957131608942c844498c5a1122261c13512b512fe25f84c312f512ae16287d9056912861ba83ed0fbd118e4ec89ec883f184c38c44138bae17720ecc2d703b110464c687ec881f11742314335801a0cd21bbc5cb172d0d7e1bb841e85a312ac3b1429381520d7a03ec64f0c9501d635586cf09a501c63e78c0a805701d402b807d090a00ac038829f023901c6015807d082601c403b805700ea1214168823f05260472168c60b087508f643a89c2805701f4207841300e201dc02b8075080a0b9c6048411005503fe4cc8997059100ae5048c070dbe2754604848514c629645308a65005626d408f822106ce01b411e80ff08761aa42508b8713ce2acc19583190ed503fe07e88e701fe0b443cd866f0fa20b4c507cb2703f928263c98c08894b258c58f89b8847b058c11e4411980e01f4208840f00ae01d42028219090a113408f8065042a085c6058ba3179618cc10987d9094a08843e545518aae154460a4a05970e1b124ebcba30d89179e43e86c08307060c2f344b389661b924cdcb8318151db637e84a99246221c3b6441f89521f2a1a7cfb1080d0b1e03386dc83ef0b1c15e8c1480fb07dc208840f0826107c038807700ae01d42028a0513aa26644cb8a091812265c4cc899b13aa01f44eb8c9b0d9e28f41648c0705c61b7c5078065056e12541a74a0f9812301c23d811e9413302c5d189ff04c61b3c4d94a05880a01d402b807700e2107c209840f03ee01f45048c0893af27fc4eb444985920c643e388730f5901f610c8217181627645d189ff0d9e26cc0a0807d089126ce6058cc113321d6e19586ca83ef103c209841f00e201dc02b8075080a26cc50a807d03ed10ee5028c0a83ef086410b8c5d181603f44ec8833141e284c22481f7052b2c9c33589b880fb08646328613052a0a7c6058a05047227645d189ff00fa1b2c51e86cf0c7a12c41958351023a0b5421d875b056d2856604840500ea015c03b8071083e104c20789b31411282e5548b830d8d282602b8075180e11ec3c9811d0c160a4c6058073140b27645c38877106527fe4ec8ba3147127ce4ec89f293f707f416949f993b2302a3d6c7ad0db1277e3e78c0a936726cc4fc89b30c16277c4f589d513f61bec23149fb93f606845d18a3893f72f2c4ea832b13d9277e10b89de93f3302c4ea8ba31472068460389f9043221dc36f823d08c61bec1318001181211ec0b189f7056d27e66058ba3179618cc19586fb08c527de032811e93eb2e4436b49f3865627b2250c5a30dbe12824f7c2230bd927ae10b89ea93db2e1c4f349eb858a08fa4f3c877128d277e2d18c830b4d26ce53b89d514e22f2c6058613042e26ca250c4a109460ada4ebc9b30c16302a4e1c6ad12d500ae08f802b08a126d623d84509367302c2d18c830b4d26c633789b88ee7258c3b949ad980e0474617811e8d2b1a5439f486792ea19e4427886710c2108a4d4c98713123052090cc07023a30c409049a780a2015411f49a3814219c24d0cf9f133f24947d684808a97301c035854a80e701c403b823e80d301a4039823e876721641d94883910a220c164499d83ce0b4a09ec023004204f24cacb8f0dad26267a689851e9d256e316895b0dd5261e7a78f4d07ba30221f0c3dd07c230524c2c3e11811171e4c885c69307) (ReplayFast.packedGroup 6 0x3dfa1c3c38716e90c861908b7487473aac1d14aa59c8a2dca312c2dd0c49223e4478c0a952b053c54a44c38262130a2fcc4b115710b7e2fc82de8f5b21cc3d64a5193222a924f2cb2914a1128624b84a088232794208435d80da0d721b0c16d06c10da61a8836881ab01dc06a4ad187de2b42358c2230d610bae603892905d6305261ccc07125204724a2cc07024e251261bc21d013608ea3bfc6730efd301614582811252301261ac3ef08ba1e4a546c5b90b4526567d08f871f211b961a386e482eb10741ac409f813e05d23c3c6cf0f0d025e058809690d72a344ca464990d61922619c36708c22c7463d8b048a4b14948044c319d221c021c9cf871f190c5618a83928cfb088c177867c985f23841694c2d937e32fc4db4c2b8b96138a37bc6f70df60b22407c45d07ee1e4a1dcc5b9101d0ede1db83b9023130a65228a1e984f165433f4c2586ce18aa611c2ef04460aba5bccf5916f12d063878b408bcf12c424a85e68d630df43584c218e1203fa5cfc7fb173d307e0e78a2296832d04271c4e3188e137216fc5590b660b7a60ec2f505750b7e23282df0c39306e36a841d02391af635e82c88bcf302c5e685e698330bcc1854c1386fa0ac2608c2fd023112062409000857f0afc15d446f85de11ba607c2e5181b1f6415d4c0592323052601c16b0ab2171426d4c018b7e141c26e497992f209ec748413f827e04ea5ffc37b10c92ff619583190d352fee75483a28a37402428d900a87230e441f54bf99c862dca5fbcb0d199a2c223cdcc0b15521e6a5fac4431f51080e1018e3a95573d5c5bc46c38daa2aaa351c6c30d452fb67488bec97e7086c10e82b697e319bc02689b886c70f2c1b14bef843a08825f6cf411d4a0e4c7964beb961e32bc58945258a4a402a5f4c5951cd120864108b0c960f165434146999e9a3d3c35489cd182d15365948b0c8a73153434c85388e0f2c1c3834be79e5e3d025f2cf8d17c73d5c5bc8f7a97132e0c5c44b5f8eea001418849799cd239cc4bc8e7b16bd2f867c689a097bb2e0c5bb4bd99d4a0e4a5eac5951cd239ea04bc0970dbd2f4e2e28c149733082c2df82790dfd19b633686488a4f0b0c10b8b988a4b149429382cc8ccf199c4dd484190fe011c42088e6979f258c5c187ee978b21543d8881e85d70bac1ac4037808600da5e1c2c50d71289e3398a268edf29dc4c78a70838f118458f8b930ede1a3c3568ac3038d0e9e2e5888087130e241d3870707a70f4c7924bb988ca18725dac46518292ece2d886ee83f71c1438341f583f607d45104bb190e621d41644baf948a238a5d6c2fb0129179e6058b870bcd2eae652884a9753058c3714ba196f6277a36cc7c70db107863358b2703c1285e4b18a16913f291444f4b9b8ade3022442c88517352e7e5eb892311f5199642c866510392e467138b908fef086444382c305611eb63fb87c70f592e6e36786bc97330bd433e4b918c8a2e42548ca9114f6112a5cbc2e105752e5654489631371057e10d815e97231a842ca4b8992c628620f2c7ab0fc107760f281dc8eeb3a1c59e8e8882bf057c371419198160fbc3ba417382e606423d4c06d1095173e0b58b3a80b3173c3d44039807201625c0c05f023d2dfe46588c90eed2d0e036811e8e271c4c29c45af981616bc2e786ee968316bc2d98c149677172c5c184da872335ec1c843cf967635ec1e7470796821c1a18acd7b16760c52397cb410e5d153e5a0854e862735ec18943899af62cec1c446bf9af62cec35f43f59af62cec1fa46459af61912336cd7b167619b2435cd7b167621aa1d0cd7b07410c266bd83088b2b2cec2ca43bb967635ec1dd471f96761c7a005cb3b0016397473844f1968613c229ccb430a712de65a08f6c96eb2cec72d4b73967639625b8cb411edd1b062e585b90d81016602c86dc87630ec408d4b6f88f6111a3cbc8c90f2d2db60b086e296d705ac2dc84da96c72f5c37e88fa874f2cec5a08d7b1e720e9a415c4b110552d8613d8e7296bf3a4c72f868296bb2c843f88b0a96b70a0460a47018e020e4a5a6c7c9108d223e4478ab5149d2d2e5948b0a96932cd45864b4782c614725a2cb1f15522c2a06ac0d5011e0b320b7c66905a505660b781590dc52d0e82d8ba720b92d067b189dd1ec91a06740868088ff301c25a805308ea11fc3874b3f8f922e9c05645418a82302259ec289050a0b32574c95d15d12cee72782191ca12ce660585b707de168a26fc4e31896137a599c5f30d251bce30786f28cc32a243304b1d88c22bfa58dc0a10d252c5e309860b0d8d2c564a9900088a7114c5104555964e1552583c7050e071c0c3244b0588f6112a57fc47b089d2be66bd8c071b4a21241d04a35946e332451a4af787fa111a55fcd7b157d2bae2ee8f4495d32a2435b8a1695af18e44e048018a922002568c45d08992b2e47b8e9c958726344c982c89583105413f83cc957f0c246d24ab794ee2882330c661137d2ac605480a714352abe30587ec955b06940d6842688e711cc22b844a955701b408f4aa7859a0ce4247474d824e1d32552c6fb0ed51c661c98e911d49165e2cf8597056111be161846e8c770bbc10582b882f305e431d43938e320e4a324c7190c910e8e38c83a28e4f1c6439343578e320d5a1c4c71907110e9e38c83a6928f12742a3853c80c7018c36e474d808e)))) (q (q (ReplayFast.packedGroup 6 0x302c17a847b06b2049c029812905b6276400d849308fe221c11e8ba30c462e0c26e8169059a0d2c2bb8a248a8b27343cc43ab84ea01a216dc5450bfa0b6c1d5493982d624e24adc169047124de335881c920f2d6c1ea86568d77055c60343e387c61aea46dc2b717e6025a43ec169050a08e2065c3c101960ef2415c35107791dee0508a088e9f02843a7477385ae25e236bc54f0e6d1346596886a87a3236c16943cb87960f4426846579d0e3a24320877505020f6c49b45e383d2230c3bd4199920e0662268c057158113361a88618834b06943f742dd82ee0b220d6c2dd0359130642c881e86830d045e68c0a87372e1c2b64371951e208a1a0c157180d0cc654487728607249c1a582cc80370de400d40698be601a416642eb89a213342f5423d9816221c4eb406180c20f020ccca8703310876605887d1409086e4cf8be51f3d06b6518893483532cc45958c1683332eec5be86d682ef264432b417595120e6a063ca0b1815012e04582388037183c00d804b18162e8c443899d018e31ac0d4882a818f15dc00d8c0b1746012c5938c0700d62764063847b180d031e2f1889f180e01ac4b28a770bc60bd408c81750daa0bcc51a8a1514c20892025c04b003610ea025c60f0095031602b8238809f0cf41a280c68097006c60589d90096013c2588bcd1159012e00d8c0b13b22e8c44381770095013e6358577035214f2025c577180e11ec03580c5181627643048b050166102419e833f08020ffc04d804b009e26b420e80e981d202220bbc5cb13bd02be384823c80cf3fe4279837080c715b42118c3c80370de4303801a80af0a1c14182cc803716e424d80670aee006c635853d035a0cc410e8aad0b45006e00d89d500ae018c20489050936301c2bb847b155a14f43f8819880c7126c2dc8067042e168a02bc01b14ee301c02b806b12ca15dc23d80c5164e086a02bcc070936006c53b85b900ce168c3ae821d00d625942bb847b00ae02bc1de4057856e131459381ad1362018a00dc0670aee301c035847b018a126c3048ad1160a02cc556833d0aca14f41a084c10036115c2328aad07f6301c2dc849b12e205dc213806301ce0d644d68303017a015402b82eb0b9a131a10dc4a7155a10bc4c789b90cde018c43f8427083a086c4934947980e01ac4c283dd05d5124609584908f33274460b4093843a024a359c0a1020118261bc87988bdb2cf42f54069814201a22f1c3510779069666289e3062e171c32b4175980e03140ba41578c12055a0bbc1a5043605dc5d443c98a821072062c0c5019a0f2205acc07024a02d22a0c0c5019a0efa168c1710a1602b213ac27505a10e7606280cd14e506665948965033231ac544866b03c21acc4db86010a810cc61988947034a0ada1cdc66b164e2b0c4dc42d182d217aa033c5e314ee0de430389650aee126c033859f155a14f4593839d09a2263c60389b900d619bc36e82d080cf019c44385e3131e2c9c53b83790c0e27644b285771746301c23d89b500d60e6c3ee85ed13810b4616884268bdb301c512854106a203144e4889f05a60bcc20e89ad06b21b5417d87f882af06a417a874080cf178c53b860706f225942bb849b0bda0fec1fc8aad0a7a2c9c1ce84d1131e055c03389b88bdb16e424d82110c0e17b2033c06712b5178e63c859b06f2181c2bb8aad0a7a164c2cf84c109a202b42f1817105a20314213805d00ce301c166847b083a014c06189ac98fb2aa44a44c798c0e0de4223847b180d30fe54788ce95033a441d140d591b22a0459e40d39d0e19043ba8b5b01aa24a40698c3e98ef115c0814c478bba311a639c04d08c203ea638cbcd13e5279e3ec89e695f3363c57c4c6f9eb61cba5b5c6490d7e1a2c3814b0992c62daa410c821161131b64b189b8845708ac1574203901222cc1014c6988ae11d42264c6786160b9c5354c6588ae1c3a631c3eb06123692630c2fb055d317e185883d1351240e49187fb12051b3654b8ba512561b32557c375155d2c4e58985190ffa0caa4bdc7d912f52fc65f8814297730c440018774875717145dc432987560ca25b1c98f17ae2c32481c90316c5317649188710ef926fe0c289be98b72e4c5d7c6b5175d1fbe3f782251441316652286a711c5314e7cf840698a3192c7a24c19983229aa3bec7c511921df2461cc9b118530a63e288c08d671acc614486187860b2c15d485f94a6301a1f4c5cb1706168a1cbc39707d11df64618c9b0ef91b9e42f8861182d148e35a86c90dcd06460c88c830a45313664185a298970d9c4da4c1d8596065460e4c4986120faa623cf45188b3d6c55c4c4387f20fec6094bb3884e116a291c3ef0a4525e6026846101f108fe2de80a7047d149e2e68bb28763065429343af875e0ec233fce5f1cce19fc4bc4c419f263e8261fc457092125c624a85b912e1192672f83f50e062d843244ab794ee2adc61ecc97143d2b06560827d079930ee05485f6910b052c0a287e08deb1bd44424b5b9d0e3a243208b5a96eb01945b8c4150789080e1018e3888db0df42364839974620e212ecbcb0f9e0972557c3f90f95293610b8aae8ea72a0c5264727826e22243a944bb8932084c25d43738022003c1b943e78e4e0f9a1abc35707cd1ca6393872889e30d5c39443ab89e20eaa1cbc4f1072d1cbe5b8872e96e72dc47c04ab996e2) (q (ReplayFast.packedGroup 6 0x266418d424d82c62432125cc09059a0f8c1a58618846f14542888517125108c64c78b44844f1e4436c41e9995220620f3c4610205078e2b185050671077e0b1801717e616e403741bf918206fc45c418f82da05ac26c418d829a05140a585cb0b7217243f089d91815050e24a870f09c1010643b89d9170a2aa4020814317461b4a0a1c9d9083e050c604898f1869050e4c68993181211244ec841f02822e143b08c068083258c5c287b515522b644ec826f03be2a2c5438a830286077c53b8a83150e2a2c5c289d9066209bc4b187b515522b644d7824b0082063c0c68c0906aa2aa44ec87b5170a078c3da890b0dda209417d87f10ffe107c29741e3982e09345bb86d3179a184c3c982c507f60fe42cf8597181e1e12020c9630f6a2b6412589af044e29dc5418a87151608dc02087b50d6a229c480890b182e1a7420f824d11c61b4c1f7847d092a2eb2020c2d315be079c31c890b114e078c41280a90d5a0b5c3f887ff01f219540208001083e265a0a1c7890f1a050c5c289d904de258c3da8aa915b209540f4825103d2258c4ec8b8511c20b4c11882c515620db2128cc1715b60b4c35a81cf11c60b14053836c828719bc4b187b5058a050c1b688a71562242c1288c1715ba108a11bc24b044e09540f48c2f0c71077e5c289d904de258c3da8aa915b21de463687810cb6089c0ef81e905a61ad460f41df92c62e143da8aa915b2276423480a90cde077c18382370d1d0c1e162836c83bf2e1418389630f6a2aa456c822713b211a435a82d315be092c60b86ad058a050c34789d912c62e143da8aa915b2089c16981df08e2130c20f82c5121628ac5168b770da622f45e68217092a1f9c108885f0f4d09be5548bc116ee09bc2744307860e096437844698496288c4538251046e11a2645c45d06d932263ec87ec909b0b543ec45fd8cc617f23cec8590ce6213226bc149028a0ecc334881c82df05bc26b45238f2e108c29182d28e3b05044c7862b18110b1e02182c68c3b085c38e42cf859e18722a1c7c712461e5c46144d78fce0ecc3ce42b385f6248c159422984522db2058cba71746150a051c45d0145026604c80b10dbd04fe26b813e990f0cac6054c0d8586303263dca7718d9315e50d85bb015203e2626c2c501f9310e2eb849512f9223644682cc981f0df43294b9f84322e7a5eec2c50fb20ae25edc90b10392e7e2ce86ca8c0f181c1bc85209663165462a850e8b4f302c62685a6961327645548bdc955f125409fc2cd096a04fa3b4c76910351be64b28b088a430fbc50440a3883a028c16644c78df2270213cc2790a42131a1c2c2d70709016e02d82b6951b24c4635834093db221c5cf49d78afa15bc4f64903951a302a46ec849180d22162dc82170dfd188e2dc862318150e1e1c38e3906420c8c70a8c571c751836605860d17b506ce3f481b28bbf302c5d185de87ff27741ff455f9652157a39ec46113ad0d1e1a38c088aef15dc60442bd857a303a108c2110e790b1e00882c690bf31ec621483993d220e218fc117063d178e0ef85e28f0f276c3c341918322302a37ec6fd10bd149e2938c0a8b4321c44814569829a22122a1cc0b0a8616821b2c56918150cb61b2832c9187230c460419996620662415c4851055134648b84d081ab237406a497192e2302a256c4ad155d1bd64ed86f4990b19bc07c4c8186ea0dec10f837504420df40bc4c7f964e1f9c28c4c79878e00d41de4b598bd211fa4cfc2190b962d642d14961920a25824c5c99f1815101e4c584068f631ec41924c4f97162e3c60b4c3d8afa2c4219cc503189e13fa09fc33909c504ee482866b103504e609d813f027212d2608c88905f60bbc3e3848a97cb0a243494bbb8c1e2eea029cc0708f601ac029471b824a1c6a4bcc4930c1e0de44bc4bbb86f22dba37ccc8f13790c7e4c9831f0df1279e16289e696c30ccc26e466785a6180433347618ec21ab434b8b0496bb117457f4b2d965a302a462c8c5056d2d6e5548b5c8b0f24143f1858692c31f8c4b04b2d847a333c45644b389660ada196c34d065918de258863682f70d2c0bd47f38fe21fca492cb1f0c61021604284f88b7b0b142de821712492b4610b85bd01112b063068bcb0b4513362668a3692a3175c4a84aad981215bc1a683bc88ff11fc1664a99859a0cdc24740498092049c07d434794e60f0402f8065059a0d1c15b48e7859a10541a58a728147028c47347b981621ee235dc09d11cd114e33c845280d30b5c2f9806902ca17aa310c16b0c410d5635d89c506a90b1e47982c6902f399c740881688db0b2c2364a258282263c2ae4a15896a05ce16685f302e5282e05080c58b7e03121adc7e306b5282622e89b4940b2c8458549e3981616e424a85a293af2a2c22e87ee93a30a2c46049c9980e02dc60849c7813624e24d8cc071b4a21243224801892612d440049ad8a261f8c1b88a8f15310dc63f1851306e11d864f18760933f221c3654991842a2272380c5ff0c0a305233fc3ef149d1656162820b11210fd66c78c071b4a21243244315957e193c7178bf907d6165433f8e5f07ea0c545b0870092f3152443147998032007400f867a89872b0c26182c880370de400d46bb8f7e271c1aa45fd965e31b22bbc125083a0f8c1a583be88ff12d41a58502868305a428584dc8037301c03583410d76) (ReplayFast.packedGroup 6 0x175c6048ca7016a0b421d8c60b07611d762a984e08763301c1d8875d07f20fec53a8c0685a315ec168475d980e13145fc8b270fe230246038901092a11ec61a88bd0f061d7462e839a97f3301c6198c0894eb0bd4479874093c7085c4f1431386262fe250bca9314e927762a787388d6b291435a8c5b142e277445e421d98162e8c10e483f907e2f623dfc8710f7d26ee33789ba99bb19ac54489ba99b7259426e4ca99b1e26c2257cca90e05028e01180210032028a0acc4af02b127be30589ee80b7088402d4cd98b722a3266bce8911b23a1a66ac02500460c2a669c145028e29aa666c14d029e29aa4dfc019003a0c2a186c42313b50326064830c830f061c4df4185830e06144db4c83830e320a4edc6ad13b6238a665c41b0d9210824f7c49513dd33266138cb8998f1c147bd4c999c5e32623dfc7bf118533164e482b699873c9463a49ef87de16dc4f74cc195561cba1cdc9d907352e163f88b27179a2c32168c2d108fd20e65c28838997b314455c4c759e5a31d265dcbe9184d31d653e8c74989712d455248279ce621dc413445987de11646254ab9988a21ec55c4cb984f61c62422c669108932de4ea856c996b174c2e68c148a6715bc29946b3824a1aca553c931154d2fbe3388101175a19bc63644a5958612925dfcbbf1cbe205a3aecc0b088e1d745f78902992701b46494cb384d609c408c4cb187660b4c33481e88e6b02a439a8bac86b724041ad4caf88ce112a326cf2f0c99320e0c289bc89f713ec64184fe9547051455182048097023c0254cad842a025a62ac2b918aa0ad2185c30b181132ae3508c49160d32a63508b0698eb2ae479c8f40864f0c9c63a83be994f301c23d8944994b12644494ca393321daa103c20705a501760d8805c994327dc603469d9812005c00a82210d392f4e2df8bd2954b124c26f47c3862e17da03ec07d17f22a943e183ea9917029c6454c9f984e1c645278c9d84f6323264dc32317e638546d182d7032932665fc81b9061132560a0898f089d29d653a8a70949317245244a1b9726286a649c06b108d32465fd8a2a946b108c51a4c8f87d62c1a646ce73160d2f6649188b8973f19ac53f89ba8b0b3054139858486c70cdc1b14b7389c231ac26e430986122fe455287c318912b765f988ea957f1a845f448e58e3e2392189cbf306252ae67ae8ab88e5f3d745b9472b9eba1cba325c64b0e5529f63258f468bbb177439543a39d260e8a527ce9317b10e1e1c38e6a926f0e1c736400b870e002a190c3211cd524961908e6c8d070c8400543cf879e1a0a48dc3cf1cd101f655f807c8c9f2afc3274309861201f20e3c45d038d22364468c0891f729f4605417986fa05e243cc60b149d150e43c85428edb2f443b648758fc6246c47e88fa90d70de449247a7842e2b72251c9371815120e1b3848286d7183c3d3424d90d6302a106c20d049909e62df82788453128c11442c786d60b1a108c49504210fc60a083f0863f12c45cf41df801e077a098c131063d1e1e43a878698fb29044b3858e8777301c6d288490775319620d856c91cb1c8447248a5914a136262bc66309b123964728356985f1f9c60fcb2718272f2c4c78b0a97e70c243274bbf9ce61a2c3784bb3883a040a299c4931125091612282cc86cb172c2dc836487e315f42998518813f0fc404f4bad951603f24e4cc0708f627225d0caa3143d2e76230836f089503a620e80e301d12726603806b13912e4600a800d17e6271a5bcc0a7127512ce4b284b2889b023c2f541c388ce297c22641bb8376070c45f493581aa0a32451c16d0152228c49a46278bb6189a5adc02300320b142f980a104161a4a5a5cc0705de02d250bcb93142d2d1640e816d1652136a40dc66f009a206a56fc8d90f421f1403688bb0daa047a122c1690be609122d2cc0b042e16921a4c49307020cbc1a44add843220ca28ec0a70a392b6e60483d7078d00d601a803f023527c64f88c0a8e0b2de479c8704890711844da421f890615e431341e983d2207a0bcc21f02f20ada56cc60f0fd929f65d182630d95293e23d83ef08a118461cb8611065128b61bc862a843b302c4ec821c8b470ff44ec85a28ec32a243b04a2b9e723024395872d07a61772492c1411249283e093805f0245279e09380470205265e17a89e693070adc16c809b06561b0449c494f88c20d9c5824195832a12f249bcb9d1741243630788048d3b302423d869c921304944a748eb9c4e1a8441248e5902e2fea470c2c3182522f62338792857f0b9415f48a797221a0a449c34b0a120ce2435c5b9092a1bba395c72b1e723d121f5cabf07d5073e0e78224905f27544c148259c5e2fe213ac5c904e9057624c815c903328845458c568f5f08845ae47a7833e1fda170c2e105e230523c8c46518c90ba61748c388f0b302c5e6898a8ef3275451047618cd6283a378ce7f1d291bb659389368dcb263c49246d98f8a1eba369cbcd16b51b4644386d08d3b30241a68a668cab2efc484886a8b2f2f346054563979a31f2295c05f077d145e5d98c0a8a2b12c42958b4a80c3302420a857b00c22232288c5cb00dd13a65618b0a88e32394475869a88d3302479c830b0e5909060b48240883f2cbc3da889286ab05b4192415d82ba20ba18dca7d149d0c1e19786e484df2e9c5d186ee84ab27644ee890284a3))) (q (ReplayFast.packedGroup 6 0x19cc5d544c18cd21302356ca77196d0b7653b842305ba29dc3568a228f2f287c3cb88e2999f0f5424846119fd229ac279861097ab2b743c74b6b842e0ac2488cadd1c4e38543508c4917a922967138e150d4239cc5b58d8f0cd624444524c41869e1a246204ccd896a2b3a664c96509bd0b0e161819f056133165f184af977a12ba65ccbbd0e05328e3508c6e862f220c18b82c880170e1c0054c99926e002a646ca7d126d05ce0b48021003a12d40b94c6f9976235a229c91d08a5235e65c8c8d149d0c0646b8300977b33544df877489a32ef42684933869e12044994c618d121ef262dc7bd18552fb634a8bec98571a541a78bf883ab07540e582b08c9b19346634ad38e062b4a340c6890d012fe658a87450e7618fc62d4bed8f7a1d0c1a7873b162a18fc5fc441b892a106a29ccfa9069e3e1c29c438d962a07141c64933881624ca5f4c37d02b10e365f1838c8f630ecc3d882d28a732c541c6cf8d0c7e26841c680ab072e403c29c462d871a14e41cb45818c5a1602395cf870e552f1e4b88bbe968b32ec64e458191061602592caeb188a1ef41f287430e920e5c480863f162a0d3c6298fa91f1a2f5c5f18e9d17d91846622861092671d1c4994ad3939a31143de834f08162f9c5f18f8d134212043a3874915a60e5a48dc695069e246a569c90109e618fa1d0ce5f04060e8248dcb150e8a246c31f8ca28c231d0c3de8749069e0e5c58a863f1201089e6698ccd044d05ce00e802102e50bc62bc82f10c2129f656e8bf31931246e809891a8c7f404c31f49cd9e5e29f229cd01b0a711d2680d89cc8e77406c3a4438da0360e32395c72b0e75153e2a7873a8e6f31bc39b47398e561cda340c72b0e710bf617e86808e5f2fa434047058e0a1cba555caab1ef92b3e2e58ad319b507b617d81ed19d10e261c48c0892c3233c5a2420392c2080a55fccc9181500d601a8c08938b337c60547d7979a1f5a4ccc92318c11166305845887770eec6038da510920bf24aacbc712a90c9e1938c0885a32c94168496183722afa4aacb370d991f9637d89548f871bec3fe86588d5719cc3f246598cb219cc12840ff933229ec07f86ab0f8516062c082c892932b3c5638b0e923f27645548b83179a252235ec91f0d79218e4b081e48c8f302c5c388770c8d06e60dc8a048f2f259461545ab8d5e16aa35bc22119c916ae2a4849310c5108655484208b031f1c2c043d198161adc36542279e9a3d3c35482270b560f4460b46b7999e1b12346cb830d19015e66a80568b473fe4279874300cd10865e586e4837b1adc5448a950b461e5c2918205037a108420d45a388462a2435b877705a627142d14c65892a175c33b8c6495d31b24465897e94eb2a241cd49c58b962ba202dc05b0599210e18889c512d10e4e1c98a748feb236442143cf9c2a397c64783cf121a368a324ce150d420e22120ce150d4219220fbc98713121fd40fb82408feb262466a8cc48dd70de442946e394021baa02bc9bf00ae26a228fc16304261b8a0a1c143196903462a984db09c2034428f82cc80fb193c72f83211c2a01f440b8e670d421fd2676c2c911061f1c461478b8cd61e2a4f1c9e31815050e2a9814282e7009442e817299d7151c62548e791ce302264fc22101951f3e3e789b28743397c70a807d1cce0e8472f86a1193d1c1e6338706984f25943f743539d0e3a24343831111be0d4a3face5f0fe9065616181948feb309c64e47d78c261fd2028c7d7023e0154028823899d301b4428446f8ffe1fec2374ce78afa29ca01acc0700be00d41e04191842e06425a2cb451535339623d855c89ab13546054ce38fce243c42b86ec9573311455c8cd5137e1dd438c4ce18d221b6a470c7d911c1323e7138c8e8d471fec58c8b3516c50c5e18b86a2993b2a0464e83a2991f38543508c8e841b06bc1064cdf84c620ca033cfe909e6019a664c32b11f5080e10186a1199133161058987137e07dc05249e38c16278a101ce731cf61c641018c9e940b193c475464798162e8c4ec86c482f705ec21d4053980e0bd402946278cde2e52308c4790c0a189a2bacaa91409019e7f6901300ce15d432387130c21254e80d8952997b1bec4174c5b8e260ca253ccbfb18a1268e6048c070d3a3312499d01b18b520fe2d982ce85a32ef416847c190fe268c499463fa03618fa168ca79122627d210ec71107e505ee30e817b003630220bdcc09180e05ec17a805282f710ec604821d13aa179c1688c4302f6329c16642d1843a301c604806b13aa179c23d854b0f82049c36a82d1174e21c43f88b27107e2d8a651c90106513086610896b01fd0c4e7c68cd317c506e618481b90625316e4e6901318b60e5a4a9c74712a5316e31f890097f31c4c1cb4aa39fda2a8a4a9c74920260e5c31f871287e73e7c1f9474592a61d12551c953200529d67c98fa28e773e4439d47239f223e8a341c6830e451c7e38f87228e431a0c390400b80161c823a4d0470e9115d682385748e27411c38949cda0921d2248dd0490ae92406824871291a72f44605483982962a8a154c6fb19450a6e43b8838844f0aa414d89cd11a616ac3004137826604dc11340419642010202ec37f00b9083624c820c8453066c11442c7801a0b1a3c1ccbd18110bf603e891a843b0bf46058bcd04390ec61628c8a85fb301c1d882fd092a) (q (ReplayFast.packedGroup 6 0x10ea02cc0a30132016462e89e3015e29dc4c787fb18e20e6c385877e80b310ec60480410446301c177805881473024250843b092a01044bc85b705be026461a85a108ba0b2c09f87950b4e16b421085d30b9a301c051874d037a2abc2a989290d762fa4110413f981211744da8c06825b248c04c405985be301c5ff82cb0cfa066c213847b194e2d2c62185d705e2125423f82cd00b2159c61c80b70d62320418340998876085c04c843b00820b2c42f89e2813b2c7c4b18b930596275453b898f0ea2071c5f840998876302402082cb0322026404e8877025a2dac3be819d13320f0c3ca859d060d026621d8099087601046118c06813321dc5d18ae90132125421d821708760104165819110ee27644cc8095098a301a04ec43b0082308c6034099887601041658191027e02745c38c0913b205ec5e58955131e118c2588c0717fe02643568167087601041658191181204fc5c3809d1796118c2588c0701321ab40018a77131e05ec3ca83750fce266460782d90f7227cc25a865d0ce608ac3e480ad0b16138c4b282550fb9059e4da8457030e0f0c25689650fba2adc5728b191646290c2298166830f10ec02082cb0322302409f8b8713b202745e584630962301c04c86ad0006263c0bd895505be1f9c15a899905f20b943f58167095a138c5a08c0f0b16159c2a987b916b1059e53b89650fba2adc0c38b1916462b840b3422b908e2b844af409997fe0b2c0c8845d0b6e128404c413f9812120c603409d9812276414d81c70f250266115865107860df404e8099008e072409f42678f0605ba12acae10f6630b20e3c7ad038d06f63a680a30b6e04fa0c8c59f10bd05be36b8bec808330240bd80410fa2215416e86630db20d6c3f387db087606440b78495042e242c48987c511921f9c15a8b3905f625dc461897510e6225c44a841711c5064611182b504d6099c24a850d015905be21d821700821f9c3ed835b056a0bec43b87c511922484461412d90ee2324179877d17460bec603897f08f6306a058c57d192501063458f87181205ec7138e15064623ac64c89370d423fe409680b11ee610ec34482d11f522c9c42284f3092a01045e38c071b4a253c7928729037a05ec7138e15064623ac49b8041178e32641688c09180e253c792872909e602c459388451f521a247b9812d1ff21a2c7c387e70d42107c35a8b931b1e29ac0b7830d077606445408e730bba1afc36b8c3118ea1ef449989a11f1a2f8c79c81c4837b3fa40de8c0708f61254111845b194e2d2c63283fb096a1a944a88220837b39cc4888a810bba1b5c34a87430e920e5c480863f162a0d3c3de8c750e3230c410b8e9d0d7e21c44918d8f04aa06f216ecb270f3d06463d6843b092a088c2eb86770dde13244a8851705aa130c4b38448808313cc058817b164e21141688fa90d1210ec7b9812d1ff21a2c7c38c091c4e385419188eb193224dc3f386a113b20e6c53a8b871e72119c45e8d8f175e0fec1f58a6b0e5e301c1dd894f160a2a04792804107e208841f38a2b15d63fa40c886d7188a39cc34a87bd0d7e1d0c1a78c3107190b46058843b13aa2c9c422855114ee108c64b8591152a21e41688e9d10e22f5c2a1849e85a305ec3f3895501620b445938551171a27544228a7700c60b747a786991356215c5ed42dd9c4e385419188eb126e32dc2fd8bc719321a2c21d88791ce636944888a8107ce23742798fe90d123dcc0968ff91f0e1c64452864b139a1b5c62287bd07ca1d0c3a48397120218fc58a8c531f1a2f8c79c8be6816330240588c350875064624c8c0708f6329c5a58ca512fa1d2c1da8cb281632c9c422812d18121f9c4c7843b07de301c29084590f2a27bc24a85b7167202c4560887713b230bc2cc883115d22ad416e816e825b30241bc8b27108a10ec3158191199611cc603847b17762bdc35283f90ada018c2e58c9712ae25743bb8b7f0a46129c173812d167e2ba444c8bb1112e315a253c4a706f20bc411185d708b616bc37783fb07f216cc5cb4ccb964e21142118c090fce154453b89d505a22adc2e58b8d192e25944ae877716fe12b429182e70d92301c23d812d10f22cfc51c8ae9150a226444b8a9a967f129c13782190786017403284b50ad62cfc4614879844631920c8c62b032210ea315cb27108a30241bc862b181210ec1bc845d10f2301a315ccb70736119c3158c06972f23341608565182917c661885f085830b045cb4cb7970e1542655ca81164923ee5818afd11f5254e7fc8fe909e6254a22dc22308b5127e491894d093d254e58a895298571c4c279863e9197108c40c46299196332c5d7433b8a8e0cec314848e8c87000c32146ad8d5a22f41cd4a0987ee282211bc23701590d8e202836292371b3c195483f8dae31d43dac6950f7a0d3c398cff909e62fe2395ccc10e563184615472381521cc464245fb8f6a2cbc53b89630982018a1b9c06506e50cd670a8caa820b11ac2ab85fb107d027604e8335020a040a2a8cb27108a1ab2236c55119c108ae115846c8d7f301c6d288490d7d17c67b98c750626153c48d43139ee631d40e28f730f7a1c8c18985f097573124637497d92fa11fa16ec95d05b929fe054803a90db29fc14a47bf8f7a071410dc21b1265091e603886d0f7e1b5408f8c93048e07b2511c6690f6626f23cec8590f3a) (ReplayFast.packedGroup 6 0x1f9c1bc8f39149a2f0c01c8ff908823ea421a842b02820fec0078759124e397c713800b070e39cc1f786891f0e3dcc1fe82c5109203bc2be8b35166e03544b18b1f01ea0c2c193801f000a0d2c28d8073020e15dc6d284c713822b746c78a871506205c3c788a712d21ca41d18c3108d231d40e286d70f7a086a039cb1f01ea0c2c4b18f251e723024713800b070e1a247b9884901ce0f8c1df8da515ba205c39484690dae0e6c3378073135e21fc522892f148628fc32a87c50dce07b21cdcadd0f1e389c1c3881712c63c945ca89b91b1e2a1c4538353074630c463a87be864f0b140a0842b18120d9c06a8b1f01ea258c077857d086a085c01c83fb001e1d64493841d01ce0b34079860b18120d9c06a8b1f12c603bc59b8b35042e1f9c215814107f600e40078759149a0ff41628003064e057c02389e709ee24b41d386ee864f258c1988c4d10fe19bc5e289b908462a1c5418ab11716144c61f413f87e211fa07ac9090c4e03f2079cc0907c614ac16640d581de15f460483670c1601043a082f5042e1f9c5e18039086a10ac0a083fb001e1d6449382c50b72077c0b18ba9049a21bc13787c909da13dc59384dd01e6259460483fb001e1d6417d80e707c61eec1df805f03da1d2c06a800511761b241d940f3820e0f22077cc0906ce182c0208741042e1f9c01c8435085605041fd800f0eb2249c17d82c501de30241b3860b0e820bd43f38379149a2f0c01c814107f6003c3ac82fb07fa0fe45fb88f7102a085c5d480f30f9204fc21140f3801e010416285b912920d6c5588b2115922faa077c5b903be058c5d4824d0f9213b427b84f519262c9c26e832712ca15041f1841d0e96131c01e887e81cf1e24263866f10fd01ce39189af0bed00e61fd80390442302201cc039084e182c020874105ea2f0c17d83fb07f2085c16287e701ce2c9c604847b00ca1a944ac83c50cde1e2463689b903fa16e44e983d912ca12541a0826f07c6107417380a1134e01cc06f8adf05a5039e01b8c088073182c3a082fb149a109c1fc83fb01ce0be410b85b900721254137403980723022073c6d502821c74604842500ca328407389588073050401c82d500822f0c162847b00ca25644c6871d078a220c23280ef01ea22fc3498c0507ae2cf206dc09101b603cc60a428589de0b341d581690bd62e8c4918285117e1b3c676439798162e8c4c543338666302a1c6cbd50e310cce5d186d08097010416280a715a22e8c199804b08420cca025c1690b92147411c804b0432082c142897f072e1b3c1c64397979627a4365438d8b9212c41958b6110990cce6038041058a029c5d1847b053605a42e4851d047208641058215050a1adc11087af12fe184c342867f05aa246a133cf3917e60c8456e881711ca2fec515832904cd06b60d68041014e0b142e480890556084c10a89c3180d06b60208887058a2e8c2e4838d09622aa45598ab50682253405381690a3a0ccc4f68239035a1f6414282d50f6e25fa1c6c2c5014e2e8c4438ad113390d6e3ec893d056d0cd648383d70cad0ca61848e270d422eaa0ecce5f17e60c8440b872109e63ce47fc864519762a041f38a2b01f601643c18aeb062a3c940ec8e148447142c0b4822309b90c3663c857d18fd0bfe7b9805885bf29dc22742dd89021d1c39d8c2b0139079e02681e685a3245425442cb80821f644c142bf8082084c5bc429b84262d1a135ce5f0d42327212ace5f17e60c8456e88171c4e38543508c491689091e5e6875684571a0c390868b1cbe0c8207ec0a1024a03f2114ca5319d5088e4b2894a838f117407e41bd85f6248c62a41918b722e42045c08b089906263078ce4830f0d2c56d416197ce05820bdc2ff1251059e79c878282c333041e9870482b31cdc43d87388287389c19a412d98a63e1c7c640fb8dae316a051c34f0e862c543a4863f120202761cb8613065102660238c79086203ea031cbe70c9a0f4c5f140418082182c21d40598dae31143da40418876016404c80a318ba01041fc83fb06fa0ff46048c0717fe0f0c2138861057e0be416f816100c6115c0e3809d0b96050c20d409d80c6119c051843b00b20264438812d008230246038bff084e08a43e488c3118e0b8c1f7817b0ff6027465f8ac30f0e1b3c4ed88f911d22f644fa8ba510cd027621d80590132028c62e83fd00c6071c0208c0707f20fec1be8c0917fe0f0c15f886105f21e44233809d0eb20fbc0ac406382f602643fd812d087601640208c09180e2ffc21382290f92018c04e871d0f761e320acc5b902cd04fe3dd8b1f12c626f4641818910a1027621d8059181201046038bff084e05841fc83c307f60df40ac87590132028c62e83ef059630cc2ad809d0b4219d420e8c7280c7010421d80591812301c5ff842704521f240b0897907f20f0c1fd837d02b20ff41f7812d0132028c43887590c52218423d8c5d0ff60b2c21182d3000a257420e80630e6a119c5438a83015e286c38e85cb083609bc276824709c22f2459b854c815f108c16988e3000a107439a40a380820b2c21d805907f20fec3588c0680b301644ec89e280b3278c60480590f261184057809918ba071c21d80a3008222f45c3839b000604fc22381410f2a0dec1ba8c07092a20342dc8167096a13b411488da82cf138c5938c26827f11ec60340af8422))))) (q (q (q (ReplayFast.packedGroup 6 0xfac0448e9d197609ac234830b11ae1b5c0e2831317c63fe47c680cc8103085c305808b07f20fec01c88cd00e601e44c7860b07de302423d81410d4a26344c98041029a05140a588f314ae0df45938f250fd20ff410b82c5113e0da4040896d12e6160c2be8487061e185455d8bdf06ba211c3e38ac306c231642f789a509b2099404285f906ee1a6c23882970c19022e5d38ba3049902165a88b55162101e602083f907f600e4479837d00e63c944668217058a182c03c857d01022e9c5d1824c80f31b241f78a45029a051452b8b270fd20ff45878c7f161a1254045866300f228e444f826d03e60da44b985830c2a2aec1ae884b108e215c42d87c7059217e43538c59010a17da045c6c9148a053459383fd0f1216e41378a39113e298c11a81f306d21784550826d041102067fc83ef148a20241738c0908f63ce472f8e27070e385419186a1104a205c00587290d123e1c7b983fd113e0d44046808100fe01ec27d84f90b2616242eb823b011639cc054830b08d21e3c36b8a811b4a2bac0a18c4518621ef40e28be31f1a03347d4844114ee31e40618a1e819b26842798932811b30241fd8427044200a41de40859506313a03ccba7049901ce24a803907f20fec1f783fd0c1601cc0428439088201e423e82fb05ca0be406680d50b9616d42d8858906fa23cc59087e9181202341e68a7b09a21eac1e28569076601b43d8884b0cca1ccc48789750bed035602082c50c1601e423e8085088210e403984610072085c11d808900f6109c05880270205033602082c5010a110421c807308c200e41fc83fb19b216e41ad80271212035a03cc085088210e4039846107f20fec01c8041058a033406a80cd010a00e4220843900e61fa40208217058a2c846048079010a0fe41fd803918120df459082a500e60fbc1fe860b0b9616d42c4821f011a29ec2c3886280f308ec0b6807b00f2109c092802916e103562dc835b004e242406b40cd810a0fe41fd8039054a01cc1be83ef07fa010410b82c50c160bcc0448cd90b9616d42c48c09043e023453d858703c9023616288c5116201fc11b40858c16253c604407380720fe41fd87e9119a182c0668cd900e62e0c073894f181101ce305804107f20fec01c8217019a33641be88cd16420bcc05484610fd20fbc1fe8527181211ec1b38c25011a035421185f700e629642be858f06a217d404283bd0b1200a42f5815b084d039e5548bcb04ba15d206acbd707de0ff406a408d88c2182c604836708f6010410b83ef07fa11f417282f90d4a17dc52385b9020a09342858169079a17ac248808d08da036a06acb2109821d7c56286e4819b03341b38c08819b182c1fc83fb007223cc06a847d119a118405080cd08f63022066c0a9124616e43f483ef07fa1e646048415078a00a4213807b019a2c8447840d798121e6420a88f1078a01ec014842681ab028401c83f907f61fa446688f307de0ff430582fb01aa039c03d84270052035a073c0a10152118459380cc81af2dc460440d588f63022066c44b18121e6447384150afa0f144bb806d1096216421180730bee08142e588f080e7297452d8b0c80730fec10b8039001e1d640398ba881633024083812516e101e623082c50c4a206c08140738f9200e430580410e820bd452680790ff611840398217058a1e64058860b00820b14526874105f600e410b83fb001e1d64493807300f21e643fd846107de0ff406b885910aa215c42d80e7090a112c4aa8a59152630240668c4f01aa1052073c60b00820b14526874105f600e410b83fb001e1d64493807300f21e643fd846105c60fbc42c88550846302423d8c25082a03345eb86fd14a603fc41740d7949a1fec2308927181211ec20a80cd0142049448486250cde013446740b181620fec0078759124e0bec1f783fd090a112c4aa8a591526302406683c500da324c0f687a10afa2cd442c8857111a313c06a40b1816207b42ea40b18f92182c3a08a4d0ff601cc17d83fd10b22154211858f06a23024539847b016103560f28a52818725944b185b903be058c30d40798b72182c0208a4d0e820b940398c09042e1f9c1fd8039001e1d6416282fb018611ec0668b1f123e149c06a892701ce01041fd8039001e1d6452680730c1630241f78bc3058a085c3a082fb018611ec17a87e7019a247c2d2826f05ca2c7c29380d512c61a9449382f907fa041c07783ad01ea0284037893b02da01e425c84fb01fa246406b8bb481eb0b341f183d707aa270460a84650e3903be02082c5042e03344b18c0905c629cc1a8830309ee227c050806f02be27ac0b684c115be196c21187770986064c26640e7877a032c181841d134e047a06ac57d0ade2d8c2398b0508ca1a42066cc09124e16e40ef8163175212d416687c909ba03341ce80b181620f12061c073042e00e41fd800f0eb2249c305874105f20b9400c81270186149c604847b00be0f141f183db07be00f460a85b508ca0b3c38e887f16523372061c0410c162f0c52688870b1a2e8c093800300e600e4007874105ea0bec1f783fb07fa0fe41628c0908f61f9c352816306b621bc054898115be1dda039c041042e00e41fd800f0eb2249c3058741149a0b1421a8c090fce01cc2c981df1752030c06a812717010356593813e80e730241b38f250c1601043a082f5042e) (q (ReplayFast.packedGroup 6 0x2f8c7c68c53162a18fc316900f01560fcc38881fb0e06061c5dc408196ca2da43184079958208c466d894a80e7302423d8375069a1f2c5b78a29078e25944c28a2e8073009c3058210804f302401c83f907f60df43f488f30082085c162860b14ae01e4040859b0b2616340138b270fd2000c42c84c102da0e3c0378082804f009c13b808d194d009e1fc83fb007223cc1be87e900e6302423d860b0082295c03c80811746163406685930b36233459383ef07fa085c16280a3164e1fa44798041058a050438e86a5004e26344c9826312ee1f14577896f0f462b0a013c2d30eee00144ae80a901d2009c1ad40a38a3220c42be808b05a60ecc18884f301460bcc23d87e915162a2435280fd075211fc0938ade8147028c67181e1122e25d43998a1c8147295c3e2896f0f4201b41f78b270a323fe42be86891f0e3dcc79c8f251ce602145758c450f7a397c71383871c2a0c8c3508825102e002c394872d0dae1e3c5d1858d0b26166c604847b07fa323c61881c517c604b42058743014610bc21583bd0a720d447f487270bfa130a051c2f308f603f423f812715be21fc1c7866f072902361d5897d000a15f44bb82d2810712d405687c90106213c2be847e8117053c520895d0f9a2ac404480ae810b09546d2408180f2182c02083f907f600e44798a57181211ec79c8e5f1c4e0e1c1be8e1506461a844128817001601cc79287290fd223341f786891f0e3dcc10b80811fd216e404684b104de13540668ff90e5a1b5c042898f15de3ea44bb86950c222bac12a8da4810b0fe41fd803911e60df430580411ff2397c7138e1506461a8441284d51ce61e3c1c38817010a0e8c647408587de3dcc7c386890082397c1fc83fb007223cc713838706fa385419186a1104a205c00580731e4a1ca451586d71e722bac04080790c16085c1fe88cd0fd2302423d8a570b72023404284f3096209bc7f482c51ce6033462287bd07ca1d0c3a4809d120218fc58a834f025a3ea45f1842f14ee07140458cd706222d7c3bb876114fd022e7138e1506461a84412878f1862050c6d2408589623fa40208e5f1c4e0e1c70a83230d42209440b800b1e4a1ca459382c5028e000c6698859098219a43968ff902da074440e84f312e201bc1b088a31ce612d430b878f09ba2af44b285f90116134c511818b1f522cd459b8aed15062a1c1f58c8f0109023602080810b723fa403c860b07f20fec01c88f314ae302423d8f391cbe389c1c3837d1c2a0c8c3508825102e002c0398f250e52233459387e907de1a247c38f7307fa085c162808d0006334c42c84c10cd21cb47fc816d103a125427989710dae01bc73984b50f1e13744b2808b14462c2c0c58b35166e096454189691955023602080810b723fa403c860b07f20fec01c88f314ae302423d8f391cbe389c1c3837d1c2a0c8c3508825102e002c0398f250e52233459387e907de1a247c38f7307fa085c2798ff9049a25c45d385d31ce603343c7872d0dae02347b986891e72010472f88f31c4e0e1c1be8e1506461a84412881700163c94394872d0dae25c4739878f09e63fa44668b270fd229044ae80a3000a053c0208e5f11e6389c1be8e1506461a8441289711ce61e3c7f48c0908f63ce41c38817119a1a247b982c502821c744c786a508ca3ea43bb8695015218441ad8aeb00522a0432b83c4814715545858b35166e0fac1358b251d0e3a2434388df0c7228843c08257108502361888a8115d62c946228b0b0f7a263c1f28fa90145022e0208e5f1c4e385419186a1104a1e3c59384c110b219a440e88a31ff20e1c40b800b1e4a1ca4669872d0292051c0a0898f0d4a3ea40c289b71432076c4e789cb04ca0fac6478b3715e602164b4826b0be102061f7808117162e3c2e5808d1ff201e4305804107f20fec01c88f314ae302423d8f3900e61fa47c383fd042e0b145668ad512e20334042897710aa1f143708b35166e236446886790d2618e461d40859ee61a240208e5f11e6389c1c3837d1c2a0c8c3508825102e002c79287290e5a1b5c4b88e73119a2c9c3f48ad509822b1c5c58b8f0b96258c23d82c508460b4c002808501522834044835b083a00b401340858082397c7138e1506461a84412878f08f60e1c40b8f730bee1d4c5458a770d4a1c747d4886b0aaa0fac6478269166a09ac4d689691d3a30c456940278052009c2bf81010cd626da040c08d1ff20fbc039896300f2182c02083f907f600e44798a57181211ec79c8e5f1c4e0e1c1be8e1506461a84412881700163c9439488cd164e1fa43448f871ee60ff410b82c5010a3ea40458a2b15d61b5c2dc84f312e239cc3c780cd188a1ef449989a11f1a2f8c0e2808119ae1a1c06a80a91562220434b8423150e1c744ba8a2281ab0df459387e904760d6c0b680270982232a066c041183229ac050812515be27aa045ce5f1c2a0c8c3508825011502363058217174e0932045c08b07d632ea045ce5f070e385419186a1104a205c64e83ea810b258c593842f131e252c1b68c7a810330c464740798c1601041fc83fb007223cc604847b1e72397c713838706fa385419186a1104a205c00580731e4a1ca43f488cd07de1a247c38f7307fa085c162814b028a0b9c0a68a4500f205044c9871d131a263c3528fa90102258c5e7868f0bee17bc2e580a90b02) (ReplayFast.packedGroup 6 0x29bc3658c07121a2cc41e882db15ce2bc425886c50b96204c30782c514da297c532811508c21174217842908ae057c47788cd053a24c41a4841d023a0d6436a806d12fe077441b896502a5057e6038ae715e212c429782b30fd620440a9895d159e05b426087d305a5054e5598ab502ee26e419581530342287c0e7897e822b25e46044113822a044c174415b82d629220abc88717462f620a7cc85137105362118ba105a505266058aa9072d051e6038da5109206e201fc03d007e040a0a2c51d18be0bfa09fc3291b4904de17d892317b904b65fe899318fd041e7138c62820b184c5e687ec81ff2f2c60540f58082035436385cb127103be06a85110d8d039e34982390b96086436240e18d2608e406bc5cb0f4d03566058219174618ca066c475092103264f48c0a8187151c54c40a39746028a05dc0cb083902be4438ba30d8902ae16284bc8147098c362409781fa1acc23389ba812b1fa43f182b080f3397c03c4093820e042c1de40918f1e2ae2045c00d002a25ea044cc75188a2ef4618408187661bb203dc0910492015405d80c9060901e65f184af00c5001e0038c0680e708845b7403988ca0b3a003c0071811009e5448bac800f010410b82c5007202841dc80270b7201bc0b68097024a2d6c0ef860b090611ec1108447000e11ec013860b0082085c01c8097058a077c110845108ae111c24185b9014227ac143883d093620342e9856f09d614f4593898f00e62332003c079098a1fc459384b917ae2c2c5b189e317de2d5455980068073009c03d8c0906f2182c4da8457042e126c23d808108fa0b9452687e9101a0b6c01c82f310aa1f142b781ed01960f0416683df196900e6013860b1812120c03d8379136a2a2c02082170936240c30389d90c12020423e82f905ca29340d881af00722e8c52b880d0b720b140448a450d922284608845f06a22984049899f0115024e522898103761a4c50f809b09650226305807b0082126c013821712060204604860909060de430389b508ae2a2c4ec847b08fa0be41728ba3101a16e416280930b9a1e442758b27131e2b045848aa512ca1f7414a80888127182c10b849b120620344cf888b1112171c045c4571516126c2e6879109d62c9c0d2896512c6137a040c0270c16010410b807b0936240c01c88871746295c2dc82c501022d5c04589810fc63024304848308f6181c1bc89b50eda1a941f4808d0112000c4bc856f096a2c9c26084d702da228c47484dd09a6289c1ce8284811b1f1446c88c081131ddc16980a9000a022407482cd0202017c01e83c48117009c3058041042e01ec24d890301022d545ab803902ae295c2dc82c5047e2214349886f071e026c0b18c090eaa221c09b80a91746182423d89b501c6020c04588590cd20e52045ca77152a108c16985910c6a25344b2831705aa0d7c15b40838fc6221c0464081804e182c020821700f6126c4818039110e2e8c0ab8a570b720b1404187e3011601ec04086071811020601c80270c16010410b807b0936240c5d188871302020c3f18a570b720b144ec8199181218245e88081028e05243348093012a19a442c8ba3110e27645e88b770fc6126c2dc896514062584474896b144e0caa04ac94b047605b4658848d07162b8c47e86cd0cf1024e334885911c602a411d816d0729020653b898101021de44ae87f518520b4a045c23f0d2621bc1c780a90136058c4ec819911c61d545228a43147e29041d98a9b11fa3024304847b136a038c0458423011b1fe436187a081171f8c33484c107160dc457184550a6d020e013860b0082085c03d849b12060b142a483b90df227644a58bbb1811020652087f51852108a03dc0270c16131401c89e300f62f343f88b27170a1b4c3f988310b320204604800788f6010401389e3156a2d9c30584c5179a221c10b8495101a174c5d185b9058a06640418007004e182c26280830082295c59387f10b7205b40b1816b0982022c59b8b35164e29dc4a687cd0ede21d45498975182e238c0dd82d30bc60c02045cb6f117a08843e6809b0126022c4f54007847602a44718975000e21d40e1894d110231a43c9896501c1022e36a87f5117d020e5938041042e0b1430585bd070a08fc1d88c3502da26041ca8a77153902062418c0880f7010410b860b0c3a1f9c23e82e505f6293401c8027092a20342e689e3174616e416284c500f6003400981910136024c61b81b313d6022436a816d036e2c9c63f84c1052220c40408c09051a2604245848313b21fd4414808b07620e5203dc0270072182c03d8041042e182c3f3847d05ca29340138495101a17342e989e30b720b141c2837d02d60ee405489d9010615f4604847b06ea0d343528a2918f22e240684083898a2c9c28c407b9812120c03cc041042e182c30e87e7004e278c2dc849518122764262847d05f62c9c0408095158208c423d8c7f0afa20c41728a4d101a17342e98ba31f0e13cc7fc82c500e6020c01683a904420d6c03d80a9014e252c53b80790446030c284841d00062b7c10240838082187473980851e4a3ce45758e5f1c4e002c74e84f10bba385419186a1104a1e3c3058c0913b211ec01384c518fe15f410b87e7164e20c423e82e516de26d42908a29158208c45458f7313123fa43e686890dae2ae43de8da507ca0ca40a18743038a))) (q (ReplayFast.packedGroup 6 0x1a243e4882909fe14a410d80e11f52253c661816e81b306fc10282d30daa001403d841d059a047c06f8c930afa140c27f80d902fa060c2ef41c983ba077c56140e185ee01d44d9408f82a20fe417b80b301820a4404782c507f202cc060829113320acc3d381cd04b1023e04780e100020fe40a887c7002e00542d5816b016603046018c0705ee02fc14881c90ffe054400b80150b5605ac05980c11806301c23d83f9017202fc0008291065e2c1403a828906550726197824d160a1c744ef807501fe1bdc2e583190592208441d876a81c3138c07081cd09bd03862e5824d13bd023e00083f902a20b146038595039e005c00a85ab08f602cc05c80bf01820a44114826b051205441628041052205ac07080c10166301c60083f908f6165413581c9011e142420e8229180602fc000832b08ae1fac15a812104321b5410241c998060b1427184df045e154c0e482af05ca0be460a892918ed0cbe2858509083a0b14020847b08ae03c43f580e106b2048402a894286570b14020816b01c2023c284841d160a279c07f84b5157e01545a18a50851302840788b050e3a03fc55f8a51060a01b425a83bd09be15f4111426b82d60b1402082f7049a15cc4ef82050b961b54271807b096a028414480e0839f0c643ff82b30451070e40e8823165205b4124415187f2266c148815105ee09ac4ef82191139067e0368aac82a30fe460382f70522031c07f8151129e30220a8c3f905220fb44cd826b058a0bdc4ef8219056a0bec00089c5018e03fc60380bf02a22a2c5828c0882a3264c58f89630ffa266c17b89df03ba077c06381cf0386129417487ef02a228fc521819e864f2f4c1d5419f8f8a1b9c42840d7833e035c310431f807a0ce218bce15065105d637a81748623389c32283a0813b0c4404e429187fa27c212ec4cb06de097417b84610b2e1b1459685cb058a301c582829100910c4e4668ad8833f067c3294311800e1c4a187c88718150c364ec8c0a835b06b46054305861a302a096c12d181502be0578c0a8147028c60543019816263c5c2857d0c310bfe3e78c0a820b041460542f79746302a168c2d11815091e1238c0a85970b2c60542e98d1a302a14ec7d718150a5e4ec8c0a852b2e146054293904e302a148c76d18150a366098c0a850b30bc6054277983e302a137c3f1181509b61b58c0a84d7158c6054269863e302a132cc7f1815098e4f68c0a83330664605425d93b2302a12cc5cf1815095e5898c0a84ab2ff4605424d8fee302a124cb3b181508fe5e78c0a846f1c9c605407580ea302a11ac763181508c64ff8c0a845325bc605422391de302a10fc8ff181508764578c0a8437146460542118822302a104c599181508162458c0a8407098c60541f39566302a0f8ccd1181507be5a98c0a83db2dec60541e596fa302a0f0cb4f1815077e4448c0a83bb222c60541db93c2302a0e8caa91815073e5db8c0a83872f0460541bb956a302a0d5cbe302bd06960208215138d065e197861e8327397c10181c51ce601e20c8c2c5013603e20bbc7171431057e7c3868917c105562be869a829f11843e0401991ce006400f862e829b2c9c32d40bb84e61a4a049c0bb023501ee0af8c068093294c024403d80822d6c25a4009801223d402082c5007a029c00482190d262b640d88c550c1e227460481af07ee183c1bc84a11412065c466847900f618f201ecc070326001c6058ba30012086456c87e9058a3154307889d008206ac5348a6d14de297c53281150126002410c82c518aa0bec307889d15b21fa40aa87a10df606940038a6914de297c249803d08c2064452a80490452172c4b2873f14422bc40dc403d8012086456c85310a6a14ec24986fb058a315417c82e5034a06bc16d8a5f164e05dc4b284df0a161e44387813901fa11d434f8489189600f41a3409384c60004466809b0d2606ec63e8ba305f608642e58b53029e08ec1a881ef02da30241bc847b0ade024c56f814d164e13020ddc73f107207c450c87170526170c38641b98f3a108a0d2c0070fbd068645a88b71465064e0048c0711ea2cc2004c0091746001c6054191824e24fa0c3c715080d06160e2807882bf049c4a041539ee61a2410e4009801229bc53487090e16001c061414f8dc628f2061c75b18150026307800907060e0429d8c888013001c6058a6914de1b2c6038b31121a0f445738af10962204c1628a6d14be002456c8c55037a23fc17282f91022030c230845d0f2233240a940c3800e302c5348a6f0d962ad45598c07166224344098af1058a00240de881115b206bc0d88a6d07a223fc37b8ae709621b142e5860f14be299407e80490fa6302450481531422259432187768013001c6058a6914de1b2c55a8ab3180e2cc448686f707a22b9c57884b10d8a172c409860f058a29b452f818501fa030c0038a6914de1b145098a6f14d2001c1e882c50d8a172c36584b118162acc55a86f7030a301c07e8965030e151c5788a650c1e2cc44868a6d102623fc15980090a520b6c52f811509462df4500815f180e0b1407e82f708ea04ac34f89190a2608cc4258acf00da12d408f803d0daa1332061c14f009226e40a9866f190a0bcc4bb887f04661074159850911de1382024c049151a030a0a7c0fd014e0cec0a74187891e136c119803a830b08540038c0b14d2) (q (ReplayFast.packedGroup 6 0x3e2077c30d008203ba084c10f0212044a0c1c20b008207da06ac21701a9027604e80070e75060653b8cae82c3001c39541558c923022049c093180d042e2b781548163042c05841598bee1e5a0abc04106b505460f882d082930b14484410d85ee0bfa079c1591811038610582c081bf0b1408140d982ae302a06bc5970291012e0258c0a807317fc01c40d380820a6a060c00704d902fe17b87848173085436f40b38082170204bc0410dfd02460b08c0880c7018c604408f80822d6a041c0411731019e0208e5f06420e1c64d8e26809330241fc80670c260fb417b8291018e13cc024860f1d3a191c72f80831c4e0e1c7f484431f521a247b98f871ff2023c033808300923ce42ff86050c1e0fe430983ed05ee0a440638647058a3a7472f8e27070e10dc6038f73016602e405f80c10002025c70a8da515ba205c5fd878301a63a742ad81cd1e4a18ec5758e730121034e12c84df00e2028c2828993060a034c01e82930e31025e3238e5f1c4e0e1c19188eb102e2fec3c183291b49023e07d808715ba3692043c81711ca3242024c3ed07f2019c30986471cbe020c7138387018202fc05c80b3180e10dc21682f70522031c3c2888f047a021c70a83230d42209440b800b05a20fac65d8c9d07ce132c3118341058a03f418587fb12463fa42218fa90d123dcc7c3846900923ce41fc80670c26191c06080bf017202cc6038437085a0bdc14880c70f0a223c11e80870d42397c71383871c2a0c8c412881705a2363c1f58cbb193a212462883151b49012602c8049012d021e309864705ee132c3118341058a188412c84e30a12107442086f515860aac18284be81071a746034067980e1a7460483f900ce165c1fc8067099605441f68647058a0a4411e81ed03ca172c45680bf180e11ec352892301821fec71388491fd21a2417b8f731f0e02cc05c86a10106300c12c84e30c4207340eb81d3111e0b4406b8d8f0d660d042848fa9140a0c2c25a841d00be31e40438579066a36940ec40839c2a023c7928e2707da0fe43238e5f00160e1c19188eb102e1ca43508067099605441628291047a07b40f285cb115a02fc603847b0d4a248c06087fb1fd21a2417b8f731f0e02cc44782d11e720d041f58cbb193a28ac57580d71f52025c02c8cd518ce0c2c20e8b5b0106302a04bcb27180e11ec1fc82f7017202fc060856f155a037c57e83c718f2324c4bb87c909fe12d41738601012d035e000898f129a29c443a8a8508aa1a8c59a87a91559023e033815101820fe42658c0705ee02cc05c80bf0522253c469899d047a172c162825d06820b4452984150601019e7c383ed1ee61a2474e80411cbe389c1c3808f1b1e281440b8bfb11ca28ac36b8f39180e05442ca8e730f1e0b144248fe907f20364284850b083a053c7928aeb15721ef41f280f31f0e0fb47b986891d3a010472f8e27070e363c502881717f6239451586d71fd21654739878f1e720b142858509083a053c7928aeb15721ef41f284f308f621241fc80b3017202fc14880d7079e15bc70a8a4f18f20fac0e284b500f203f47c6842f18a63ea43a2815f1546019a06cc1511f0e0fb47b986891d3a010472f8e27070e023c6c78a05102e2fec4728a2b0dae3ce46038595058a1a8423d884907f20bdc05980b9017e030426f80d91e4a03842b78aad0a6201b43f682b30fce086406f8b4d09fd03867c386890dae3fa40208e5f1ce628143c78e9d1c4e0e1c40b8bfb15d62ae43de83e501c103ce7c386890082397c7398a050f1e3a747138387102e2fec5758ab90f7a0386713868912a6314c6d289b11f1a0c440c9824100c5036672f8e27070e281440b8bfb1ce61e3c7f486890ab6151c70a8c8f149e1e0c3de83e512a6314c7c6806307e9023e0a884f31ff2389c0208e5f0016301c2ca8e731d3a11ec7f483ed0d120fe417b8f731f0e02e405f80010522023c70a80850fce0c8c1ab88eb0f1e036428480e101b2142c6038509083a1f9c1f680bf08f62a4416283f905ee02e400082910432077c10181c9056a197c17d82e505f21e4458280ff0dee094432c806d023e0ef436a857d13ae25dc0f78a3503ea1f82070c0e10afa0ef463c8f39145601b43ba87190f06037c0b78fa900ea03fc4d987e5157d03861fc82f70522277c0a8850b0a1213cc74e8c0708f63fa41f686891ee63e1c05980b9017e030400080e105ee277c0f284a30fce000403a80ff12aa26cc55f865f197a1f945498a85033e070c10d890f0f4903867d4894f160a11cc79284650bba1fac29780e113263ce45758ab911f605ba070cb270fce1d843c5822304ca09245cd816d064a0ecc17380f281bf2bd4578831a81b3023c3f38e1502a213cc7fc80411cbe3a74603847b1fd20fb43448f731f0e0fe405980b9017e030400b801100020a4426f80d90a6206cc0db81b50302158420680df03be080c32f81c9043e36942be8267077a3ea403686f704a1037e26f85310fce165417b89df0b960d040be84ff09fa15f42bc85670bbe087c08680e1129e157a06cc0b30182054426f8b290082397c60385951ce6023c70a832311d61e3c713800b1d3a0fe404283570fce13cc162847b1fd20bdc1f68f731f0e02e400b82910fda14bc15982190f4e0be42e584dd068205b4119822d064a3a1c42a88590e32192c06c8b291ff2) (ReplayFast.packedGroup 6 0x2efc39480c91d3a2fec2ee8f731ce61e3c17b830d0512079479c8aeb157207d453b8fe90d4236940a18c49049a0e4c1f281fd03f6061c38a83711f0e054a0fecb2b0532032474e80410d421c0c1fa866b173e07f41a942b388f6032402082c505ee0bec48e84ab00920c1c20e856b023a017c36a82cd12fe067c3a7816d153d09b617b82c30962183c13680c906d2022c3aa83130082397c713800b1e4a0e1c00881151c2a0c8c4758bbf0e5209b40648e9d17f61774307852f05ca3224024808b06d21d541b08e730f1e3fa442486a1165214fc6048f3908f628241b58aeb14523dcc55c864103ea1c640e28f87045a1a243f383e5057a331c7c68c5306e2054c6d281fb0712319c1598d8f10aa0d52189c85318110af60648e9d008204f46d242b380820b144df8a0b061509b6136860f058a0acc17b82c309620c3414485cb022a010400887d9057a322415d82f906262ca41b787d905ee0c3414485cb00820b1416c809b04761a4c0b6808d130232c4002895d083a009c32d80c286df0adc28f81630f9217ac460828b09d6115c5168c088627183c17b82c309621bac604426d8c1e01241c08b6f181106c602080a1058a0bdc1368be511750046008841d18120dfc032847b0ade032a008c1b1002200341628c0906e60dfc02e80650dba19bc307831308f60acc1b7837f164e15bc006801106260c3417b837716062bf414843778f1215fc173824a86e33fa4551832e86df0bdc3fc86d513ed0c4e10c82ab06250dae24e82b70d5e0c1a1b4c013002e084c18943618c060be4297435f8e0636940a1435d869206ec161433789ca0eca114cda503660714114403b8b92029c38d803b066e0b3213cc5d104f10d6e250809f056d0b3e2e282ce866f17cc4ad41d99c2a0762011c023003e0cdc67540fb9cbe33140314007800e03ea119c0070465086e003821a84cb001c1324295800e0a52018c0070061072600381c88693001c2cb40ff800e03fa0ddc007037507ce00381f28327001c0c940ef800e03ba187c007061d0c36003830c835b001c0d64305800e0c12096c007025903d600380f4815f001c0574145800e051206cc00701b1028e00380a28187001c061410d800e043206bc00701ad0416003810481cf001c073404b800e012a17bc00705ed0b7600382dc82a3001c0a84247800e091a165c007059501660038058868f001c41f416f800e05ba19dc0070e610cd600389528667001c5fc432f800e168a174c00705d10a76003829c8657001c55f4297800e0a5a194c00713890a36003828c850b001c1424277800e09da137c00704dd0c9600384a2817f001c05f4269800e09a218dc00707fd0c5600385de847b001c11e40c7800e031a12bc00704ad095600382548623001c3cd423f800e08fa11bc007046d0c0600387de85ff001c21d4071800e01c217ec0070e7d01d60038074846b001c11a421d800e0872108c00704210b4e00389de85a3001c41942c3800e18ca104c0070411080e003820283e3001c0f842c1800e321a0f7c00703dd07b600381ec83cb001c0f241e1800e07820efc00703bd0aae00384ca83bb001c0ee429b800e27e20edc00703b5074600381d08527001c4cd4291800e1b2a144c0070d8909b610c820b117102465758f8701223e1c63042299cbe19341148be284d7397c3508c6e84832ae42a741d391d60c8c1618e148123397c63781c5012232e40e941559ce609040aa41859cbe328c0c241559e4a397c0fd8bbd02a9099e72f8cc1095e1c12131c3db00be11dc1e2425d928a17ca12cc47b141d094660380650231093672f8c6f030908a65de866c8193001c0648bd703b60e5a07dcf870d1203ea0cfc66f0cd61aca09ece15189239cc72f87030d422c1a03ec007046238541918da50612249409e8c09049a363c17e8af91e72165c390823309960bdc0208fe90c6603247d4807d07ce28ac4598e5f1b1e301c0928da5027a1a243508053011e29542078e271ce63c947b981b30cda059c0318229033d09362cb84cb05ee0544319419f8d2a067a124c0a10c4624e2119c59703a2266c1994231800e01044fc82d7180e165c0b582f7047a172c09280a101ce015449c82a1024230220b0cc5102c108be79289a9188d08b63448994845331d44ee42239c2a0c8c3508824843f05ac16b8a311271085e60480a10136327c16642078c260ad2102c41507962c6a0fbc025003a22e445d82190bd907d634489dc83573dcc0d541d98d420c520b0c1c502c1075e169842312ba20620e9ccc118c100fe162820b1126329c1d54031810e205c53c8058805f0b1401f83c5006200bc06f41cf890a25120e1c0d1182903260f981bb019106de05a897c8193253406441b598621a8458341998a2a0d2c19c40c994ee066426582f703b6277c0f284a301922f5c5388a930fe22f5c4aa887508aa1e945a4419997ae0bdc26586330376076c4ef8a61021a30843678a0704610326604801b0082302460380c9194e06d2064cbd7131e08d454b8a93090a06640648493164e1fc4604856f06f20bdc265839704c6248c251887515e2183c40a8a85151e0974425806d078220ac2a2889f0f1a1ba41038a2e836b14cc249856f0c1e0b1418f820b0d720d343928b328367301c6d288490629067e620873083270bdc31183aa8227263c436410f8136)))) (q (q (ReplayFast.packedGroup 6 0x28451780e7018a261402a827f182a0be408e40758012015c0e88fe903e230240208e5f1c4e002c0088f251d3a13c479c8e731c2a02141918a2b15d623ac3c78ab900cf07d419188eb1c4e01047398f87045a1a241f28da50676312462981851f19015e004828d1e72302402080111e4a39cc004800d002e00b40428aeb1d3a397c70a832311d61e3c55c8e27001613c45158fa909e63fe41c3830d1f0e00a43448117026a05bc19482931fd100b65ff88e0802f005c0248072802b0a4c4b187ee801b302400482f7061a0854020809b00220b640068013058a005410e83491d3a019c07f8fa9101e3dcc27980291272172c16981c90b7e171408287ff040e0be417282fb03e21a4c23d8b2703aa07340e085550afa00b40138adf0202037c3e6818d0cce115c3c886db17a500b60bd841c80533fe471386891f0e3c9479c8c090082397c3508e731c2a00a4042878f010e2bac36b8ab9045a05bc1a78fe9081608dc16e8ac302be0cc41c8824c802b010404d821505b2002418682c505ee005474e82ab017e0d7431180c303e62b0c0d2823b100605b45938663052a1da40f488e9105a1d9a00ace730082397c016878f00120c341888fe9001a004c3448f87042a00447928f3918120b14350801518de1c645de80570082026c10a82c50d2639cc72f802d0f1e005438c8e8911be1a1c4048cd705b20044004830d05ee24e407a8c1d0c4607cc16081c9115622a418c8b27025a198c4af8b35166e18e202bce1506460c845df808717f62bac08385a901923ea44078056805b08540148c1d15ba3692014ce150612369200ac009061a0c447f4800d00261a247c38f391812010472f82f7002a0324155807d1f52203c311830b1ee606940188e1506460c8200ac0111e4a3ce40e28009061a0c447f4800d002a1a247c38c0908f6010404d821505b2397c16286a11322022c25580671c4e1ffc17d8bbf010e2fec57580f30052010404d8215058a1a4c60482f719aa319c20e8ade8053008c660822d07ca0cec6298f8d17c62aac7b981fb08ba0e1428e8e1502da0db41fa83951f52263c1428265058220b43f2402399821a0434a833b045a0d3a008cc09129e03240118215001a005425582f900121f9c18682d9021a026c162847b06ce04cc05880110ce20f1403687e5058209da011cc09129e03fc17b80230432084c3118114804730244a780c9058a0ac40118043005a00a423d8461078a242420a4023808230244a780c9058a0ad417c82b106021d940118c6b0f32120c25f8049056e058c03f851d180202b418d812f0629008e604894f01921d9416282b505f2008c008807502c60adc024832c80eb0c043f380ff18120c3416282f70cea107433d847b06ce053c07783c500ea01b4160810d0fc904ce2e285570071045660484b708f6120c02482b7022a2dd2097c5610805045623082c5014224240218156819b04bc0998254812b31246d2408d858a084c0d182ba80af3dcc02c402388d60b3a008c041058a0812004c00900220c0402b40118012015c064860f0012004401187d90092120c60440578c1e253c60440238012151c249804100460b6c23082c518aa1e6416680a102921a4c1cc839f00ee137c06687ea801300443078009132e201402480c917763022004cc0900ae0aac04683490011015e307847b06f20604008830d058a0bdc1b48a0900ae258c597823f05d2023410c81bd012a045406340579d3a183c00883790012015c5048f731e4a04f402487d90de6074c07f8fa91ce6010472f878f1e72389c1c38bbf17f62bac55c822d069e1a247c380870dae3fa41f28e150d423694624824d02be2a8c197413d801203fc5dd411595ea25dc5818224811b0a4c18682f705a5015e10981af0209002602082db011a086416282ab18aa0b9417c814b06d23a743078011012a06f40ee81df022a385419188eb1c4e3c941868e5f0d4239cc604847b06f228240c081ab02a6015c00485c7142e08d454b8da507ea050c3358703027e3a1c7448cd70d0e22ac46f81a912bd015e70a82ab1d3a08641628c5518123ce430782f905ca1fb47b980411cbe389c0058f25070e0c8c4758bbf0e522fec2ee8f871ce61e3c57582411fd22ae411683e5058a0b6c7d48bbb069e0124466809b0d26015c09e415398123ce40a941ab98123ce40fd81539ee6010472f800b070e2efc3948bfb0bba3e1c739878f15d609047f48ab9045a0f943508da5189209347c6818702a60dc20a5c041058a261c4c48cd50616015c5e9841d0ef504fe79c8c091e4a052c4048706827b3fa479280411cbe04fc0e281ab15460cba046c04100220454307830d058a0bdc14485cb04da1fa409e81fd181211ec1bc8bbb030201243ec88cd037a026c349823b011a26040b689930cc62c9c26089fa83fb07f402488cd05b20bdc18680c283fb2eec604413d801204f4186876e827b010472f8e2700163c941c38011022a385419188eb177e1ca40648e9d17f61774307826d0fd230241bc81af14123dcc739878f05ee0c3414481ed03ca002479c8aeb157207d416184b10b963fa43508a61056607f43448a17152e36944b48c49027a09341c983e51f0e3e34629837102a607ec6338227185107f6008860f022a09b46048379035e28243548a610082397c713800b1e4a0e1c70a832311d6) (q (ReplayFast.packedGroup 6 0x40c23084331e4a3ea43448aeb1f0e0512029c049060d0146604841d025224a41a5869115b5011e604847b024e017c1ac402d801e0034604847b0006184c186831110ca009c17b82190fb201c41a68049060e172c1a186050bfe01040b582c5059a028411c80c504fe1c04387875c801f000c604847b0c262194013826308ae00b43ec80d5069a128402487cb0c6e003c57f8c9512ca19bc53b8b27137100b622b8c0904c60034001847b0c2621940098027861a0bdc2588765013603d2009c30d0006184c1888041070a05ac60482c5001e00442e5806f059a12d466780cf09c5004618682c5015e072c15c400d800618142ff8c0908f60c34309804102d60b1417b82e5053e0e1400880010092125c19687cb060e2594006811104c6115c1668c95049201bc07e82030b9616ec3308a4707c21242006c01100120c3400186131812125c0248307083a1f2c4b2832d069a00042ff829f05ca11ec16280131516009c050888101e20b342e58099012e15f42b380cd01b6003407b4027861a000c30985ff0fd6004424b8c09069a0a7c172804105ee24e407a85bf03761a4400684fe8027302400480030c2617fc302847b008205ac16282f7192a0c1416680a1049203f406282030cc21a441f0861880230c3400186130622010414f838505ca18142ff8c09058a0bdc008809b034a03d42df84b1004e000c14f80410d120b64004830d0c260c4417b809b01ea0b040dd84b11f0e06942df816b058a039c0098c090bfe18141c282a71d3a0b9423d8e5f1c4e0e1c7f48f3902fa00340bf812b04c6115c48c828f001e01346d28f2515ba2efc0438bfb15d605147d48bf50f8632b449a4027804e0b64004830d0006184c18882f70082026c07a81f306320a7c34482c109623e1c0d285bf181217fc3028385054e3a7423d816b1cbe389c1c38fe91e720b14095826308ae2464007804d1b4a3c9456e8bbf010e2fec57581451f522fd41548cad00da0b341ea83c4804f1fac5e986910a02154c27f831509be0d2c2f28345067a01342308bb28023302418680030c260a7c020838505460bec23d886502d60b1417b8765056e0b8c5b687c9001a04ac1318457001e19bc02680110142092407781b101ce07740f986d500ee2b0c18c8491023e324c1ee8ae10f110046604826300060a7c15182fb059a0c0c1ea8a73078a15f403684e6801f04ac1868c09058a040c496814901520b3425a8159148e333a006c009061a000c30983110bfe1fac3e4829f05ca1814604847b001a172c2df8bd30d22154c26f8965073a107400780a111020b34023892c801f107417b830d0006184c14481dd05fa0b04162802703ce0532006c2fb008205ac16282f700de025c59384e10aa6036c60a828b118222ec0ee86d51586095c2be847f00f5000e604830d05ee003400181410e3a263c4c981c908e6005c16984650b960a4c0078349017e12c401682fb05ea0b9417c82a1054a1fac0088097106a05ac16584e116da154c3e489d1182900b6004800f00fa30240068003131e005c0a0847b005a21941be8c0c805b004453388f3011a0d2c02d40118012003c2798003061a0bdc60481c905a60a4c008898f08f628947b98fa91e4a010472f8e27070e002c7fc807d06160d247f48f39010a088c5758bbf188a1ca42348006801f0bdc004830d1812000c0e482d305263fa4008898f08f628947b9800d002e3ea47928f390082397c7398e9d005a3854191822b09e2003c23480511d3a00447928e73181200340048003131e005c0168e15064608ac278800f08d20bdc18681c905a60a4c7f4847b144a3dcc7d48f390082397c35082f51c4e23ac042878f15d62ae40fa8695066a0d3c1c9824d18923692028c52f0956069c47580850f1e2bac55c81f50d2a0cd4116834e801f014c60482c5001a0bdc186800303920b4c2e58011131e005c050815700ca00b40cf82e70e3a2a2c65f814108f6015c5798b0100a2207c0b6800e80af3024162800d05ee0c3400181c905a6172c008898f002e02840ab8065005a067c09282e70e3a2a2c65f814108f60b0c5778afb001e05b440f805106b1014e60482c5001a0bdc186800303920b4c2e5898f002e02840ab8065024a11ec1ac405185ee0bec17a88110afe0cda007c041058a0142001cb27001e30240018052801f000c162800f1016000c006869d11e5003e00182f5011a3024035800d01920d243f880170ae211ec11088f30196016a001c00d00223c9479c8c090012212418680411cbe0b14713800b070e3fe42798057019201f41198349015e3ea400b830b1fd2172c007800900ae1fec10d8b37166a0c341a480af03ca172c05f84b105560c94604800d0192005c491807d00220b1417b8bff02d60df415b87d902ae0afc5b6809701521f2446088d50c72305c3a987f5000633340c5400f9c2a02141118aeb177e1ca4234807502ae003c35b8f73188a001a03ac30d017e05446c782331fd203247d4834900821a8473980a71ee631140fa869506760d3c1c9822880af0024006801118120c3416287e700ae3dcc05385c908ba128406981570d6e0b5407f8a7706da08240518a131371015e604847b00120034008830d00820b1417b821b0afa015c25881f100ea05ac0168375069a012400b8305078e26d43e58307059a119422b8965083a) (ReplayFast.packedGroup 6 0x2b3c11080490f960d3400081e503da3fa40258f731e72184c00c800f124624744958e9d1b4a1a645fd8add0e5a2bac3c78c450e3207d40e28be307260f9419d834f1f52263c51784cf0a8a339a007c55900060024006850b164e0594604847b05e6003c5778c9508ae004c3e484ff002e01b442585d904fa0a0c34840178006009402082f7002e000c012801d00820b1443e8b3d01c60bac14f8358802f25fc36a8119023e0a7c07440138006010416282f703ee230464986d5100e21f2008c073098a28bc10d800f0afa2cdc48e8545078d003e17b821b0afa2cd459b83bd09fe0f1c03687c9118206fc428860103d62b5a006c0030042007418682f701820b4c2e582931001002e109819b02b9002660480090c260d2407f829d1322005c4794009981211ec001802500420c3417b83110012243402589fd0016086410a826905a6172c34e8a8d017a013c1a0400b80123a7473980411cbe000c3ea871f18120c34188857b1b4a2fcc19086f117f60d5c515890d00963dcc00e80210a4a05a47f4806b08f63ce401282c5113a065405585ff0c0a3854184878f0e321e0c7fc869d000e23cc7d482d901361114219810d0d2603141e0836d164e0f2c4a3878880130104001830d062205a47f48f39181239cc72f87d50e3e0bcc17b80c9055606b405f835d015e3ea47b984b10b9615ec2858171151a006c27f8acf1e4a3e1c1a881750d12227c6c78a6b0c9e0c8437887290e5a01645758a810f1e051a001cc0900060024035800b08f6003420e854a801b007c604857b09760d2c59380cb077e0504525878b0f1219bc1628217086203e2005c00b0012302423d836700c1002e0048c09058e049402080a11812002403582f5058a11ec09180550d261a743ec40099ce60024020800d010a3ce40168aeb00223a7472f8e2700160e1c3508e15064620945df83e714560c34001861306223fa460483eb04d607141338043001a00246048f390006184c7fc830d062213cc0088e9d1c4e38541f586a106462094020826b005a021472f800b070e2efc1f38a2b1fd20b1405380d3001e10fc1108445195a3ea401b400f8012000c0068b270fce184c10480190962004c6048f391ff20c3418884f300223a7423d8e271c2a0fac3508323104a0104739826b005a07140428aeb04ce397c0058387177e0f9c515868100460b14645878908ba029c2e482650afa2c1c7f4802f001e110c53b89b912ca1064015824a801f01043508fa90d2a024400740439ee6019a01bcf8706160582011c30d06223fa44c78fa90d2a0ccc116834e8033184c17b88690c62264c101401398120d9c23080090f32000c30285ff0fce184c5938209061a11ec00983110032010416280a1024a052402183a5073e1f6426f883d0d261414283807711d9006620a8019078a15f40328265004604b2016c2c5005a067c7928461000618142ff800d164e0c34604847b00261f9c309831100820b1417b80a1024a05240218399074a0e7c3ec8693107a0a1c03b849111da1c3c34886db09be2174258881f02da03ba016cc091e4a0d9c00487990fce000c3098b2704120c3423d80130622105400c83c50afa30f40328265025a12c4011c99305b2028c15b85cb02c623c2009cc0900263c94024832c8027302400980490659004e7398009008200340428f3915d60c3400186130622125c0088e9d1cbe389c00583870d4238541918825177e0f9c515878f09e63fe47f48c091092128402483751ee61f2c55c896503ea004c0898fa90d2a0ccc6d2834f189206141c940138d4238541918825061a184c1888fe9008239cc6c783eb030a0e4c1f28333030e05546d2401180120c340018c09054e01f405f84b108f600441a6804906ea0c1c166834280230c340018613015e172c00480bf02a212c403e82ad0622302416280131e4a1e642308a99006e23c41d281630021004e0048041001a021479c8aeb061a02fc0a88d8f0006184c03e830b01923ea472f8e2700160e1c3508e15064620945df83e714560c447f4802303660712008c10f056d00360208e5f1c4e002c0048003181200341b383750bfe18145ff843f1e4a1f640088013055a0df474e8cad09e211a2009c02d09e23a7403e8012805b3ce4162804108d21cb441e814a8023000c0208e5f1c4e0e1c0168011055a3a745fd881715ba3692008c02d0022010472f8e27070e004c74e8bfb102e2b746d2401398122ffc0068375026e000c309830d0622009c3ec84310c0a17fc23d816b05ee0aac15380af0b96069404b822116da1f2406c88c10daa004a016c0110616002418680030c260c440208c0917fe00341ba87d9070a3dcc2228fa906ce3c942798ff91fd23ce45758c45000d004e12c82810516004c0e1401180120c340018613062201046048bff001a0dd43ec83851ee611147d483671e4a18142ff84f31ff2397c71383871fd23ce41628e73116608c441e86f11d3a052c5fd8aeb188a001a007c34f066500360018613061a0c446048865004e05ac16282f7001a003c01680470022028404d82cd00a60df415b82b9026e2db415580af0f92172c460809701a20a04145870080230034007802d1812002418680030c260c442ff860508f601040b58e5f1c4e0e1c7f48f39058a24e42e585bf015e3a746d28add177e021c5fd80510022))) (q (ReplayFast.packedGroup 6 0x1e0048fe91ff20d2432580071e721e0a005c00902ce001a002c001180e0bbc000800d016a002c0008ca7002200043f18c07016e24140028b270026000460383490fc611ec072811b00ca1d940a8800e8027010433580811512063c162818d00250046166800102e61f8c48286ec801700040018015002212c46038121025603ac07280ed08f604240208893041615e42b383b700162f4c58280dd0071005e00082c504161a4a00ac001024203ac0728ca70082082c599401180020034603812101d6039423d8251016a004414b82f706c9004600880010fc6125c107804104762c9c0b6813a80231f8c0208349001e0042009ca3b000100460008c0708f6329c12e895b0599003e000810b112500360008349052e010400680110002003414b8349016a003c18786c0801f000460380b7052e01043fd8ca7096a0d240b5847b043e039408d80650eca004c2ac89e5001d004e270830f048d004609080e5043e0c3c360400d8002301c14b8041001a02d465384b508f612c40dd81f303a2004414b83490b9608f2008c21f09c602a4072896502360474544806d0daa286409881ef0d79003e00086d5194e12d4603829702d60b5c23d897d0672224c5d385db04a6097c1a882cd142a039c51b820103fe03940788a470b0a046c1d68490801b056c000400b81760002004cfa9000703fc001898f001a0004007800b0006263c00680010012302404781cf04e225f2005c009001630243ff808f14ca12144c78041039e00fc3b8831f12fa172c036835108261d9c1088202801f000c2588284801b15f4132400b800203242878c0680130004064820b058a00242228891180d002600080c904160b14004843d1122301a004c003131e09940008003181215f404781db008200d414284b1007e25f418f85cb08260d440d04003800203245988c068003301c005800100160bdc5818afd03920b0a000c98f000630240258f73001639cc0208e5f0002002470a832311d61e3c3ea871f1c4e0e1c378808507ce28ac79c830d05ee3ea40068613069207244a78e9d05a63c9438c82930f0607147f481f50d2a0cd41a7839301f60faa006c0031812012c7b98ff9001639cc0208e5f0002002470a832311d61e3c3ea871f1c4e0e1c378808507ce28ac79c8021003a1a84292800f00060c34188850b008205a47f48fa91812012c7b98e731cbe00040048e15064623ac3c787d50e3e389c1c386f1010a0f9c5158f390d42004418680bf015e12c400640119d3a1c643c181f50d2a0cec1a7839300c61c0c58383ea801f3c9457583eb160e02240fa8022801b172c5b9400b9ce6010472f80010012385419188eb0f1e000c3ea800d1d3a1c6400e8021001614947f4871f1c4e0e1c378808507ce28ac79c8c091ff2003c0258f730f0607d473980411cbe385419188eb0f1e1c647c3822d0d120f943a1809d0c7e2c546298f8d06be018a007cc0906f2003c00880ff03123dca008ce730082397c00187d50e3e002471383870de2000404283e714563ce470a832311d61e3c0068e9d0e321e0c0fa8c090c1e3fe40058fe908f608b41f2800f01fe3ea45ce834f1e4a2c540e2832f02be01e41f5400f8c1e302423d83790302002c249800d0082000c0b480090fce008400e82f3061a0b14007821903ba147456c8531189624c44b285cb05fa288457881b90581003e001850b164e05a4179830d058a0bdc16982910c462b3c0f98a8d1372196c0c587810656322c2f786cf03f1003600180091e72000470a8e730082021472f87d50e3e389c1c386f107ce28ac0058fe9164e05a419188eb0f1e302423d8025061a0bdc06482ab069202fc1ae8095035a3ea416984b103e606d47b985cb0a161e0c5468341159e0034307837917760604024865b067a0b2419f82d908020c6a006cff9003a00842928006801700240008c090082397c71383870006008400e82f3061a0bdc1498301018e146c59082d31f52184c56581dd129e258c39e8a2d00963dcc0144001981211ec00182f3061a0bdc006804b00020a4c18080c701ae0b4c30982190392253c44d8b1f12c6005439e8a89030208840ea819080031f9c18682f700020b4c0ef81dd00160bdc18682d304320aac009804100061f547398e5f0012389c1c386f11d3a2fec38f83571456003400e80210a4a3fa4604804b1ee63fe45ff81651e72009416284b1004e1d9458b80ff040e026c0d28f871f52253c17280c50b8a1a24117816e80172b0c593804100061f547398e5f0012389c1c386f105ee0c3400082d305563a745fd871f06ae28ac10c800d0016007401085251fd230240258f7317fe059423d8f3905e60b1410d857d001e026c1218f870bea1a2436b8351113e08445358203002e3c94026855b0ee6075c2f48a8900221aaa00bc6891f0e39cc0208e5f1c4e0e1c37882ab1d3a2fec7fc8aeb188a08b41f28743013a18fc58a8c531f1a2f8c6d2838d0389004e17c8605055d00464b28176801f0c3415b822100921f2c19689650fde1cf416f4001801a2c9c00081df03ba07840f784e88003172c6048bff00060024006800b034a0adc2858765164e05945678a8d069a012411081e503da11ec17980111ce6010472f80030faa1c7c0048e27070e1bc400685cb18122ffc0d28765151a3c94394800b056e142c593893102ca) (q (ReplayFast.packedGroup 4 0xc5c3258f390002023c25a82f104160b1402080131f0e13cc7fc800f1e4a002c7b985c904ea02941a58006802b00040068595180d004e000853300820b14105801301362ccc653401380060004009834d06f2183c23982f1041a082c1628041092614cc15b88cd00ba159407083268027000c000860f058a0de423982f105b615bc2498339063e078c283870f027209cc170831d008a00cc2964011801a000410582c505da0ae40d181a71345003e004800109e63fe41628689068e3dcc05380b30b92060c0b0400d800a124c002829705560b1417f80010ade00340008ca704c2096c0db400d8a66329c1d585cb05a1001e001836706c62c72002c00100fa329c11984b5180e1fc41a48005058a001c7b984a10b92029c0e38129025600345538b29001e05041bd826f0332083c122400f800600046538aa7180e11ec5ae855d080a102406e8341059a224c13c8690801b00047b9845d000a301c04f82970fe20d2423d84b109321d942f3822100ca00ec012810b0125001e00082ab058a329c1a48c0708f6010410580071c4e2724035857b032612ec11080250125001e00080051b1e051c6d28bf3124a010472f881704161a8413d807d194e08cc29283490e42301c4248ca919762a041f3800703b20bdc0b58bff0c4601a44e3819702f1) (ReplayFast.packedGroup 3 0xc09000e3e1c00986890002002400182d70022389c6038da5194e0014287859514fa323474e846f033a0a8c0cd86130bfe1a84020808305e20d6c72f8f730016003404d8765056e0d3418f857d0ace1a6c49481d1075e3fa47a68f39006231bc654804901e22bfa006c001194e00f41788083041601040ce8c0708f6005c599834b001a0d2c2b38ada801b30e41278253016e1d9427e400b8002320421f809b016e02e2003c29b002a184c00383111fd1001e000800d1d3a004470a832311d6389c49b80411cbe205c5fd88e5002a184c6038da5194e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000a060000080a00040000000000000a0084000000820000024000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000a060000080a00040000000000000a0084000000820000024000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000a060000080a00040000000000000a0084000000820000024000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 53, 59, 86, 91, 101, 103, 158, 173, 175, 183, 205, 206, 213, 215, 230, 235] 0x84000a060000080a00040000000000000a0084000000820000024000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

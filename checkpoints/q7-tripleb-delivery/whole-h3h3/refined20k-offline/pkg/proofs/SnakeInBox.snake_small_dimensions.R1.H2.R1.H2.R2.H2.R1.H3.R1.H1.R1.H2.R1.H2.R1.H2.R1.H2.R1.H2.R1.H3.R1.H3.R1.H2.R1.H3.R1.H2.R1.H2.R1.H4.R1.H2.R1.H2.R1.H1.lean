import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18ff1862e)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xba1642a845) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d236464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842f851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3382f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722d459835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac2582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15629451883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b45282d) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622bc48831)) (.fork (leaf 0xee17c2c857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220430841) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a23346284d)) (.fork (leaf 0xe21a432849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20230440841)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x63e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d42a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(finish h)⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1762d459893)) (.fork (leaf 0xee15c29847) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x15224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba3346284d)) (.fork (leaf 0xf61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0xea1a432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2b84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0xda1942682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4e01c)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4b81f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b9)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2d45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1101d1)) (.fork (leaf 0xde1ac2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea2d44a835)) (.fork (leaf 0xb215c2a819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c6384f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1662ac51883) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e22c456891)) (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045f8a1)) (.fork (leaf 0x1c61cc35863) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x10f195) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45582d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1a233c668c9)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c437869) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21642a849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744680d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d432863) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c53867)) (.fork (leaf 0x16224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x1101a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba15429815) (leaf 0x20238440861)) (.fork (leaf 0x15e29c4782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b5)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xea1642a845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0xf61cc3583b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a452889) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3446788f)) (.fork (leaf 0xf61ac3182b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16629c51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432825) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22844c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45688d) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1622b454831)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8bd)) (.fork (leaf 0xe61ac31843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1742a84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c460881)) (.fork (leaf 0x10f1a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda19426845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a23346584d)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6354698c3)) (.fork (leaf 0x10616f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21642b819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2744888d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1131c5)) (.fork (leaf 0xd219c31847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846e8d1)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac3182b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1a432863) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a472869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c45688d) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5702e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x106a0b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bd)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xea15422815) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10f1dd)) (.fork (leaf 0x1021f43a83d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x110a1f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10f1ed)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a23344684d)) (.fork (leaf 0xde1b435863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x103163) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1541a815)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce19c31847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae15429813) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c841) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c434831) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21642a819) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea39452865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1a233c658c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1141a1) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0xce595242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1da2c45682d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7506a)) (.fork (leaf 0x1161a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b3)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xba1642a815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e27c4781f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842e859) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c6584f)) (.fork (leaf 0xf61ac3184b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15629c51883) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19422825) (leaf 0x122814))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1722844c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19416825)) (.fork (leaf 0x1da2b45288d) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e22c457831)) (.fork (leaf 0xbe1642b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6785f)) (.fork (leaf 0x12622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21c434865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742681d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c470881)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba15426845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822c4578ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2644a893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635469893)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12222408809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15a2744888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x10f1c5)) (.fork (leaf 0xee1a433863) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0xea1942a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0x19224444809) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c631461883)) (.fork (leaf 0xd219431825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3746a895)) (.fork (leaf 0x1e61ec39863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x19e27c4780f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b42682d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5602c)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0xde19c23827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021f43a86d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16625c49883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be33c6588f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10ea1b)) (.fork (leaf 0x1c62ac51883) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1642b847) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844f821) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x202304588a1)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x115195) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61d439853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2b45588d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b42682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xb212422809) (leaf 0x85)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xce18c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc578ab) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1622bc54831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043e841) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c437851) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b21642a849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744680d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2744681d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1101a1) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622b44682d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x73066)) (.fork (leaf 0x1131a7) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134838))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd219c32863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215422815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x102a03) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822f45689d)) (.fork (leaf 0x10218428821) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ce31c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x10e1d1)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2d452835)) (.fork (leaf 0xf21642b855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e639471863)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61ac2582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c629c51883) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1941a825)) (.fork (leaf 0x1da2f45682d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822c456831)) (.fork (leaf 0xee1642b847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21e434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c48821) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023045f8b1)) (.fork (leaf 0xe61ac31823) (leaf 0x120810))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xba1542681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e27c4888f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x20238460881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e31c61847)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c4768d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21c434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635469893)) (.fork (leaf 0x1021c43786d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21642a849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1151c5)) (.fork (leaf 0xd219c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x19226444809) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3746684d)) (.fork (leaf 0xf61b43582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a631c61883)) (.fork (leaf 0xea19431825) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d239464869)) (.fork (leaf 0x110197) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xbe15c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5d03a)) (.fork (leaf 0x10d1a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x13a2344580d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844e899) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x10a163) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b45582d) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31827) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1be2844f897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c457891)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x20220438861) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c428831) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21742a84d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2c45782f) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1161b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1de344678cb)) (.fork (leaf 0xf61bc3582b) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219422825) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5683d)) (.fork (leaf 0x10c15f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1c16642f3859a2dda178c49703e50bae5b889ff0dbd0ba6245854e85cf0dec1bb819c85cb2de426484cf00f214340d0426586fe0992170c5810b06200a16ec1a9106a1d4c3a642db906a0b565968b0e85a705cc13e42bf96ee0b5c16442b58eda200a157c449088a0682156c79104b10a965928ac916a10a86442888b17110a764af8c2f12c50a6e5b8809105ae03c214aca491496067a137c8351852067c5248b1684db1b8c5b84269939209a2135c9f713de2e22134c9cb0345099e3738b7084cb0df40ce42598eda292c3a64253901a307c4034251823604740d0424d97ba212a125c3f707ea0672124c27d179a09e211cc497148e2de211bc3f307e2067211ac3cf07aa0682119d0012021078e0f18e608463078c72f422f83c63972116c1e31cb508ae0f18e58837306e46bb4229837235d2113c1b91ae508960dc8d70844306e46b741d383a635a210fc1d31acd08760e98d648437074c6b1421983a635820eac1d51a95085e0ea8d48842b07546a3421383aa3512107c1d51a8508360058d3a83bb0774675420b83ba33a2104c1dd19cd081e0ee8ce481ff03fc66541d783ae32ea102c1d7197107660ec8cac839b076465541c3993a070c0e68c8e8403070c64541ff96de1dca0fdcb6f0d6907e65b586a6830b2db40c241f793c630dc4f341f5940628644f341f396f62cfc4758a8883e30de42a941ef933628644f041ed901a304c40541eb8ed6202a0f4c7230e4a2e220f3c1a70d3a264c34841e59cea23b473b41e39caa000472b41e1874a00cc1d641df96e61f4c60587d083b7330c0498cc483ab34fc0d48d4083a735746af81838ede060c5bd41cf9af235ec0e3cb730f2d06e66b581ad1ad906de6958d291a022ef4681400b99de002c0e881dd1a4a06dc66d8ceb19f6002c0ee80ff1a4a06dc6938d0f1a2234046818cf719d2077c66c41b79a2e33445d98cd2801707840f181dd19da074466f81db199e075c66081d50372071c0e781d3036e002c807900d18a1002e0058c5e836f06dc63641d383a631da0e7c1cf1909071e0e38c94837306e465241d583aa32ca0f1ccef19fd07860ee81d101fe344c68a8d011a0633bc67d8ceb19ba077e6658cc3175633120e1c1c318f2069463d41c3838631f20eecce10356338a0e8c0ff03b6333207fc1dd03be07440e681c3193e328464c8c8d191e322463e80ff18f5077e0ec8cae83bb075c65e41db83b607640ea8cb083b7075c65f41d9994e000c65441d7996a069c65b41d58372074465141b9838e06e464941c7839e071c64141cf83a6073c63a41d383a60754806900b189d07560058c5c83a706dc63541d18372073464841b9838e06e464041c7839e071c63941cf839e07448059009189907460058c5a839f06dc63441cd8372070c63f41b9838e06e463841c7838e07348049007189507360058c58838f06dc63341c3837231bc0e181c7200a400c62341c7801631520e1c1b718c506e60dc81c3200e401462441c38016315a0dccc65036f2db4630400b96d2314a004c0091812002a0dac009180e002a0d9c009180a002a0d8c0091806002a0d7c00917f2002a003c00917c2002a002c0051732001a0d6c005172e001a0d5c005172a001a001c0051726001a000c0011722000a0d4c001171e000a0d3c001171a000a0d2c0011716000a0d1cb6f16d62e120d0cb6d16d22e0a0cfcb6b16de2e020cecb6916da2dfa0cdc00b16ce00220ccc00b16c600220cbc00b16c200220cac00b16ba00220c9cb4f001506465a2800a831f28dc005418d9202001a0c5c8ff000d061e47e8006830323ec003417b91ee001a0b6c8f5000d05ae479800682d323c4003416791de001a0b1c8b70005058645a800282bb22c4001415b9156002a0abc8a9001505563c5800682a71e1c003414d8f06001a0a4c781000d051e3bf8006828b1d2400141438e8a000a0a0c73f000504fe3628006827b1aec003413b8d72001a096c68f000504ae3458002824f1a1400341258d06001a089c681000d044633f8006821719f400341098cf6001a082c677000d040e33a800681ff18ec00140fd800e18e400240f9800e18dc00240e9800e18d400240e3800e18cc00240df800e18c400240dd800e18bc00240d7800618b400040d5800618ac00040d3800618a400040d18006189c00040cf8006189400040bd8006188c00040bb8012187c00540b98c2a002205bc5f7001102d62cc80088167165c00440b186e60012057c371000902b61b6800481570dac002409986d2001204bc367000902561b2800481070d8400240818656000203ec317001101ee0cf800480f306640024077832e001203ac193000901ce0c8800480e30634002406f82920002036c145000101ae0a1800080d305040004067817a0012032c0bb0009018e05c800480c302dc002405f816a0012029c0b30009012e0588004808f02bc002404581560012020c07d000100fe03c8000807b01d4002403980e60012019c071000900c60368004805f01ac002402d80660002015c031000100a60168000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x34a438d8d2a83b32dc40918d171a36341c67781d8841308243198635041233bc0ec8d0919e2081c2d181db040a07342da8201190e2e7c64446358412340c6838cef03b118ce6808d0719de0762318c301059d114e78a84531e2d18be5bb8861184a219223fcb7710f611fa316c9f903ed0e0e1c18385033918ae5bd85ed16f605fc0e9462993c230d44f345f996fa17e42a746279b5e20646d8431986322de2312c4950339188e00486030c3107ae40881ea8c43094c0a488150345187e01e81a08b6b16d464d436586ca3f5230ec3651fa508261048d2083b7076c66345a38b46335230dc285050606841a0852d0759185e053830d04e5185612f8bc704c5184e76383d71d91184678a89cd1e2d11b64ff846d13c624340cf4099874a02641d3460d800a0682305ce3b060a38e2304ce091bce37ba303cec712e23b22300cb7101da2edc07545fb9132217a2fcc91313c1160e56d858316f517de1d68b9d075117c61a284148bdf17b404f82728bc709ec1398503008e135a2f0cb7d093e17762c085498aa22fbc2a4426b84d6279a2eccb79068a174c26440f596e203d45ce80f08b772de41a285c1099114fe05384ff8bda09ca223c28104f50c16450830516ed08365bc84910aba13220eac4ff16f5074e2c6853e83a30694321416582ca2dca0dcc44708862e1a07fc9e518722782005c5bb0bb206e40e981d71ab607540058cef01fe33dc10681b71a15002e10681b703a2343c691800b1a7917660e78d848b77365c6c34217839e360a0ebc2170b76082469181d703a234422ddcd390412347c68b8d371a562efc694420983ae343467781d9838633ca0ebc1c301fe33e20e1c2090b7617640eb81d90b6a070a2ecc1db199116ee2d18cd68b6b325c3398c988b67391c0038e488b633a0c0028e848b5b3a444898e928b573d0c5178f448b4f2dcc2d38b791f4e2b1c7d445a79f4e121c7d4436586ca3f445958fce86cb0d945bc420b9fe206d47f941dd9ff200247fd41d181fe33f40ee85a303a2336a07fc20b0b4e076c07f45a78b4633620f2ce7703ca2dec1af8e748b4b0c440cf890f13c1168e66880a919a516867608ed51dae3b1c7648ebb17e63aca2cfc08900fd16761f483390839166e0d18599835606822cbc35707060cc22c8c9910a4d162e32987d48aeb1dac40445738d3e212a291cf8b0a463e322b8c64b0c8515be376826c8ad72de44648a6902da062c4ae4567830602a413945179f16145c7c64565900e052409381a28ac32de45328c2d14cd05264018149100d0a461f383dd03410a2e13d8273013e0684148828b170d157e2f685470ab312c42aac09f0341151e0bb84b483ff200c4038183029207fa0f8cb7d0afe07c22a2cb2b16f1150e44c87068a7f0d7427d453b8f9e2dca29bc709098a14ce38a81a28a5b0a04141828703420f642718b868a430eb40f08b79099e132405785208a4f2c9c51d8b168a4301e40d0451b8aae158c5c345198dca2dc228ac0f110f62dca286c2510342010c07b44f58b960a1c12f44eb82fa09ca271c55707b60eb226cc283029e098a26bc50d0a1e0682269c0c701920672268c4a7094a0672262c709027a1c1a261c235074d12f62e084910b7112de5308b78896b0a0c13d44b184e609e403984af850a0682256c2d705de2182255cf8b153e3e32254c25d174e0982243c56116f912165be855117e2152a241c5e90b7108e611c854a890326944f042999bf60a646fe4311934a0c4223fcb770f3220e4430447d9216067a236c9a308d911ee7eb85f31fb111b648589e2889f2ddc43d844e88c726944f144218afe108222ec80b181e2022229c9d513a2068a227cb770f262264431444d8ba610521feca2507f910c66da8dc8885b37ec1448dfc88531e4415a44258e2e1c641c5442186ba0f32208cb7d093615fc1fc440f91d62b6418d440d91d62b6454a439393fe0e4a205c2c716ed101e2938b86880b2a346178a9088071e64200c7550e990ff64518b5687f72df42a48bfd0a990dce5be857f06e50fe62a48b7c87973eec0d88fbc87831dac0d143bf90f622441638b76872b27fc1ca43b7920e27a21d9cf1508963c5a1d0cf8b1f1a2aa455581a2864721ec5bb82ff06450ca643d832887373bac77f43919e9e06bc7a8434d9fb60e420a9c153069a0e221cbc8df03450e56483832a8727241c4f2435386a63f921c8c3531fc50e3e54c8a9717110b763c8876d05b90e2e59d8b3717110e265478b7a870f1c2c607870c86e7122c2a443719676227c5ab415382a62dca1b7cb7b15163114547434d869a2dca0aaca2f0ce21c1a0a9c15502a61f2a1b6c41917ce106a1b5c813102e2e221b4cf8b0a223e321b3cb730fb61fa43e743659f9e17547e8436395be15221b0c9651826258a1a9cfdf03663f821a6c14702921f2a1a5c57f16f50d264ff890706550cde3388336867720ec41c819e865b2684196433791321c1a197cb7110f61b7a18ac90706290cb64cf819e865728844f2432996ee2244163432790063084402432591da2dea191cb7711220b32190cb730f9a30843e5431d96722cf45c4428f9bf60a3c6fe431b92ba30cc4ad42eb96e221ec175431991962c9c53042c5858a2dda18bc50117d6140a18ac99b143227aa189c89910c50c464d1819e85fb06cc2fd416582ca1d845bc42f996ee) (ReplayFast.packedGroup 6 0x71601d81c50c9d1d5e5218a45033d0a961d98f1e83e315745be848b03e106d64fe81b511160a923a9c55d06f2153a3a6cb7b0bda05f427d474b96e204bc04680f08e933dac7be422d9ebe3cec11647479e323ca2115c22b1e151d167798f0a8e873bcc782473b9d9a3b8a375c1e51d6d1ba67518eb68b673a8c75e45ad8b6616b2373ce011c291b967008e1a8cb319646f546e39bae37aa36acdd71be108861108dc8839f073c6d346cd9b1a369a363c1cf1b411b166c68da08d8708ac3758f06845708ac3748ef48457086c3738ee4843708143728ece840b07943718eb883cb0794102821b045639aa0f2c1e51d49081635b82050daa38b235bc6ab0d9a385a355c6ab0d8e380a355c6590d8a37b232cc6590d86376232cc2210cb2372a110c219044236da10cc1cf0432368a0e7c20f039e363a01ac00f001a069402c82e7006901fe0d380c7010e01fa2cdc3e712ee26041ee859a8d232ddc3d0889910bd17d64d08699034e20dc3598690880706a452288390805169e51886aa87972b843bd4233969a1cea114cb4d0d6d06262fa81888387070c11441db8386346c0ed85a71a61083e0e1820f046634721b2c3cb06c91bc61e586f08b6b16d437847419f0e3e6239fcf891f2d1cde7c38f968e6b3d947bb47339eca3dd2398cf3304611cbe7898f248e5b3c44792472b9e263c8a394cf111e451c967758f008e473bb477f47059d863b62381cec51db11c067628eda8dff089c75745b18b623aba0f1ce2103c51bf671181e28db3388c36c46fb9bee382a37ccdf91c191bde6e88de28017002c6e142299a36083a0e1c229038633d2114ccf11a1107767f481dc843f3f9c0ee42179fd23fb2100cfe71fd9075e0eb8daa8017075c0058dac83b308046c841d78dee085c114821f03b2075c6ac46f784023652379c2011b2507767f581dc86a73f741a943659f9a0d92378cfcb06c918767e4861c8ddf3f1c30e43cb9f4a0f2a2dacfa3079516ae7cf85b48b473e742d142319e8208c2117cf3f045d0e4679e83910b563d221c8c3911ea91bae77886e99dc21b9e76586e59d6a1b8e0f28ea0844f39c411345b19ce6089a112ce6f04490876736821c8b5b39a410d41e5845616b42d88e6703ca39e22d8c5b11d0d16b62d68e9483c738d40f146d99c6e078a109ce330425182e7188212840f38bc10345b39c560812115c6d5045616cc714860b1c7916ce2d98e4a8dab384c366cdff0d8f37a4362cdd50d87371c32ccdb30443367c10cc1cf1b15083e69781da839f169c0e7822104323544696820e839f073c6be45a79a3208ce6788d04839b32240e6420b990e07320eec23303ba082c7fb41dd83ba3ffa119c2330b4e082c7fa45a783ba3ff21e5c3cb1f72169c7d743cb87963f0a2dac5b51f6e169c7d645b587963f022d1c5a31f6a169c7d545a387963efa118c2310b563d32118c3911eb108be11785ab1e9508be1c88f56845b08b42d58f46845b0e447a94227844e08b40f28e80845b16c474742278b5a3a72112c225044e079473f42278b623a32112c5ad1d35087610e822503ca39f2112c5b11d1508762d68e988437086c10e81e51cf508762d88e88843716b474b41e383c6086c3058e44843716cc72942138462084c3058e42842716cc7284207845e081c3058e40840f16cc7274205845a08143058e3e840b16cc72642018402089c0ec8d55043908060e78d8083b7076c112821b0426354a0edc1cf1afd073610385a303b608140e682010b69128632c804916e1125e2508b7b092e29045bc46c19f62160c7d946bf948a1d5c41a86488a5b3cdc2348f38837b0a14296415b912e1c240ad88048143069c050807e829706a40de817902951af6000890f11ca22f234bc1a70d2e1a422bac8110ae91aee0d3808500fd1ae65bb889910bd165e00085968b172dcc40a858a8183069c06080a100fd1ad642f8b768ae306942b8440183521002353c1a700fd12d60b984b487fb069c04383ed00fd002600483fc8d47069c34842f189160bc21b8c00906e113c627884f704e50e061c081ee859b2ddc16b82cc8b3f2ca45218b0e84b306a412c42ad83520ab22a4c54916f9028e06581a701460fb42cf469f887e2ec421c468f96e21b8460b826685bb292c16e468d90c62dda05fc1ab017d13ee27d8b7a8d171f545b94689800222f20d8c1b115d91a1e5318b788d0b2a2c5bd468395262dea340ca8d16f506ce0d98b488cff0014481467d95122dea33dca9116f5183e0da860e81e303c45b846798dbe2dc233bc6e116e119d64328b768cc721845bb418583060612198c001066107ee05481fa8cbf000c34344c989922de232ec1a9029512260d784888cb706b43c74655834e01fa075c0eb16e103b60768b7081df03bc5b840f381e62dc2327c1a500690dd60028374899f133c5bc44c7898e2de2265c4cb16f113362668b7889fb13f45bd45058a0a2dea281c50316f514062808b7a8aa315445be454b8a962df22a7c54f16f915362a68b7c8c9306a43a6431f800e0c7a2a9c55316f919165328b788c87299c5bc46418fa22dca31fc7cb16e518f63e98b728c771f345b9463994d22de231bc00916ad18d652f8b7885930b245bb42cb85962dda319c1a70d2118664318b76842b217c5bb4209801218620ecc215041234cc69a8d2b1a5206dc0ec82091a66))) (q (q (ReplayFast.packedGroup 6 0xbae5b8865705d5245651d8b3f163124167598ed11da6181c74f86e8920703b402980ee8efb11dc05384348b3b0fa419c877d0b3914ce389853292030d145bc48ff868a15741d2407784b601dc12f4171867e0eb2090c6710e11047e08f8121170d053e0a781710cb923f61f4835b0ee51f2e44c87ca87fb02941fe48fb958e0de42a648f98c0a2c3a44ecb790aba1762091c1b7041e048c68b46518f3619b432843a387462fbc1d547318e62104a40fc0911186174c398cbf508291bce51089e08d8306b40d1420b8416207a296c52d0e6108b644e852d0459168e10585a2872314b41c845ad8d821bca0f2c82b0b590736360882b039a079475e421d90560872355c6c1039a1aac70d42259056089237fc82b0dfd076636081d8839f073436081ce83af1b040eb42058d8220ac0e682048dd70734360882b0dd5196636081cd0cb11b0e0e6882b0d821b0a10dc1cd0d8220ac10d8ee28d8f073436086c68d6f1b040e686b691ef073436086ab1c29088636081cd0441086636081cd0431083e36081cd041d06de36081cd036d1bde00586f684571b0441581cd045516d610585b486cb082c1b246f184161bc22d5c20b0b551cd644e87348e672274399422f8a5a08ba118c52d1e6a08c247ac89d1ec123ce44e8f6291e305f432e48ef96ee0c0416641bf934a27820ddc1bb037e06722fdc5fb16ed23b60e481cb033923662a78bd70aa5235e2168e06919b038c3328536909f2dcc2c58653102a2332426c84f109a068a46acb7b03461e0446f838886bf2b6c1fc432586be0c92467cb730d16233660d853a91973b1c2cd8ec8918b00ec07648958ce22b644ad46d9860a09e22d8c3d500860eaa109c82b0a5a22741058de7085a1b8c70286e51c3e084c36c82250b623aac3828ebf07363b543948ee90e623bec3998f0d0e6e3c7c2da8f2f06a608bc44a8f63069a3dc43778f831f2616aa461c0910ba6104a45ecd2b0e3634a20edceef0766076a45dc7811476101245cc0a90be609e245bc1650ebe098a45aca3b0f02190a447c757111e067a459cb7703820bfc16548b19192068a457cf8b11023e32456cb770602031416448ab839a1b0410c84310c4d0f4e2a58bff0a990f461e883d3170d19864fa89e28c8f198432381d09153022c1428262914f0bfc17948a586a61bbc1a6889491432a7c28f8b7a913f21ec0488b70911f2de459388c3096d002e3608d87111e002a44ecb7d1eb6125c7ae46c19a9a05946a7420b8d822df20e6cb73039a128410548959fde0772447c1d903ad223633586509117189c6c4488596f60d74441c57f09f5014602880370c9d074e0e98b7a91032ae455b81a288c311842358b868f9b1f345bc41239a56048c694416d82da19ea38cc8c1096d03c65b88461027203c238bc7170e322e2243cc1a30cce14da027c037009e193a43bc8eb152921c65bb81c1060e0b12436cb7315861d7c1904487890e2de21acc35906612016408876b100921a626b831682db05b433e471f8e3e1c745c440c18b06257a043c087018120a65bb82ff1051219e40881a290cb02a413948619f263e541b48f791efd15b62b6886090c7171c17e48618b9a183a0edcef703873c2478d41b7838606dc0ed485f8982140a429cea71d7515c6336857090a33e2c55c8f8c806303c401880ec86db0234224836c88ab3c5422a8f1690973db47bf48498402087a40dcdaf103636c240ec50b10391d3e3a78648908f34ac6948845825e04d40d048438c92067a418c1a304d223744e3482f9df620b67868f1e9057398c1a38e649053070416248278afe154a412c3010589208e7b888219f063e4a22dc45b0341207e2da85ab06a61bbc100834d043d20762848b8690331e443ca819e9027376c6f747758eea2df23f4cb7d0b021fa2207c671081d200634c86328ffb1c4c385c6b10e151f263e48b7c8feb1acc31947f196e21a9444486788fd32df40e083f88f9307042c483f88baf21ec3e445458bae15123f2c5ed02fe185a3f0c97f12f62e223c6cb790f021e323eecb7916e61d7c56386428b1f0a742c747db8b0615323ebc9f314020e3a3eac5830b12256a3e9c06300be03ca3e8c277179209e23e7c19f0f7607423e6c75d157218d23e5c8730f931e4c43545d58b8217523e3c0a901f61c1a3e1c5830afe256a34dc139026e2e1a2b7cb710d3615bc35147c1842a308c33a47bf8c9a07423dec28302e61dea3ddc7a10f3e067a3dbc0a9014e1c1a3d9cb7917120e3c55e86448f5f22fc46c86888f5b2b4c40b8806880b10145bd47a985fe0b3a2b2c95b12be05a42b247a78f361e640cf46518ca20742246c48f091a0672315c30501521c1a2c7cb7b02fe17b4315896312be0d7c2c784fa8f4b0e9c5f283aa8f470a1404f82768f3b07845638b728f2f1e64200478f96e21a84389826c8f1b2de431c8643118e1d740d1478b8c86060425b4789947a28fc0cf478791821a223bbca3d0eed1e162f485f316191e0e0a5819c8f032a6c54e81a28d2f1ab434b477f96522c3a3becbad08351dee13d8bb504f91de62e285d58baa2c3a3bbc8c30d791dd62a58bd50aa5189624986248ee70ce419847718b8a022420a476f867a0cc23b2c1790cb91d8e04884148ec32254437886a8eb324c449b84b6810b029404286a68bab2cac2ea8b78847328ec11c855d16f1) (ReplayFast.packedGroup 6 0x141a391cea71d8216843808ee90e463bec3948f0d0a5a3c7c39b8a351046082a592c3ef03ed0b564c882d48a1f266c58644cd96f2057c28784cc964718447814b1f8ba6096a50fc5451652096a450c8e31142068224bc49716f919a63348a1e961315a42ae8560960f2ddc4598bb9105128b64888a2c960b19c444c814893033b1c4c08ec8960310b47024afb8f262dca579c5690aba18d24a3c8a1128d16fe2df860e95df2444337895a95db2dec33e8c410d092bae334898112b9137e7bc84df1ef51d267c78f9109563da43a445119f163e345558510959f0964567864895d319a440a880695cf033c05e893495cb20cc3e5494791c6251a503c053140d2b8e180827900e609ca441cb7b110615fc03a850484c30a0c130407980f2133a570c6b30e0d2b6e18282ca95ab0c04139488391062dea567cb7b0306220a200ca450801281604d8a0492cb2dec0bf8964876f28641db4acd850e0a045c341e7906e079a494c28302ee24a2565c835106e067a564c8110cb51e3e3bd82830ab114665b8851918161e3a415ce2705de38920ebc82b03ae2b146d241d783ae36f2562cdaf1b622f6c6cd4abf9dbe0fbc76e45119f1614447c64abb8eae210a55ccc41096d2ace2a28b2708311c8639087270345224644883f8954b127c4784aa38b0615fc33d4aa1860a0b3a549c66d033d019604680eb00ca106a413c49b104d2a465bc86871856190a547c1a1095e023c546c05300c2011405f41d396f6074c2c6835d17f613f2545c3050ce2201a163c2c716ed20964128b7695130c444f04a839e363c743088f030e8529f65bb82d709a6102a31ecb7310221d6c31e46a18122096a28ccb710d421c4c28c48b196f22c9c3c0888f12961d6c4584a7584c22eb41314a6d811e0682535c99b143a2782534c41b175a1072533c5d10c1d27b65bb840b17760b2a37cc6f91bce37ca479cb79165212da453c9f5132227b239ac2d7059d10a656c84288e672ddc0e088a682130494084870c8bc7178c5bd423184621cd210ec2310e65081e103821c9057075c6df473591e61cd2113c8f31ee50896112882b044e3ac2532c2251d5928961128eaa845f3cc411748918b062df2177cb7305de22445b849a781be289245dc383033a18944d348b591762dea447c8b516f11fd64478b788d3b262c34e87f492cf259c5be47638ba61d8a4a9c54512a522363ca888c919b037c46647dd8aba1f723a9cb2714762c3a353c75316f9128e1f680a501121a9a0e2c37f03890d66251835894c70df424e88fc94c326743fa492b934624aa288c52b0a2126ce24983e9067a165a4c7c9b316ed236646c8b7c8adb11942b643098b0e0c2431147c18f822dda3bbc98f0eed07c60f88b7c83f3024c0fc48d1868e2dac46846cd8b5a1b3252fc3e9088129664fc89e694af23e45be4a5183060c0413e4a4f967e2c5a524cb2d1625291e24e849f0339290e268833094832cfc58a4a3996fa099451bc55d0a9528d6797822e946719c44014a25944a2de202dc05b0c9d28c616c82d1170d28b63378564944f195c25083a4944b1e043ae868694472dec54d88e10d01287e40a880894370c041244a178ece1d3a079c0f3177203aa509c0cb019a0672296c52d0e6528462558b7a941f27741f28b86941327e44f34045808a011c12f4a0796e2022c07a48f59e360e4647a8f2b0721018e5588f8c80c30184033825e80a7014c031825e940b007c00b83010961280e5b8826d18161462433c81510cd27f623489f9068a104a4f8c9b1136a12da4f5c3470c890f9676383e51d91277676483e11d8d1d1e7638bf31d9108b63a3822c88fb243423e495f944219c44af49db94421c1a4eaca2113f227b2091c12319de06dc68b88bd018a3404107412396e2340c677812293a337bc70248e796f616042808beb11cd27365b88d030245208e4798822895f0a0c25749cb8b8a16e204bc4fb012e140a4ccc999133a067a1acc3f106720ddc1ac49c996f22ca445a4995839600341bf803b1329270601d83a4897b0fac2f484bc93670b2c5dc82c4935f2dec51d89ad8f0219ea4d4c99b143a18a24d3c35707d21dba4cfcb3f0a4d177e18082870bbe029c13c4661932219824cac19d09a6193a4c9c66f0f2a262632581d0930f26444fc89e289d717b427549859c220b0c707498385de0b5c189c31316ed101e7c58f8d0a46101a426cdfb109a37f2497c92f13c125ee1d48be3074d25e62ae84c28c37157430d493b806600f407545f188d227e42f845118a2214a45bd81a1155224ea4a9cb2d12a525ce23489e692df3cbc7c1822f12db23cc7b8496b867e06824b4cbe30831259e2c4875292cb2dec2c084fa91cf2dec2c0850291c7147454f8b7a8d3f243c34488e311ce1a7a4b1c43b17d210e24acc90f0de5255e20e8ba9082d25560bc827292a7119c0488418928b25145bc494d96f61a0c60f868092972de45938a3b128912b63d384ac928f220400181a08c371e94021861a928b1a1c60d863889870de4261494182b2096a49dc003034524de5bc83450a4124d60f78a19125f24442d2492d96e204c417180ea80d301a43bd492b9486242a494c27b175e09da492ca6f14d5248e0ac84c89217242c3c3491f8086247623388fe90ff21fc43d80eb00862dc248dcad903e5245e02181a08e332de40cf87570e31)) (q (ReplayFast.packedGroup 6 0x2efe0f4878087870eec1e185f6977b0f645664bbb8d8a10c218fc2fb063d2ede4fa89e291df2ddc06288ee976b0f3c1ba4bb382f2185a5d2cba51f192ec62188ddc975f22645194bad88621b8a21dc2af0875114678a8f1708aa11424eccea91d7511464ec845097372e6c13b4bab9e12155676888a51ded10fe78488f4887710fc21d83510aa92ea670c8206974f10c46ee8dee95c7029c5714565946a1cdc4b68f831f2616ac2b2482195960b52244c71b09111ade35b81e484171cdc4b6882104152e96294852b0341151e7c585471f190716408875b0c81015e02b80c3038928360cf81d18cda07422dfca0d033911be01d803485db0bb423785be9247031416b86308b872de42e18922974722642fd8c270c311cee374873a97431ef42ac409b8136068259bcb37162d10a633884289733060c1934b9382b219723f0cec70fc23b22347c6530e2a1a3a265c4cb16f107ae0f581a30cca18824bbc8df12ee257217bc2f705a20b2a5c6cb7b0ed62aac33d467f955219fa5baca2113d12b7e4fc86788cdf19bc0e84a2b852e068230eca710ac10d361b2861d069918de5158636957f038c43c480796f223245ba470f8be617a4293426d959a1dea10dc533119a199460c870e822704140898806809b2e3410d826c806f00dc02646eb8dd61cea516caa9034521264bb81a2869b0d4c1a68848941b092c2cb474996f63de47bf87488ddf1bbc1a64a0b93f2262c45549658b0a0f42455ca1d13d11c8e4c58a1d14b111ee55f847b0e45084e55f847b042520ae6e28cef1155082e23d820a8e772afc39d41cd9b8a33bc41581cc8d5733bc6e286aa8e4b2afc392439b957e0e6a0e7ccef039d1bae6778dc50dd519666778dc50cb11b0e55f8dc519de20ac36146c799de1b1a35bccef1b8a1ada47bccef1b8a23da110ccef1b8a088210cccef043106de67781b68863371421846f79b8a1bda005cdc5001637446f2422b957e3714677882b04550d4e23d8352869b11ec1a648a5957e3b9a3b0cdc51b9d1cf66e28dcc8e732afc774462b91d61a0a026c04d0c9d15ae5bd876b153a19ea10dc469074905be0b7865c840b371455f8cef040a1cec5c8821a8acb11ec37888a48a8f22840d5888087971514048873085c305dc14185470c5609da0c9c2c10586064c1708b7d0afe15221b9c091143d0b865c98b7c8467228427e419383262e4c5be41ff8bda25920c9c2c1058603141708373145a064c4d28b7d144215245318adf0b02134c0d48899173219c45c0856483272df451082c3058218a437981f7168e256448989110a921fa42a5833b15be2dcc2b4889915f62e5c33885d70ec221ac4038113031e13140c988670e721cf411983cb141a282c59388b10ad629140ff4a2d818e03240628a2c973f19c42b2c4c50ac928b616082c316fa123451c81f10aba06a45164373818e03245bc848d05860b041b98a38973b1b8c372c6e5040d2e6e0c1880286e7031c0648b79018a06a416182c116fa2e6c1bc837297372df424682c305821574516ca2116fa15442a58adf0b02244c37988990ce2269418884c5173228b2170c2e116f91f1e0ac8b1e85c30b845c982c305821522170c5ed11320aec170879316e50b8633882e103061f1a5ccc7a10f3e16923e3ca210ce21f1c1394b979442048223ac47504112e560bf877a9727127c24e84d2965f13145974a49932229225c8c7471d6518266fa860894f32a1453c8b14971f1eec44c886a8bab17042a285d5188a2c4a5c6c26d181a099a46bcde71be6235a5c5cb7711321862265c4cf178e132a5c2c4af0c292e0e4b68f829703243c488819e96ff12841d249c188ce27025bacb79153618e25b7cb770602284c164420d96f20d14106416d96f605b45bc8a9b11be25320b6c16d0aba2df24ddc9f913752da637381e482db2dec0b688df129925e60d0804312f105b60b68b1716f603e4071878115522da42488b7c96db00dc4bd4b6996f20d145b444a189422dca03fc0a507da01fa5b5c3d1037211c422f848896d317042674b6793fe24344f24b6580ea01ec3bd46c1868a0eb20b6c6c116e62d945bd814315b205b25b2cb710622264e488899296c71894476854a84c712bc0d0808f04c51b064c88b7b08ce1b045bc8a9b11be25320c5cb79153625120b4c169031625325b0c2af07d6107a5afcdd3085a376c4e8418d82d606344a64b5d88ce1b024ccc5690a991a260cf89990d112d6e2f4861696b303343124b5782b2052a5aaccef1a2e22f410c49cd895e09f2107ccef041e2732580cddd1bde2c020c0c1670302253256ac0a715a92d4e5128ebe9137226c56b8636841f22f4107488d921a22325a8c11f0d361c224ebc1c10f5119ee1c48c310cf504a609483df09111b061a2881e88a311444eb86c085cb2de40d0834305c91df61ae85ed0ef92d3e5bb88750c5d2d3676382911d912d2e05384349693081c7028e18968f11a40fb4b4587d2067221ac43517ea10da5a1cb431619076e0ed8390840f20ac10341e590560792305c82b0c151bf641586fc83c720ac0f1420590560812375c82b0dd5086e415821a86c30d741b04b4398522c5a5a0cb1b0e2d2cd60d082af067e106a21cc5ed013e10e2360c6c103412cce2ae8b7c818315fc0604b3187d20d3e1a78330965f28842b24b2b96ee1814583482382fe) (ReplayFast.packedGroup 6 0xcce199834e8a0b1d9c3a888428a032dec2828bcd0a0131f6044825a88b70bbc45940f981f231e222acf1708aa116a63dc183135d31e629981a30d621c3263bc66b0a8531d64198b2916291d8e1a2876298e70ce420a425d811e0972638ca2101fd31be0478c6d88921062635cb7310f61e4c4274c6996e61e4c31e4c6796f21d7c594878a987b2c9c61e4c6596fa1574248877498c70fbc4c88a689487290c0ce479d95861e72630cc610c961692630cc471702268c5064c5f88ce010c59a4c5d8ebe2ca432146c18aba1b020b5c16b030e25725bac91316e90ab63aa82ac98b70fa419c841a958f15142e28b14890f2b1c2434c5996fa15a42a54c5789ca189c5b94c55838e152a5ddcd9b16e6361c3138bba8d430b5c2e286a098a7171403b4c51911a308616e819e87bf18145bb8b7307be2564379891106761f0444c47998f323082627ca3b16f131363088eee98972dec56c8aec84b320e412c4ba98dce2ea2175c09301220baa623cb810de52db623481f6815709945b6819c8097105c20a80ab0342005c02584b092d700c415743e396e2119c01d860087bf18144d189a51616229a1edc283050a0f7c1ed83e3034125a64c88a58883b11a41578417083a023c4b548f38ebe23ca35ec295033e0c4435e4067932218b202fc05f00cd2456594899b1229229e5bb87bb0d710f061e089ae8b2f241c45341bb894a165a02dc1bb00b5105e4b4841680cf019c4b48c469893060c1394c4780ce017c20b4c4594c62df204ec449013a046c05f4c41868a107a373c20f0b5a369427286e686b72dec1ad849d03fd30f64c88b0e98773de45398f7a987315ec2a648f79bce23da61aca290d62271a357c6af0c651e1e47287869867003411b86558112195230bcb730c4d09d60ce817d04f501ee2d7827880eb01ec03a827482e705cc30b49e387de278a287cb3f0a1d22b65bb82d7115930c64768922984b2c9c6124c2f86761e1227fc17f09fd30b6254872e984f22642eb4c258eae2c3a264c9f508fa278a03cc079099130865258648983f21ec3314c1d94762dea60ccb791192062a60bc33b161d17f61cd872885db17f41764c0b8f4e302a60acb790eb62a742b04c1381260cba18ccac30ebe0c6223ac5eb08e930465968c00951b1c242628bbe8e5f12bc54681a08b4321ec43540ad895e04cc5664083815a020c27e45659d4e168476087610e023c34392872f0ac9267e4c6899e981f21ec3464ab995722bca606ca21170203fa02ac1a1046a01541e642a3943a18a214fc2a3053e0682605c7550c7530267cd85aa80c7018c7c54a8d81162a32323c647033d2efe54b8a99177d0916122877a980f0bbc43d80ec905f082c512882e980b05fc13949d19bb627445d442ed8ac60bb23b4c6cd09ca189a254c28309511d3e3b4874e942b285413544a982be12a2601c83310e6198a600cb13188a2c3a5fdce050c1520be75f882e97eb083c5fa45838b062df25fcced50e492fde3038e9e97eb1b3427242178ce2276a0eec21703b9103e514840e97e723ac5148894840f379c1034bef8ce213125f6c89915c21eea10dc0df043508be78d822e965f22645108b2e97d7299475f482f9daa20ba2dfc4d10b7d210e3dd884292171e24485819e8c57110c56644838b8a0fac241421f96f62cfc31542018402087a5f4cb77106621d43174be78ed61a12318ca130c612f9608981a297c734ac3908d2897c31d440d14ba3836e1b125b1ced50ec1111e2238ef696631714048825e932b2da42d945939a561a6c6944185830a164a4a3c03703391aae7878f1e87bf2b341ef86aa8ebb3e2c4a38f8c8e731d7432d406580ca2dc237ec011001e2652112c6fd0449078e0f182248dff1bf437f435383c61bfa10bc353042d08061a982008e4b1ce43924a178e723bf23b0c7391df5075e0eb87608c17387c305473d9b761cf24d3cb6316f9145617785148d1f1a3c5b8490d97462dda0e2c1c516e507fe0ff8b7a904f209c5be490981d2269a26fc2ff151511be26f8f788187030c23747bf921a1efa33dc67b16f50cd619a8b308cb31e4450b4317862e2dea328c9090ca1079632c81e497bf34ac694884d108d028604480a091ef23dc0f24bdd811e02fa5d2cba51f1515962968f1f0ac92f6e120827a808f09cc023827a842b0c141808214977b381437246e79bce2c02355cbbd095d086e071821a840f1aac10346d58bd22e82105cf7916f62de47b384ab041518de4518636886310c436a46598cb210b437345a39efe3e4c7c7834d8b56168c1a649bf8d660e1a4dec9bd137e2bb2417c739105e28d20e1c1c3045d2f0e6818204914b3b4c45244479d4e111a54dc177034128ae6958d291786211a4c0c98103c916667c58f8d074214ac2948598909b001439042939bf637f41498a2a8b2b2dec54d88df0d05062638a83a0830b16540c48184852f37ec6fe884d052e0a4c3064bd9844e3e0a33cc4a10cf126065d686e690933b1c764898110912f56472889497a7232c39d4905914a1d1c48244479d762f1a09ccd2b027234a217dc2fb088d2f4670e860a979f3e2c4508f8c89bf3dec26f84e709950b8649482e089cb36e439e4171879e05c226dc4e509b6132a5e5cacd04bd09fe04f827e978f3b444524bc5965a20dc5874bc3835a1c825e0ca99152e22643388709098a)))) (q (q (ReplayFast.packedGroup 6 0x2df41c08b73111e02fc0168b7916e231ac43d82c10a96158c2ab8afb18b215242c182bb0afe15f451981ef15ce266c50c890f13ce0cec4f98a010bda175c44980bb16e6159c3ec81df119e1d543698633170102ee2018b810d26068c1b380a9049209cc1408acd02fa13cc23980bb0372028c52f819c86cf23745b986330da60d9c467816b102e2c12519ca2911320cdc51985ed0acd216642c85d7107620e449a485996f600b45bc8a3b058619dc42c84830a1d2c1618e89c6911f0b0c33b8afb058215242c1802d0576031444c888f042e28cc2f68566911f266c5bc8b7b15ce256451d833b0906143a1dbc9ff076d21965bd8a3b0b29051e0b2863a817f02fc5b880c50cee00b45bc82c30582266c5be85490b062c142c08b7b028e2a7444745438ce2080c4328542960b2874582867112b22fb2447cc43043d02fe33b802d16f20b0c1608b7d0702316405f414796f22dec54e80e901be2cfc51d88b5043e051c5be8c9d111d02fe63f8b7280c302a42a1405f80c2023c02f80be94470f3c611481f8122171463946778cee2dec40f8b710192031c5238b7c903f266c44c8ae712b20cec2eb8b728deb127450946778dea06a45be8677005a2de424b87bf094a134c5098b711132287410d87fd0eda2cfc12c8a2317c11efe41c850e8deb125c37a8b7d0cee125c0c1891a8deb1bd42d7850f107624d237acad516fa2cfc33b8497005a2de444c8a1d0dea129425384d316e2086c3fe878111d6253237ac50f107624d233bc4970936143c41c883b126919362c488fa8973226410d42d385060b4a130c3cf07aa2a3a016c261005a031c020803f16e2266c50e872313ce11a43a8402d84c2266c0168a1d14d60a8c4f3891308d22df4312802511fd098640f885710ba3c0c01682b104c2069c063803f01962dc46808d17117a083c2d681d7039e002c62b8de10df220cc41c8de711ae10b45af860b044a12e44ff846d08fa0c444f287bf0c9a19da25cc4b91ed2374c5b888bd1a02069c74f8a2516fa3e6c248848b1f8a3de458f8f270966361c7c5882b0dc61b946068564897312e425d825a8cef1bd433b4261903e20e40168b7d0c4a069419d831112b1057e0af8260903f00b45be8493092a134c5b88b73184d1986157841686db2dec30f876b1896133a016ccbb005a0de45be402d9976244c5108c710de627941f78469005a2df4132803f0ea100b65108cbb1226279423486f3134606fc01682c103520c4440f866d16fa0a745b981a918e20d1437983ef037e1e9c6308a0d16e212840a8836d0cc1207e5bd819316e22dcc3d38c608cc30a441d1433d8ce22cba016c02d072a2dc2016ca21197211a40638661197600b4489881f067a06740d48a890ca22dca330ccbb1226198265ec0910f8d21ce439889f0f8d04be097808d01d50bf61d684691979013617e804c997b0ea425085f70ced0a5614a8c2899770b041618a369973241c1954a37946e2df20b7c0910f8e22ea0a8c15102dd32de18282ff0d6932d60ac88f097cb2c145f24cb38152029c658c899042d32be5c08a1912b532b60e383f898db02346364125898a1c2409281a2920314d425284d3058d140e2a28b2912021cc20bbc1770a0532ae2878b7a9953244c3794c23867e0eaa174c55d05d118fe611863e8ea726443a945659dde0ecc2b24ca788fa2792652ca210989328e05284fe99430bfc27f4ab9890e2ae264fcb730cae21b21b8cad706e12f9e332881504a5187e5558be68023032401d80108c1f266c61444559206187c3d242df85be183a229c4530006115264ec5690b061542417c60b105d314e0488c52987f0fac587496b8eae2ca461f4623958623ca23cc4790c4510664b584189937029c4e64c25932230921b0c32506c121a65bd848b10d13266182827a992f379c5804c9582ca0dca649c0cf017a24d2479c8f316f130a659f8a4f18522c321fec3fd117532461c88c8f87663c6a09fcc350d6204fc3864bdd8122096c1b985c5162d0d3e24b8a3b052a2de41a7848091df027c5ee48ad96ee22b45eb88ee88830d7423b844097270994632499796fa127c1fc4597891a2e4a15ac67115b20ad22b7ca210b2d14964cb856e84230c3402e821085fb12841334287850e149417e4c8d809e067234ac6950d5a18ca645cb7b06ba1d32644c01f002e157a643c20f177522a616b88a884bb174c12e482b90562dca21bc35d086d258e00e801707de0abc4b1481d8afa20725bfca1d070d1f3e0cf866b0f9d1b9e1bc8b7e8443075c0ec8d86830b160c0c2404d809a2dc202dc2210dcd0046008805a975308845d4495592aa2dca22dc87b08b5317662e8b788f3320e43cc4787947a1e1a601cc0316ed307e60f8b76981f303c5bb4c3f962a30fc58742598f3e096204ec08d013906ee1fa81ba96af12545ab445588aa3c523b4c76916e529a60478416886f17b421b4445867e11145344801934a2002642c04901d930be1888c2e8d5f1e040d188e112991a4e34986ae8f1b2de451d8b290f19320e2ae81e09903157446c4c7f90f631a25a0ca3b149d25563b48d8690871c4c501483f96422d020f6c86703d90bee17d81b8907b0bfc4aa477591da0fe23b3c76d10111aa64898c588b4f02f406786a90b4e08a441f81fb18ee20f23a8c345089904ee389813b0e190d3e4898b330ee9) (q (ReplayFast.packedGroup 6 0x58c19b437396f2191464a863886df2dcc3c98c27107620e46304367805a2de416182c105620244398834706722514269837302ca01b462c864485f71d941258a4285d71344241416181a20584544414187d6171420b40e19ba610b435b406f81ba0baa030c06116f6064c5b88b730f26309c41d883918c1018607082fb032601bc24b802d05760d9c56c806116e61e4c1b8889916f205045cb8bc1102a042c43e88ce80c325341c485f30ff20184624436780de0bec0708193005a125c15d889916f22dcc3c98be702810d7e489837911290d3e4fb89ef06d50cde446833b055a0c4217dc06f01c200b45bc82bb16e222644668497066e02a40a084e909de09ca0a0c671098a1e0456c814107110bae06f8abe821f1514048841481cf0e2c5c48b1b1631020604f896280df0384037849701ce020450981a9018a2dc41a7899316e5039e0168b7916fa033407080cb09a2125c03785f318ea03145b882d31f8a34041078a471f3602ec7818f6705760bac08787bd05f6060c3fd876d01ce0d3c577837908ee01741af42fb8be6312a087c02d16f203845be80cd0196291c03785f318960314680820f0b5a366c6d28c57005a2de45be80cd01c2032c268849700de17cc63a8de716be10b47b380bb1e062dc45238fc505a6374c7bc8f2709561db408782fa86bf08d41e6434f8b4a035461742fb8b5a075c0058ddf0df2235c30582251f363a7c5128bbb173a1592175c5f3092e374c2d68f791e4e12ac2c18aed0eda379c17585830b121fe457787d5121e30ba175cd9b1b4a315c5af810f0b5a075c0058ddf0df210b46f98e070c16089474f8a250aca1b943718bba821f24ac5b38c2e820f1194533406f81c202ec0378a130102041c087843480df01bc56a42d39322282212cc5e915a9084e2998567070d065e0cb871d177d054e157833f1769050626287070f02159c2f9894c824717944e540e18282084c56c80e10ce20c6a070c02d16f20384109814115b2048c070821315b22bec12c4123858628ec2558eb31f36366c110800b01763c0c15d8e9f16e6361c31381d91bce369421684e50df6378446b86ff1e4e048c5778cb31776054c59389910eee18b438789e706762dc462489f7163203141b78b3b1781054e6f38b010c16289475f8701085a3de47b38b791dde0ecc241839b1f8a1ca423d852d0dca054c3718ec71d92374c1ee83e710662ca408884b084270b045be80e10586084c1b18b7b15f6096615d85ed196609cc0c18bae84272dec5be8913042619c43e1421385860b042a4420b953a1dac1b7414196fa0b0c16084850a9216142bf8b7b02823a7c1ce839f16e6158c2ab802d056218a44d2899116f228ec1758c630e62110c2a28acd116e1d6412c8ca682830b04161802d16f202ec0708b7d0a9215fc5b98de71b36088400586271b0e07646d284e51bc21be45bd84ab1ef23e6c7818f6702822b945b941419ba6235c37f842d16be182c512848302463f145dd86e30dca3c9c2b289910e1e32cc1e283c70869038616182c101c22df42c48548824f0d5c3b941118be617a458a40e7850a1dea070c0e116e2064c5bd802d16f228ec06282c305820aec15885490b06039c2338111024e02440a086a91222243c19d820b16fa0b0c16081411226152c2b1802d01c22dc4062819316f615242c180e701220aec093818308ce15ec2c381a909a60fa43b98c5b084e0bea105c311161a30045388545143e1cc40b289ea82a73f1464b882e828303845b8819316f62252093c58316f22bb42f9854282230b0c24140e796f228ec5938777132203fc3548911100e0cec5b98b19182a04440d186971702100c0a0861c81c32df416082c304160fe42c3854b0166049c0c98b7b06be316406280e101ce00b45bc82bb00ce28ec5b9887b05a62444487833b02a62dcc2b1819316f600b45bc8a3b057606a43cb84d30306316c315877a82a716941888c2f13ce1b5c36d86a302a61ab42b3811104250b4e5b9887b0faa12044f089e50cda268c36d8c0b1511084e3c0836e8417049c0638b7d05860b04489848113c2152413289a30faa06a454941cf89021af2093c2c30582152410582c1058600b405d812705763c0c7b38b7916fa16045bd84ab09063f1403383b31a02083c2d681d7117a345c0e78c571bc2235c00586f907263a7c7778a3b1ef2161c2c18de71e4e3e6c75989a51346084c5be858116f6244c44a421398b2152c2b18b731b0e21ec3d3882b18c2377441c84010e9e1d546f7818302221dec10983db1d8d084e10982891ba62ca42b989c8841725644f0891116e60cec61341279a02083c05d80a71e4e16b40eb800b1f363acc781802d1ece2de416182c10576379c3f28b7b0726019c51d8e9f1dde15241d98583024e0b0c24141279f8a049c2f98683153a31d46e9842d05a6377c37d88cb1be6381c37f870507361ca4296820b146a3c7c78687611daa3afc512860b16be1da46c3412795aa080a05dc0bb0cee0b0c1608a1d06ce2dec5358911121e049c16186770905049e4cd834f167e0cec58641118cce1b4c4ae885b10aa044409388ce8da7038c33384f3824a25721b3cb7d0b02152205fca1d11322fcc10b86711222243c3598bed056a067a05dc0bb15f603245b98b7111321684535883b10722e0205dcb73111e2dc442c82c30cee) (ReplayFast.packedGroup 6 0x230a32ac65513ea26440fb46558aba0de44c884bf16e2022c2e984a9046a17dc1a0897908d207da2d3c58311b112fe2d08b728803198420e8c12879f02941f68654865f0f3c1a083a883d722643c981ea83f30c1444c82c482cf059c4458b7a80a3072c02841d393fe22aa0b3cb771132059c35a868d121a20ec41c8c4705de20e441d8b7b0bda074c44c848b110a060c1ae85010afe322c4c883ef13360c442008a21034a19ac2e988bb101a131463e80890b4e12fc20a81f916e611a423387b5065d222e245857f06f2320239ecbb111161b32342c1650ebe2de42e0820c8c370f6c30d423394e608ca30fcb790916132a272cb7b0d0a187c516420f841e139439e8ac50781062e5bc88c703152426218842d169124161c884531e3523be68b88ee865b0cb452748ef917a1b1a280cb7b0afe1402472cabd036123761f585e691b708dc2f346e1905e235a0d9c1b313a6273c0d145e78bce1b82469c889193d23461e08bac919b28644ce89c68cb70a2432d48c5851222fe3ad8ac88c3b1dac30e865a89cf3164273847a916f379c21688a59bde2fea0e9c1d316f506de0db84e50e7a2b145d14893900e369439e86391b122e8a447cb731b0e189c5fa462b8dee18aa405c82b105e1be446b880a8ec33b5c3b0487d9dae285a392ced70e4921ce76a8a16878f29941e3486f94ca3b0242dca25078d21665128ec0844308846ef485584423782005c2210015075e0eb8dde905f075c6f0482b83ae002a371c82b0dc51b364158ddc841f083c36645ad841e16b20dbc1b70d99058e0b1819e8d8b2ae45bc414d892e05321e2c6c515210dbe1b78b7082ef035c1e2407596f601d40bb459797262df2103c0130b2d016e02d82068ff71e4c449886f10d50bc61788b768f0f292c3c3443d933610f22e4c0a7143515ce00e85728a070bbc439408193360202105c20b16f5043e593810e88f32cb4281430b861611e2143c5c9050d188e3118b788c3f187c5bd437b92362dea008c37b002103ce0798b70806f03341bf81cb006d04563398305022a1c220a9c35102a50dc652283708ff313145f247699442018231fc63f16ee2dcc3c98c028c571be4315463f905e345c0db85ad03ae255431f8769096238440f187fb17a11da65be882f1a2e06dc5b98ae51c2216b40eb8d870ed218fc0f18bd10ff22eec17f81c1059920be5be88ad15ca2dca405cbd103c518ae31581e28ff7378446b47c596e61f140eb81d91b0d168661387931442168441d8c608f8b002c4058dd30f8a0d4c70887fa9017377c37c88d70dfd201e0db85ac8ff720cc3e5409d850a02723fccde11bba18223eccc271a051f566f3842d0215074e0bf81d28237046c04680f68f8b379c005842d0df51ec60eb863f8016378437c412787d2049a2fdc63f16e5044608885ed18390ad63cf82b485e31e7c2fd42b591320ad20a6c48b029a0bc23c6cbfd0efa189210fc013186505360a6821e8f0f1db448d45c383562e9224cc4990b851df61a289c08413161c10447758e8a2a0a321ca710c851dc618282ff0f81022e00f801705ae12bc04586148ecb2b2c34e4197832e0e3a3b1c42d16d11d3e7778745191d1c765bc8b2914761e340d18c2b12111c464828bc68e1f0a1422488ee897b0f7c25e4703935a2dea380c90713461e1a374c091163d1b965be86050ee91b862e283df093616e236bc60518611b4e5e388a517221ba2320c4670ec51136044844c8c7f18fc32046c596f21d544a288c1033d1af65b8809108ce0b5c46246a38936181409145a1907222642d0469596f6291c4424689812213d233bc91317e5028606580a082470fac09144ef89de09ca322c6650cbd0e7e338839e887b0fbc224843c8c73366c313839c8c57235c5e8461d851209ea305c5770afa2e1a2f2ca21037d118e4ff84628af7269434a4573802e007c54745658676309a2a1c2af14d20682282cc870dc512c6510806088f726645be445596e6192c467442791d62b64577440193360fbc3be43e787e61dc21e3c7010e062e4475f43c5944223945c0895a8783083c362439f94521c421cecda509c90dce0dc895686e3033c06980d710721412198c37d06610dbe49d836780860e8a19bca3b0a1d0bee2e984a885870dfc4e042c1965217b45bd8a3b0221054e010801b02a503be077809908a90ac63e88b9a855b2b7c5b8422996e214cc37041fb85ea0c0c5c34193872a340a0b3c79316e5058e46d88bf0d11058640a865e821737cc70340e7912e228c5c4406180c2039c41c816101ce20e441d885d005a2de41b78b710326031444c833b0cd61c242628c47107220ec5bd8a3b15fe2bd40b68ad91702283408583c081cf0184073816306de2dc40168b7900c2031405d819316f62dcc19b846711321e4c435887d055a0dc451d82b1134a26441888c770cd6131454682c102ce2344469822903f50b064a283730a8a1f141b389130f9d039e1b78b71005a2de4030819316f62dcc23388990f262df41b88a3b018e032416189e113ce039c5378b0d09a2120a073cb7d195221ac437887d005a2de40c98b7b1476031c064832505820ac417d8b7d195200b45bc819316f628ec06380c905860b0455e86a901ce13444f78c010a8a0d9a17dc373068e0e2c58c8b0f0c8629ec54084d102ca1ec417d880a87172c9c1e543378c52))) (q (q (ReplayFast.packedGroup 6 0x2fec1128a4307362de47b48b711c22242442f8aff1ef23c9c0c28f2716f623ac50c835f1f36266c50c8b7b11d62cfc2478ad91ef238443138b791ed23bbc7598dd310b2272c77b80b50ce212f409f8caf14e206244df41859e060ecc25e86f9105a14b451a8b830e82216405ccf271ed22de475989cb1dee3c2447a8f6d10c218cc10082331f3616aa05acb7716f2157418080a7058a0b240e581c9016a0f3c31240b596f20d142e985d900f2133c46c823b016a09e413e80b903091b6613b86d917312bfe5bb83cf15e9236e7cd8b7906d2122c7b488d907a611bc0e588db14e111061bf82650c4a110257acb790aba122c531847111da0dfc2a54ae19dee28fa207c40f16f529c61d98a70891b16b42464adf946a08c41138bd9159316d47c98ac58e7e077255cceef14862ae22cfc9a30b3d2afe42a88d69573217c1cd896e955f3dfc0ee8f950e7d29a664681a08327064c1e0496f9e060ecc534441b811a112420d44ef89d213ba445c96f1115297e11981dc91171d0444585b51f163e34100852b14be08ca549cea710e60a944644a698e5229a228fcb7b02ea147c18b4a7b8b6a29ea546ca0916562df2146cb7d0aae30e213fca0f169a0a3413f4a898372118420d4a8389a601420f4c1e903452a066c3820e949f2eb430b45dd9ece293a228c451105911660e085dc88af115c22c8b8690af3dec5bd8f931f2a3e2c7c688511efe147c42b4a698a5a29a252fc45314bd28fe1d9872b0d56087451f496d8b6a25b253dc73f03b929c639586ab119129be0db8d8691171d044454a4f949e16aa534c82d147d299e119820094cb0d943a0878706d23de252fc8f50b563db44304a4f9f261cb67b6872c94873acc3828bf710b528fe39b8a350b6a2e0c4b6c1dd1f261cfa464c52d146a1cdc5c1888b8b6a3e4c100873f8b5608ca113c2270e7d20ae1138f848f0f25b439f472d92da3e1237dcf0f1e411be6786872c8def20ac37d46f18dee1bea377c82b0df1002e00586f88d8b1bdc37c45b59f8a16d2319cfc50de108ce7e286ee80bf024c31940538be608ca022c04500a6017a308c55d0d8917ae4648b78861f0c3c2f5455b892218420bbc0d502ed081e0078206870b17fc2ad4051870a014224cc49916f10f4e1e98b7c8af7222c5be448f8f0e2dea1bbc8370af5049e2478cb480230ddc093400d801a0042406c80d10bd1b3610786cc947b0c940ea4a3387361caa516c6d102292896514831a9193232455b8634943728745704a17890e153a504cae516e527562338b3492c30d14161495d92ba30dc4b04975932227522e6c5870615156e2ad85cd08d711ac16f44bf88d232e2031c063097e07a44ba49eb9f163e34428851f17bd27a64658baa8bd717ac1044989833e1e9c4c445bf867216fa152cf030549274e5e381da854b0a941a18f0c90e73c0c1d98728868721cc1a1887c90bf3acc5f58978897712ec42f49cf87de30fa4e5cea91d761c42375cbf70dd526d674f873a935b37f41448dfa933b008400f8b4c9333037406f88489303005c00c8b4c92f32d8c5fb83828cab06c4557865492eb3e2c7c68063115e2ad438f412f825e2dc23b1cd0307822eb43b1496394c606724abc77116e5176e2ed85b892ab1b4c77b46799bce19e2495c2ff01760b3a48dc833122924165d888b6918f2f1c43e45c78b8e133a406cbeb10190e0e75383828cf32ec433c48b5976210c2452c5b30da504166ed88a48207041408148ab92ea06c21c1c86f070517765be849b0bb9227e05385e90fa1040e08182668f2f28ec63a45c1947e1e5a20ac3450b821052258ce110962383a449c5f3096a1562442c5d3188121a644c81208e7b0c3460244d796f2135c30f46c79b360fec363873c90b3379c216898090af24147b6480d8c262d8a3fcc42d13a119e66f78391885a2d22015c6790721009e0e581c70626072c5bb8b730056009c43d8b71113e119c6034611892e122c65544cd8c223c0c78442e5899a0b923e5c30504f11ed65bd858110d11dd675388588e9f2de451e86868e5f3aa42d946b5830622d2346c0d701a20c4406a8c468cf31dd43a7467387da2d12335c46913d10b265bb82f317ae0b22185c5eb0615026e04d89cc8cab2ab40d1464f8ce21fe409044bf9f162ad47c644a397f20d0c392448d841e18e46c4448986ba17b423b8b4a88e32de40ce848d088305642ec44018c4e2e8c5d643fd814e11021fdcd9b11250e0e5b1876106872e4475d432f936a3bba159c0110339094e2ae86c112f611a433c402384a60d0c29c857917e214bc01189b305662f5c2ff860309620e0c1a284b110ae20cc251819d0ba605640a887c7197a15cc53a823501262dc41408acd009a06e4238832e87070e0c1fd87cb16e50fee65e8b71184e2dca1c1c3cf11750cbe22f848884a7008c1a18bd709621a9c1e786248047094c5b883490686094c5b88385070612c402882b30ba6057c5478023144225a45eb864f094215745b98171080211a4592402396e20e1401183490aba0cba129c343070612c41c280510566174c0af8a8f000a059c5b98253001a0042129c8990f261bf4339805904a63294433438395ca2dca1a1c34315ca2dca1a1c4b1097e2dc416b86551366174c1e7809105f61a2447686150f8e0b3c140838307fa0c0c1fd80510af21cbc15784610686) (ReplayFast.packedGroup 6 0x8c409f85ff0c060f7c0a68f670ba604241138adf0b6a3de40ee85ed04660b842d58f9310563dbc11686c31d8e0f944ce898103120f6c157850b10c504fe51a8231076623d47cd8b7d1dde04fc510867113360d3451a8231076623d47cd8b7d0d46081c0a6808907da3d9c5a38750869b2dec2478ad914762cfc475856b10ca0fa4657413f9e061d0c1168f6f105604fc25582271f2616ac1a683650e920774351823287d314cc4df42599dde34042d68dd303ae1234708862b11ae2f44521839b1bb6366c6c383c116e6189c484885f07661cac5bb80a31e4e00fc5be8eb310b20c0405389cb1dee1aac12c86a30b9232242758283169a099420781ef0e8a241c4da42599dde34042d68dd303ae123446b8e1117a2376c6cd8d8707822dcc313890910be0ecc759885913963bdc35580a716ee18ac521839b0e563c9c01f8f9b16f63de456c8a3b095607cc0c18a5104b20a141418adf169a23d41f4874486db029c5bb83010146298c27588ed14260b12103ca3504622df453188ed0d460ecc7cd88f506da05347bd8f670aba122c51c855109ee081a207ca3504620c047cd8b7d11ea0db47bd84ab014e089c27784f10b6a23640ee855d0bba08ca1f4ceb316e21cec1dbc3951d3d0db651a823111ea2f6456f874106d216d47b381dd0e7e0d7e7c984ab10ad0a967cd8b7d029a3db42f3882b16f63de40b584ab0b4509fe113896c830b3acc375820482d71e1c3a084ab1ef505367b6882b027e12ac3c38ac8827f2dec7bd86a30e823dfc2da8f95158904ee0c1853e825b19c4510813a82130da45084041825a07da01fc03f008220e45b88b7313260cec188895880832df45bb80411e4e3bbc68085ad1ba6075c2468e110c56235c5e88a43073600fc7b48ddb1b362dc45b98d870c4e0f04484885f02123c0c1d986f9105a14b451a86271e4e0f7c7778eb31ba621644e58ef71e1223d47cd823a82133bbc42f8f2717ae180c2ff83df16f215741a285d31ed23acc6e98a19133607bc7cd8913120e3a7c09f885916f63de424789cb11d62cfc5c08ef7025628fc46689e703ea3e2c7c6844b13fa0784295852914d9010602084bd16f102e6402853680833bbc68085ad1ba6075c24688d71c222f446ed8d9b1b0e0f045b986271212217c7598beb0c56290c1cd8b771ed22dc405c8f2710b23aa44e58ef7029a3c9c5bc855d068a174c7b48eef1d6628644cd83b71f363a7c0848b790aba0d14245889d02b2236c489804104c904267bc80cd0211053678182a507661be4784821d146a23d47cd823a808319ac020844c81733bbc68085ad1ba6075c24688d71c222f446ed8d9b1b0e0f045b986271212217c7598beb0c56290c1cd8f6915fe3de442c8ea913963bdc0a68eef1d66374c680848d1bb6366c6c383c11c222dcc313890915fe21644e58ef71ef216b40eb88d717a2217c3158a4307363da42078f0307661be4416821d1e1208bc5c18741017105360a68e9f1ef22de42ae83450ba63da47778eb31f3603347938108829b3c0c152887307663c2410e822f17061d0405c410994e23e2c7c6852b1196114c39d872b0d561d14296888a819b2dec59f88eb15b205341b640b59d4e3da47818873054a0ecc784852d146a23d411d403f96e202d45bc803f005a18bc43d8b72807f2df46c38b71016a00fc5bb8b730c4e0f7c7938eef1a0216b46e981d7091a261431588d717a2290c1cd8f691d66376c6cd83c11212217c0c28f0307661be44168f9b0a5a28d411d88f51e123bdc42c89ca807f2dcc5bc80b5007e00b45b8887b0c5d00fe5b98b7d16f212f405a8b771e4e189c7778d010b5a374c0eb848d1c2218ac46b8bd114860e6c7b48b791d66376c6cd8b71007e02d45bb8b790aba2dc42e98a19133619c40668b771f363c9c5bc855d0c4e0d147778d010b5a374c0eb848d1c2218ac46b8bd114860e6c7b48eb31bb6366c2458369113a361c0ac83c11212217c42c89cb1dee29c446d86771ef503365bd848f15b22fcc59f88eb12262e044ae81a70d66017c4e3844b02d6105c1f488ed134e28dc066814d021231e201fcf0307661ca42968f9b007e2dec7bc83951d3e379c2168def1692217c753882d1d7628d4464823b1f163e3447a8aab0a5627a201fcf9b07663c9c5bc855d068a174c7b48eef1a022dc4245836915ea361c020803f078217c4484832b10be244c41688d908de232211dcf6904762de209dcb710276210a11dcf6d105621842d5823314ca077205acb7d16e62dc46138d871dde34042d68dd303ae1234708862b11ae2f44521839b16e202d45bb8f2717ae189c1ef8f6916f23acc6ed8d9b0782242442f81851e060ecc37c882d0a5a28d41e78f9b04763de45c187410b6a077411985ab10c23db447a8f091dee21644e5423b9f362de42ae83451ed2122c1b4812715720994237854e831327744c08a31151d0616777885f1e4e2f5c30185ff07be2de42ae83450ba63da47598a19133607bc7cd8913120e3a7c7538ebb027e2dec7bc8ad9167e23ac586849703ea01e41b683ad1906232c5758bc70b322b8209fceb31d4e3aec7cd8eef10be2de42e98f6909160da430f85090a1601e42a7846f09b6137451f8ef7178e27740fd827e816b2df45b88b730b423bbc68085ad1ba6075c24688d70dde366c6c383c11bb62dcc3138431085a)) (q (ReplayFast.packedGroup 6 0x2d424a8b711e4e101c3de80ab16ee0bfc0e0855d068a174c4cd838103ea07dc641873111fe0eb420e82af011e19cc217843303420094184828709c60f6451882f28157361c7cd8f691dde3a7c68085ad1ba606040eb87d50dfe38445e8885b07360ecc78187290a5a2ddc2168de716f2125424984910aba3de45bd8b71041e376c6f78b491d4e0e0c4b7882d0b8628d430b89810476076c5e38ebb0b663acc42c83d516aa028c05540b594422dc44b484071d3e34042d68dd30302075c6c3820f11ae1bfc6ed88b71bce37bc5b98b7d16e201e405a85a11f363bbc74f885b073610b45bc834516fa15742658f271ef23da45bb8e1103822d244b38ea707063acc75d845f1e0621cc55c83b30a5a11244168981146a10c20c6cb790aba0d142e98ca912e6063205acb79068a0efc05a83e7122611a4195445f96f22df42ae83450702117a242c18304e511262e98ba5090a023c22489fd164912162e98f8d174a14ac047866088bf2de42e9899b03ea14840478730853f260414f8a0e88a32de45be855d14c611c42c0848b06fe2362218c9d30475101e1ca8b7087a320ec4d08b0c8687374c6f3842d06850efe5bc855d07be12642cb4343949e2da2173c5ed0f450b4617f855e85570b441e8426185ce251a12ecb7d0916259a0afcb790aba135a066c61710b102d61ef8c6480f32dc403c844f16e501e603c803f0af62de203ccb7100f2113c5b9407982be3a7c68085ad1ba606040eb848d11ae1bfc6ed8b71007e01e445b885b14420b4c777839b16f2174c6f38def085a184c6cd8b731b0e11bc2d0862716fa0f045de8e1110b2181475385b3178e3e6c51082d31dde3bdc74f8ea710de0e0c5bc8b7b16fa15741bc83451e4e2b647bc86711ed202d451f8a6b167e18dc4cd80cd1f163e344a181f712e62aa45538a0113e6320c373853306d6197c2cc42079bce10b42378bbc83e31c5440a8644831b081c290418183ae1bba0b4c4511469024e5bc889d02b2024a0afc34916e101e65bc803f03e201e2049c0a3117501e66e98d01091a2dc45b98ddb1b3605a42168093072a01e2049c62708622ef46f38bac80f300fc5be8181143a266c5bc83790ba601e4177857302be08d44b986c080f300fc5be85c916f201e40118e1080f32dc401f8b7916f601e45be8bfd06f2024c68085ad1ba6075c24688d70dde3a7c37f8b730c4e376c6cd81690862136c42d8ea710de128c0c08f9b068a12447938f790ba63da40c6834314e23bdc77789f914161a3c28c8a1d13362dec59f848f019a20c43598b80830334042d68dd303ae123446b86ef1d3e1bfc5b8803f16fa17245b986271bb6366c5bc8079092a05a421884db10b60d141bc8bfd09223c9c7bc8b7b1ed2008c70889091d4e21bc2518f9b031a2a4c2e1809319060f546c3818112f5063674f8ea7007e184c5e385a30b6505a668083c11b0d024e1a28f8b1f1a09742958aa915560374335407996e20e5401f8b7d0b922de42e983790aba22740ac807905de15cc2b6893708be28dc46c81cb0b0a15e45668615011222ea03ccb7916fa22740ac8165068a157426585d300f217245bd803f06f2169c5b88c551b0e162c1df818d167e05a411c88d9055616142bc857304c215b449b825308be024c5e5418d9a0216b46e981d7091a235c3778e9f0dfe2dc401f8b7d0b922dcc3138ddb1b360f0421884db10b612c44848ea710de128c30988bd085a3c9c5bc89b3097a284c68b88f70b662f1c0c68e9f1d4e21bc77c8f9b01690efe5be803f0b922de42ae89b3079e23b424241819d3e3a9c437845f16e22dcc43d8e1116f20bbc2b68613117a3c9c2e98f691ba634044d984bd16de345c47b85b3178e060401288bb011213d412f82810cee148c20381fb077d19de7cd8a92877f161423a4181877e072c0c0418d9bce05320c0c3cf117505a65c6866b031a06040b4466b834614cc0d5823505f90d36177834c8bbb1ac41c345c996e2113c5b945c38b8609722d1c42d1bce374c6808b6908dd154674f83828a7f3a7c2d9416996f623840b4867e8a532c7459b43d185b20f42237cd9b08dd14466808504829b34045b88d170299142e180801d003e28145e6809a8a1334044778b70896724a425944f7856a3032278ceb317a22d4c4bc89ad1691136e2168bfa896728145a6446f96e6361c31388d088ab272c77b44538dda02e2226cad91009105e22a819e881f07244cb43e98392049a1b6c3e5133a26040fd855e807f2dc401f89f9132207da142c2d3186e261a12ecf8b0a2212cc142825c86cb28844b4434d82be2a3a12cc899031108b64c9833b0bad00fe01f8b710b422dca103c08f0e6106263588713073d053645e8204827f0e5474f403f9dde34042d68dd303ae1234708862b11ae2f44521839b16ee00fc7598ddb1b362dc45b98d870c4e0f04484885f16fa3e6c793813f1e4e00fc5b98f9b16fa3bbc68085ad1ba6075c24688d71c222f446ed8d9b1b0e0f04313890910be18ac521839b16ee3acc1d980a30e560964781882d146a08c442c8301014e272c77b8f0911ea06241ef814d1ece04242ae8adf1ef23dec27584ef09e2099446c4189946a08c47cd8b7d16ee0db45bd8f7909562b7c1f584bd1ece0a9209fcd170ce222f41ca8a2111ee3a7c4e58ef71bce10b40c287450df628d41d9872b11ea) (ReplayFast.packedGroup 6 0x290a224cbd10c56290a1f9c1c911da284c10f439994322e044f040a187e6028218ac39916e1042658d8b39162d01e65b880790212266c18a802503ee07bc5738a19140227cc487833b04fe2cf459c8b7318d621ec3c9836b0ff62e245698abd18d2077c3aa85a50d26068c55688aa85631f2c15843fd867e138a1afcb8113110d4e22b8412862b2dc403c810903de243c22442e58c2e07920bac03f16ee07042c08549093a05d2130c0170a1508165b888bd1a02081201acb7d0146298c01a407982122dc403c898d13f207da126c5ed07f901e65b8810916ee01e45bd857b062a2df4245855d03de244c46c8581007e243c4888345133614ac0fa8c830ba6187c17284dd05cd01e65b98b7700f20c040848b7916e207bc488890f16f609341af8eef1c222dc408483151d3e34042d68b7b16ee2de40f78911121e01e4180824d1ba606041a981d70faa2f4442d839b085a379c7cd8b7d1e4e3dec4478ddb1bde2d241c18ea704c23bdc4528b690fca11ba1afc7e5007d09861808f6716f228fc7c58f8d11c6298c05380a30abe23b4275825d94260982126cb2911121d7c565896b049a200203ccb7316e2042418a8e9f1c222de40f78911121e14ac2168de71a02345c45e8a6f1ba6376c6f78b491d4e3bbc2d686e117a20e0c405885b07362ddc7cd8f671e4e3dec313835f16e2042418a8e9f1c222de40f78911121e14ac2168de71a02345c45e8a6f1ba6376c6f78b491d4e3bbc2d686e117a20e0c405885b073619c47cd8a191ece3c9c7bd89431b0e01e477b8a3f1f163e344288ab718f214cc12e435f9d6600fc17f8d8716aa01e442c8ef7147e0d7c7c588510e8a2d945e9452b959617d44b544a3970207ba0b0c66502c111fe38b8b7e8733192c3f841098212019c5b8403586f215fc23b88ed081e1534509819d00b200d41cc842084bb2054329865e82eb165c01f410988fe04245bd81750fca00fa0bacb7117d22df423f8b7b04ba128a00ec01d00322dec0ba87b4894704245bd8a630bda029c18084eb142609e412082c888ff2dec244810884bb32cc0ed8ae516e5076e650803e82132dcc08485a116e104265b888bd1a2e0ecc7778f031ef62dec68085ad1c2209746cd848d0d8e142441786090dde2f44112810916f23da41b481db14860e6c3948f270a5a1cdc7cd85b503ba08cc2d58f93170628d4416847f10bd076e5bd810916f215ec5bb410996e23c9c7cd8d010b5a0974246882f1a2e22f436386090dde38445e882251b3614241d98eef1e063dec1ca8e9f10b60e6c3948de708fe04fc753856d0212185c0ed853f03ca361a23fc6790c2d097668b8a6f04ba2dcc5bb814b1ece3c9c5b884a316f62ddc5108e1116e2340468b8a6f0b5a1b845e882ff02fe17b44058de71f363bbc7bd857b1ece3c9c1ca8e9f10b60e6c2958eef1c2234042d68b71117a345c537880b0dc22f445bd8b77072a3a7c42d839b1e4e15ec7b385ed02fe11fc51089930ce2189c17f8f9b1ef6361c10c8679070625bc7c688510b322adc001853711021fb43fb83770d7e1692295cdd3085a09cc6ed80a91bde0e1c5a487150e260e0c29544a3872a3a7c7088b711a02345c53785ad0dc22f447598b531dde202c521839b16f62ddc51082ff02fe17b47cd8f7b05a22d8c4b78f8b1f1a214455b8533070e02a4139413f827e0e0a12ece111a0216b43708bd110162ddc5be81c11f363bbc5bd8b7116f23da412e8f271d66290c1a4839b1d3e0b44251414b85fe2dec0bf85ed16fa16042ae848b097623640a58ca304c90b465bb899d13020b422cccc89179d165e5bb8b7d038217840474205827e081229fcb710e220e5429f458d8ca608a2202cb711112195c4ff8404862b27fc18a44a396a6128a2c2cb290eae2c522bccbd518a115ce51d8a408adb3c0c1d9882c87ab34045b88d17117a1b8a13fc3d5161908be1d9822e821328d42b6823102123d9c7b6882b04fe05ac25585b51ef62aba2b8cb3f14762c9c4c68b16849b1a64054824d04910f5e173875c858b2ddc20782c50dea0fe21eacc4316250d7e1ea83d90a5a28d45c1874106be29ea0b0c71507ae05822a3c9811332151a14fc99d053d0dd622b83748adb28d41188bd904fd14ae457896e8a471a9415644db9326135e16e831089473bbc5b184a289ab1b346f744a396f63dec1b4896e893322243af824c887711dc571843a891f05b458a44399f162f3c26a843888ff2dec1ae858d09f9117e47a8c4d07cd114617f8b94889320cc43a85f5171d10ce475876b167e312a0e1cf030766070a218c4ab16f110be1ec8a34883b16f42ed440791a62dca202cb710d321b7a1f6c1091ecd0f9e3a28c9087b30ecc35543d587661caa1dfc06113ad0eb650e87fc861317cc20242f78b0615aa143c4a5094e0a1a044c01701110a1e476818c84771d6c190418d96ee284c41240cd85de21ec4f64089803e1e8c5e48ba0804b2dc41b2802480f310b46f38dd31a022dc468b8b550dc626540664025804a2dc403c840714422de45be848b16e606345bc8b7d091616042ae85d311b211444898088831b2ddc0c6847f134626942d287a7170215c2044c3ed011217c419540cd9ba61c4406640b585ee2dda055c2ff0f7900965b88025144225a2047cb77142621c2012cb7d16e200945b985a0804b2ddc03c82ff16f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6479388f484f334040268dd31a2e2dc45378de7102610b46c383d5177a2d545108b730c4e384442c8d010b5a374c0c081d71a2e29bc46b8de7102610b45fd84571e060ecc7598beb0cfe3d9c335856d043a01e401284ab009e09e477784551e12070c3c385b503ba08cc2f8872d1e4e23d2101ca2116e227e44c889e6825b080c4fc812c84f32dc44fc899113cd094e17f87870b6a077411985f117061cb47bc88f5172a3c24140829f0aa9013603c8b7d16e20b3c2ae83450ba60a940e38027039219cc5b9888905ba264c12980a311da1894132800111fa1dbc565819f064a137434c80a7009a04f413c42a5859e01e45b88b7305ba264c188825306022824156824e84f32dc45b9888900f22b64180827916e22dcc444807915b228ec594884f0932082c52888d484f317642678165048e162c52882790be61392127c3010146174c1a282a5049e1cc423481f6849f2df4127825505e62d6444e42a5850a2dc2133c2650a9d094e03c804f05ba2dc44c988890c4e0b3c1a28b7d0aba0ecc56c8eb31e0634042d68d17117a19c45728a6f02ee384441787b1033e069c1bb84dd080a1a6446b80a91d3e099c5e88b530742115c12980ab16ae0bfc27f8265055a3de40268f690e361c3c5a685bd1b0e192c42988c70ada087439b85b503ba08cc2f88b831e4e28d2129cb7100f20b744c98ad90ce205dc0cf8699080a13740d38a2111122df42ae82a508822dc41a28b7d0aba01e4129804d12ee114a167cb7916e60b3c17f82ac859f013c5bc82a516e50ab65b8899300f2013c16e8b2914762b643388177033e2b2c26e8699162a126445c42a596e2264c03c82dd165228ec56c867102ee067c56584dd0d322c5405484990be61b6211fc52d047d080e5be81c100f22de45938a3b18322dc422d868f1162068c3c08c1b08f6139c3b58309040505ce3968172847f1cdc2b685b5146a08fc0ee425d9e1223d4113424196e227e418a42018be2182452f4173840205cc7bc83690861089e5ec87410b6a09040ee4009967600220b9c22702e508065ec87410b6a0804120c2330be2187c1f6884a847f1b4c1194213965a01e45b8899112ea3004488890f159506365bb8833169d05ce2da85f114cd013e5be83df16fa013c248848281732df42b18b6b0a35013e5bc80b9031a2d6c0c18b7d0bd22ecc44f821316e6100c5b8868d009e09940d3819f0cda0d7a027cb7d017206342f48bb3113e084c11f8b730d1a2dc422d817304822df424184a507d6171450981c10c620824027823d0cc109064c9833b0c5d08fe5b889910c59084e2f488b3011e08fc1fa84a50b71063605c80a70bd22df45b88483094a129c109803f16e6063443d879304822e2a0c6cb7707e60632120c0a716fa0fcc050825d0875084e5be8b7117d20c041f98a1304f20904167420981420baa05ccb710172113c5b940b99a0216b45b88d1714de20bc46b8693085a379c1048dd310262fec1128d8707aa2ef41e38f0301723bbc1d985fd07d62dcc7b38b791e4e04fc296856d146a0a9447a8f09084502e65b88b7d01722dcc22d82ff038217a45bc807913f2146434787810d4628ec4c888b112962dd45608abd1586121c23d834713721f6c2c38a03055a10942508a270e060ea4232818307b609ea101c2ff10ce080c30e40b99a0216b45b88d1714de20bc46b8693085a379c1048dd310262fec1128b791ece3c0c2888bbd078e2dcc1f583b31e4e137c5be807916f228ec3518b730bd22c9c60c8b7113f21464433807915b2084c0e380b889bf3bbc2fe813f0a5a15b451a82a511ea3c24211c3951d3e170c5b485a11c2102e65b889f90a32219c03c8a210eee19c41098423103202e43f182ef0a4a1a3c58189ae88472dc403c8a210ce2084c05c879315b5084e5b88079144219c456c84df0aea084c404420996e217a45be8b730dc228240e082ff116602d45ed82d9049e09040c181790fa202a4052826505d613740d2828d04122de43af8b71111201e44fc868f0a4614644e4868d0d8e1eac55d4209828206e421182088dc32dcc2f48b7916e2264c03c8ad90ce22ca437086c70d32137424c80a90db11b865b889930d991b7e51a86d3970617c2133cb710ca6099a366c0790d1a3082363c68d15950fb61f68f688017088400546c395022152133c71504cd08be78183b30cfe184c2de41f18e8a0f6411741ab8ca607c207cc30d133a26044cc8b4d1126026c0d58c7a81bb037407c46939bce10b437b44279432109a33fceb30b6616f433bcbf710a519ae75989d90c6d19964e8885282c31c540b082fc8cc7039c5cb42e59bce0b9431b428b93ba0f944ce8981051510ee1f585e90875197e38985dc8b871cbc4aa45a78b4e2c8c2e144559d66115203ccb7b00f223745be464b843229bc33c8e11141118de4638bf70b2d14fe29f8bf70abd18ce1d985a68207040c38645238a462dc20e6c05b11ee3aa40e641618ca6058230fcf95181118267c986328be33e4c60445db9d5221ba2dacf9b0b6917265fc86f88b871c9437c439b87361be22decbf90e5116ce39287288b572fe439545a78e4a1caa2d1c6cd0c1116665d886088b2f1b4c43e455f8da63be229fcbc71df114ae17782d70cc5142e6428b70858b0b145be443388662dea17bc57f05ed103e2078b7c89bb20dc4004457844a) (q (ReplayFast.packedGroup 6 0x224c07486b481b72a341168b791476036c1468eee81b70a141168b79151a2ca451d824f00fe00341558f7916fa0de474f863f141238441178d17100e361c0db882f11ae2f4442d8b730ebe0ecc78184ab1ece3c9c2338de705fe07042fe852d011e28d42b68383051a0ab416b8091059a02ac45980db0a62184400883470f06095c39840db82e2211c26a8d0301ca036c38784c2855b2824708839085572df41bc85890bda0d74523882311b22a7c3ee420387663c0c74f8202854b1cbc2cb429f8bca067c40c866e845b2a3414f8b5d149608b441b8c0c853f2a3414f890f122220845ae429f951a17945ae899105b63032146c99105b62f146064285850a28844838b7914762dcc311893113c90a16483825d16b909e64838a210af1099e5bc8a3b05ba026a12ec991176d094e11688370991093e5468b2913362d02117cb7d141222b2116c9911821084e231846c84232ca42b9409b96521d7c4468ac30622026c38c42038bfa13c411f4201920e28845ea81db920e1794446819e830300e44c58b7113f228744f341798ed62a744088738825b0c1410d41198c6614b42aa842f011d040e5b8871500721a64359810281f312ac04740b9892228da02dcb71117a340468b805b0b86379c35b40b5892e2362051c8ed058d023e5c18787040101764ec804f87663c0c463856d146a08c42aa825c807300e45b98b71089d01367598beb0cfd00e65be804d0072008c027808f060e013402e847716fa070401c89b3068a15741bc8b7116e62d5c2e680a70bbe284c1a482f906460464155871b05f9013e05a802516e6013c03c84db16e1013e5b8804f011e013401c80b5004a084c1ca82ff015628845be81c10ba60d142ae837912e6259c0b88c83092e028a05ace111a0216b468b8b7114de20bc3ea8bd1011e0bfc405803916e60134510804f16fa0d141d9855d06f23c0c03c89930c4e03e42bd87df0fda3de4793839505a6361c74f8eef16aa216c33c85fd027e15b451a8231044e23d478485c30686222416e88cf062225cc51340a39126150c1f78b42811f00e40268b7d136601e45b8808f014623b45b98993017202d41428b70816b3bbc7088d011b361b0c3ea8bd1091a16b4405804f009a00e45b980790af63de451d862716e2264c79383b31e0628841ca8e9f10b617f46c383c10cf204fc2b68a350462089c47a8f090b8621646e982dd016902e601284d7049d02d6188892f013720dc3bf408f87663c0c0c08eef1c22340424685ad16e6202c6cd86c30faa142431389050cf20f1c2fe8de716e2013445e8d170072013c2bd8f7906923c9c09f8e9f0ada28d4118822711ea3c242e181e51b0d00e65b980390b422dc201cce111a0216b4447882f11ae2f444058b73009a013c5bc8b7113262df40968039011e3bbc2448f79085a379c79383b300f228ec2558f671e060e545108e9f10b617f429687370b6a077411985f1170628d4416813f169208b4409408f93f226440fb403996fa04b40ed85cd0156013402e85890382177c180847706f222cc05a82ab079a0d441ab808f02f2084404d828d0a9a00e405c41db809a013c5bc807916e6189c7088d011b361b0c24688d717a216b4405812d09123de479383b309563d9c7818b711b0e0f0433c83c704063bbc2fe852d0e6e16d40ee82330be22e0c51a882d12f20e0c2ed8e9f03b62162101c36516e104b60968b7316e21682096cb7314422dc41d98e111a0216b468b8a6f105e1f545e8880b040601e40278b79147612ac7b38f0316fa264c3138d8716aa19e41e3812d0c0617fc1a48f2705a63a7c777813f0bfa15b42968a3504a61cbc1168858825b080c5bc82ff009a2dcc07c87ed0fbe38446808b711a2e29bc2d6880b105e1f545e88627009e361c5aa8679078e0ecc5be8589038201e42558f6706f2184c78188b311f611d422d82d903be14ec3af86571ba63a7c42c87750e5e08bc463856d043a099c0968b7084cf3bbc4aa81c31e4e094a116cdd316520b7418885a5106e23e207cc67100f22b645108b711476131410b80f900de1edc2b3878109fe1f4446288d48407080c44c8079056a19c456c8b7914762dc46528b73132608b40f58311121e1eba07cc5f30bda03e2101ce111b36142468085ad1a2e29bc417804d1e06379c3ea880b085a2f441d981811dde2dcc3138679078e17f41d98d9b16e222f468b807916f212ac7b38613009e3c0c6808d8703ca176c5b1856d043a080c78481c30f0e16d40ee82330be21cb479388f48407361c6cd8b71117a345c68085c30aaa3a7c0e681db880e374a07cc07915b221945108b710ce2131403780f883032dc451089f91322279a07cc9af0ed614da026cb7116e61684027807915b20134012803f03b602ac3f280f91ef210b468085ad1ba6075c3ea8de71e4e2dc4255818107663acc7818e1104060a145b8420397a23bbc44784570bfa204c5a4885f0ada28d411887370b6a077411985f117b223d47848555076e214a0edcb71009e2dcc4c9807915b219c40bb85651c2234042d6804d1ba6075c68b8a6f11ae00943138b7d007e12ac0c083b31d663c0c6f3842d10262fec22b8d8716aa0f545de8beb0cfe09e442c8b570cd615b41018b7d0aba00fc0e081db0b02122c052826684073de41018eef08aa3c240e182310e6e16d40ee82330be2) (ReplayFast.packedGroup 6 0x46a02ecb7915b23dec6cd8d8703b22dcc313839d157e2f441d98f031d663c9c68b814b17d619fc116859f00c6033c52286591042319c5f18eef00ba0aaa031cb7915b23dec116859f1d662fac510875f16523d9c5698add1e4e076c74f82d110a63bbc4c880ff1492279c49f89b113ee27bc764863504da06440318662845b2de43af8b291d663c9c41a8837181a3bbc168822d1d3d026e13c8b7d0002003470880b716fa01fc2c188d9148e1bf401d81a5092e0dfc12b8f6716f2003456c8f7b0c7e366c6c381d916e6189c1ce8abf17a2290c2f68eb308ce3c9c510806500a501767598d9b1b0e07645b98627073a2afc5e8814b17d62de46f384070c0e0c646818eef03ca0172032c347067e188c74f83a716a600bc1498b4905a2214c7778991178a0b6c4108a5907fe10245c087af0d3e340c21c8a2b1a2e0b940b44053944200ec0d28b7316f21d7c594846705860ebc203835b1586241c142809b0c462a443ac8933005e0c842f289e306c220d43c886bf05de1614032805280032df41668b79097a2df41668b7904f20c240008b7d06fe0c22000cb7b03960d9c4cd8427039219cc03f88ed00021dbc565842b12a630021b3c07f0c490c261668b7904f22df4184860501710c265be88ad0612266c233838d04f20b345bc8b7d05ae0e142338257059219c42c18b79091615741a2830505ea0d9c1b489c3042d0e365bd8c01012211e21b4c95d144a0f843604309906a20dc5c08a6a859b0b345be8b7306120da41bf8b7c861320dc184837f16f50b365be82cd0c0a0b5c20542cd96fa22b45948b7d071a15cc5bd837f071a19c416b8b2913360b1c52b81ef148a2e0435989db060a0b321c6c835106e2e04535437f80fe298c4764369922a2dea1b3cb79103a171c305432b8a161b6c1954349944219c444a88df069109e65be837d04f201fc476427996fa0e0413c4315801a01fc1b442798c7e38440068d9b1b0e07645b98627073a2afc5e88a4316fa02dc160875f1226179475984671e4e01fc13281a906ce0da47b38279062a345c0a583731ef60dfc4898b7d00fe09940d485e518190dfe77782d11d3e0e34561888d03b623045bc87570fea0f2c25b43738bca28843388a3b15b22f5444a8a8714ee0a7c40c88090f72317213ccf2716f63de41ab84ab04f2080e777820286d309940d48a210ce20dfc4898467068a18940a8829d16f617b40be88f10976130451e87c286cf2df403f837f0c0a0baa18ac30100fe029c275826485832df4489807f04ca06a45bc85e5181a2d7214ec5e5144219c418a8279053a2f54074859b053e01241d140d3813620d416080d284df06943af8b2905ba0b3c1b28311058620dc565826f068e29cc3a7436585ba0c4460042ab9d3e0b420dac62311822484594875f0556062c31181b515221c744338933177e19121adc90704b90d5e4c88a3b178a0b6c60643518eca067a1a4c29d089a04921a1c9130d520d8c3c5886715150c56510831517aa2062191c9770bed0c56510867105ba2b642ba8b8102ee256c323839686130b743468c93033d0bf602c86fc85f32dcc6c3840085e7111c117414b9bce052c1c8408587ee021205bcde7016d0ba62f8861f09563dec42540b7816e052a16cc93310d905a60b4899904d90b567bc80e4859f1d7c56182dd111a28ec594831118022c5c41b8acb1216230449240d396f21d7c5948b7b0afe034c0d48791148a20d432483c5159e2c3c0c1849d148e020416784fc85a33c0c5a983b310a616cc7b38b7901ca151c02742cf9506228215ac8470a26164a156ca2117dd0a4639785c30c660a42155c37718a105a62d38f0304da017c4c08168852310bc02f428d87f6204a136cf03118e172402f856d146908be78183b3087d074e0e985f508f9049e0938a7c8327366c5b98d870c4e064c5d6414b87f6366c5b98d870c4e2e8c5d340db8d3a09b205bc8ad1a2d023e51a805f8a5a023a00ec6ab099a1bea006c0db16f62df41ad82ff03822824006849f09a60b32006cb7d01b62dec0bf85ed00fe003400e85810382152447380970c0617fc1468913121e244446c8acb0aae052c5228757062208bc06d8b7b05fe05fc2f686711442119c2288273008e2d9405b80a903421c3426e805f00860a420a5ca8d16fa036c5bd817f0bda01fc006801d0382160404b828d121e24445658b731226285c46c835b0296119c594877f05aa273c3ee88f30622147c1a381a90836134c53442918d3603ca146cb7d03fe0c945bd86711442256c2f6817f05fe09cc3ff87b6850b24840df8a450c45059e3ae8118803b036c5bd8b7916fa122c0bf82ff0b02070403f85ed02ce0074510867108ce0d1412b891304ca163c0d485ef0bc606fc1488366801b003434a41bf837e249c653426d93222ca452b8a451819095e1748b7c849f14b45b1804f0ada214c51a8b49011e13547c58f8d10a22adc5f140538306014a11fc09106e6172c544422d911a1c62072cf030bfa0e0c11f40db845a2de412783b31e0612ac5468a3b1ece3c9c142863f1d3e0bfc1178d17100e2df45048e111b0e06dc41788d717a2216c06d8eb3051a2d4c77785fd0a5a039403f82ff16fa07045048f7914c60b340648451148e091c3c140e5811e28d42b682d701562d8c45989dd07ca26744c0899905a2232c30185ff04da))) (q (q (ReplayFast.packedGroup 6 0x1df464186c1117605c431286a7076a0ec40a881a1013e10f421a85f3162d014e51d860f076612ac79380e506ae3bba014cb7d00022dec2bf83790052014c1bf847a80a72dcc02e888916fa00045bd857f06f200a42078053093a134c24b857b16f21d7c23388f306420d1c513853505ae0b1a02ec00116f6014c5be857f06f200a4207849d09a601fc35e819c80a700a40008b7b16fa15fc1bf854880532dcc0008b7b0af62de45be837908ce0d7403f8029092e14c452381a500761bf406983bd074d00a60008b7b005217b41ae8b7d0af62de4594857f06f2119c46c802f1106140427d80c900761bf402882af00a62dcc3af8379013e09c445081a105922bcc51182ef05b1014e1e48436805f2dec2bf8a6300fe322c0ce4029805e00045be82fd16f600a403f8a4680532df401780c500022dec2bd8028805f00045be8b7b0afe298c03f802f0192134c5238c8a805f01fc5bd835d16e6266c2bd8b7916522df401484970a62291c0848b17034a2cf44e280d305860d1c4798abd158211fc35e402996f617b403f8a6306ba28744cd8bd716e62de43af857f06f2119c50b8c8b110626a40ce803b00a2288c0d0809f0052222419086db13cd00a648187d3054e0922000c00100522df406380c909a2181424140298c7e38440068b730c4e366c6c381d9073a215400080c51a2e2e8c2cc8bd114862df405b8029005e018c02e800d00020314338806315b205dc7088b731b36361c0ec8627073a345c5d18b7d016e00a4017805316f22ca45dc837f059601945108835106e0b2c40c8b81060a2e7a032c30514f20c9a02ecf7900b9018e7088b73001a366c6c381d90c4e0e7400080c51a2e2e8c5be80b7005200bc0298a210ce22ee406480c716f6291c53185ed06fe134c165817d11e20c143db824704ed014e31f800d0c4e21542cc8bd11486014c16e8ad900ba01d47bc405385722df45eb80c9018e2dec5238a6309a605f447882470ef500be00080c5001a031c5b98b7d005e018c0298b7d12260df41a488ed060a263a031c02f16fa2dec531837f024d00be00080c716e62df45eb802f00a60c54160402f96fa2dec53183e909a500a6338802916f200bc2138ad902ee2b2c108402f801a2dcc00080c51c22189c6cd8d8703b20e7442a8d17174616645e8814b005200bc5bc8b2913363acc5f5863f148628845be8f270c0617fc15c89e113522d0448789111d3e2dec7bd8acb12d6214c2f680db06ee3bbc42f8f6716f22df453184d302fa17bc1458166805f19c45bd80c701922df452380c514c60dfc269898f0a9206a4182858313b61acc4e18cae805300045b980c716fa0e040298b7b07d2298c269400180022df403f860505ae0bac16380290df9000631f8e11001a366c6c381d916e6189c1ce8abf17a2290c5be80b7005e3de45bd800100ba2dcc03f802f16f609e40298b7c80bb2de42558f671e4e099c1ab820280a7157456c82dd08ce19c40bb8201123a1e34024829f12220c445658c010baa2ca423c808d126d00be5be88dd16fa0dfc01780530a5e0b5c163405396fa00bc2ab85630ad22dcc0318b790ebe00346cd8d8703b2189c1ce80b708ce3844029814b0cf22d2468b83c105320a3c1858d03170e06e44448473064204a404c4053801a19c4017806316f22ca402e863f1c22366c6c381d916e6189c1ce8abf17a2290c000807f16fa01940d280531ef628ec16e81770fba0c445658c3b1621014e0068b73000201fc7088d9b1b0e0764313839d157e2f4431f8a4300ba018c017806500a63a7c5b980631c2200346cd8d8703b2189c1ce8abf17a200047938eb30c7e290c1688eef144225a435e40998ca60a5a032c5ed16fa298c0ce81a902fa01d456a8f7b144219c45be856916f21d7c5948a631d663c9c523819d035205f43a68317064a2bbc18d895d06223a7c16889e71dde26c44fb89ef0bd62bcc3e68ab1156a039c092405394422de45b98907050a257a017c06300ba3844006800116fa02dc13c8b7d16f218fc0068d9b1b0e07645b98627073a2afc5e88a4308ce19c4029809b00ca00ec37e826f01320e9c7bd802f05262d247598a211e4e3a7c1688eef1322296435e406596fa2dcc00686710136366c6c381d90c4e0e7455f8bd100fe17b4531819d035205f403a8ad500ca345c0a540659d3e2df4531837f07a614e403f819d11e218fc5218eb31e4e3dec1688eef02fa06a42f68c0d03ce02a4123827680a728845be8f6716f218fc0068d9b1b0e07645b98627073a2afc5e88a4300fe17b475984671e4e236424b8a47034a00ec37e826f00a63dec032409b94422de44838285018101d63388b7916520dcc0bb809a80c709e40318b7d06fe157412b807f14c619c4510807508e1026e4888acb06c9018e5be837f04ae01fc5318b730ce2288403a819d035200345be837f0aba298c2f6807f04ae018c2cf834503b627041f4819c80eb15741a28467007625841d7890712e20302031ca210ce2122c2ae834508ce20d441b8b8101821f0c0df8325138206740a8817d11e20a7426081d480bb38440008b7d04f2026c2b4805d16fa026c1bf853105ae0b1a02ecb7d06fe160c12b800d15b218fc6cd8d8703b22dcc313839d157e2f44521807f0bda298c233805d0602029c2758075033a00ec37e8037022e10d41aa81a105ae) (ReplayFast.packedGroup 6 0x2c9c58b8c3b1e4e3d9c2558b41153a232c537815281b72dec552816513e2053a00ace11000210b46e98de7115a345c51d8b7b1b0e06dc4098b4903523dec24b880703ae1f545e881251d3e3acc5a987c510b628844c882d70122136427a87c71ece00544b48c0d13c207dc6818913135626dc06d8f17144225a468181b710262d244298a3b1ef62dec24b8f270c2e21444f588cb0dc6231c2d58b690a5a1cec2af801d07b21acc5308a3515fa089c466845f064a08ac0ff8d9a81b7036c5b4808d0dc6160408d8d2b1a5204e446c8603026d036e75988531e4e19ac06d86330d66298402f8afd146a23341ec893d0abe3b2439d4137826e146a0b6c8d70891053e55e80e7042d02b63b48eb3000207245b98013001e2dec523814f1ef606a46e98f2700ce26445108d03188e07dc6f385ad10761a5c4fb89ef085a0fa437b81d704fe17b40858d871ece083c4098bfb08ae2d4c05685830b0211bc44c87930ce21fec5de8ae90f5a052442988af063a232c13640ad96f605f40e48aa50026003c523801505ae15242fc80970bfe180c15e855704ea090c05680f480e72e041a4407180e601c453a4169892e0de411c834b0a91059e03c8379047102d605a802282c7174c6278ac682c30bbc16b867482bb25040ce41538cca09b2082c1b702090546233833f088a0e2c4e7414b83a2067a094c031140e0682093c555045d0496483825c823701e45be81c116f6178453e4117872a241c37983ef097e1062081c9ad169103fe4d1829e81bb28842408c4681b718dc0b4401d8a7e007451a8231045e089a069cad3157a1952067c20f1026374c05a40b78782303c68140258046009205ac00114122dda050c0cf0135024e05b8b7080d700e451480928047008c5b88b7300f200e421385f50d99008e5b880230e4600e2011c06b01a62ddc0118b7d0c0a0284241809f96ee1814143406b81a62ddc01185c516fa18141bc8039143a01ac01c8b71143a197c0698b7700462df43028079013e00e450e8b7116e622240118b7d01a62ddc302837900f2037c071884f0436040c32981c70f2a225c45187e30fd61e2411484110fae19ea04fc0b5092215742bd8a3b013d02d601c8b71143a197c03c878101a62dcc5bb802316fa1a14444860506f22cfc51d8b2905ba29ac2fa87dd0d0e057440c8827016901ae5bc820d09221574031899b04aa072c4b9806b0829034e0118b7d07be008c241802316fa00e403c849112362de2067c03916e222641d640c1807212e45b840b99702058a05bc0e30b1902d65b9803900f22dc404d894d102223a420b409f96fa0de401c80790aa62cfc17b809b80721abc03c409380722dc407480dc8047024c4198023169e2dc2011c079012600e459f879716f2008c5be409396ee00e45b885f50072026c5be899b00f230a414a849714760694049409b80f200e459f809b0f2e2de45be8b710046063204dc03916ee28745b88e111a0216b468b8a6f105e01e404d8d9b0cbe142404f857b1ef202d406f881b0742060433c85991dde2f446808b71117a29bc2d6803910160f1c09f8de710363c9c4cd807916e6361c16e81e503a6176c74f82911ed208444208178816b0d145be855d16ee15ec7bc803916e2287432f899b16fa0de403c8b731b0e222416e862703a63a7c0b083a1034602d47b480b71dde2cb43528269141609044dd815d06a102de6808b71117a345c7088ba90b5a29bc41785a317a21dd43778225078e3c9c09f82911bce079205ac07900722cfc1088a3b165205b204fc039133601e459f8b7914762d0a04dc03916ee266c5be837900f2162404d8039133601e45bc8b291681026e2ae80b5185102664068b9116c502366cd82f880d716ec0358236810327ec0fb407580022ddc03a879316e501d6000890c80c702e45be405d9dde15540f8400180022b945b94029922e1e92006c71f03d1000602e802916f22ca40068b7316fa1a14302800108ce0fac03f8065131e018c17a83030c220d1c0dd807505ae129c5bb8531120101d65bc8b7d165228ec2338b7300c61f7454c8a970d0a18441a385570ac615a430283790dca224420e800912ca2e1c0da83ab035e0124150832080cb072c0e485bf11d9018e5bc8a3b16fa18141bc854d0a96160c268800900761bf40da83b9074d017600684bd16f900a6006800116fa18141bc8b7b06b2104403f88ec801b00a4000800d16f22dcc16e805d111a0c441298b5c80bb2df403f83790aba0d143c683c311b1014e18282b9054e1c24368874a801b2df445680290002361c5b98e11001a345c0a580631ef20174167807f0c7e00346cd81d90c4e0e7455f8bd1078e2df41bc8e9f0f1a3d9c029405d80c63de45b98001005238440068d9b1b0e0764313839d157e2f4468b814b00ba18fc1e38a3b16fa0de403f801111da28dc4488f67001206d474f805280c72dcc00080291c2200346cd8d8703b2189c1ce8abf17a2345c0a5805d14762ca416e8b7d06f215fc2078063093a01fc1bf819d07a606943ee831114e62c5a031cb7d0afe0dfc2a4405d8c7e0f1c51d8b2916fa0de42338bd7059e183c74f807f00ba01fc1678b7d0af6018c298826f148d018e51d85ed06ba2df42bf875f16520de423388d90c221f741a38a73153e16c458b81530a0e020454d405d9ef2014c7b383450aba)) (q (ReplayFast.packedGroup 6 0x7ec1fe81a0802f01b47088001085a374c6f3802f144201044d28629115a345c23385e5015a204c5a483b3100e075c3ea86f117a2089474f885b122607dc3018f27002a3bbc16b809109b213d43e38f67002e0ecc77781c90036007c19f8bcf0e6203947bc8aa502fa091200bc069002e010c06d86d10e1a02a435684eb0eba0b5206dc09105ae03ac496893b0266146c4bd4041805e119c5108041002a000416b809109b206a45c0892f13ca0fbc4d1814b06560ae406d804103522e0449c814a81b7036c74f806d1c2200046e988ad1a2e201c0eb87d517a210b46f3802f144206a45c089e5008224bc4d1814b0db6340c16b809109b2119c00a893514de204c5a487751e060ecc77786f1044a216c2fe832b0572012407585a50cda180c79384f50f8e3d9c00b8981125a04d4099870d0a3602a426184eb1b0e3acc7bc824e81b71114034c263095e01a2036c467008202440d482d70ed201b405e80d112220cac506406d805e0af43b484671442180c2ff81a90622169406e86291076244c13f8b730be6168400082d70122136427a80f50062156419f84e3023e1a6c434404180821e545b94041835200547778041147612ac03680db1ef228847938001085a379c04882d70f8e3d9c6e989a50c520ecc74f8b730f8a1e4c70888ad1a2e201c0eb87d517a2216c0568813169203941bd86b30fc6085a06dcb8114420c444f040b3854a0a42056c1b71b0d01b600a8eef000210b46f381a91ba62dcc6c387930f2a076470888ad03ae345c3ea81b717a2204c5a4806d01aa02b40ed8550815b00045b987931c22374c6c381d903ae1f545e888ad1a2e06dc315842d1bce204c5a483c703521e5418881c9154a059402084ab0ce2288479380151dde024416b87c71ece03540ed89e708ce0ecc2f68e9f146614b402f856d146a1e1c2da81dd046617c4396822f0b862da4046883d0fda1eda036c1a906222884497405f86222b640048a3b14421acc1968109137e085c590838b02ae063c1a387b28083288479380151dde000416b809109b210b46f387c71ece06a46e98b7b1ef605f45b98d870f26189c3ca81d91c2222b418881d71a2e1f540db8bd1102618ac5a483c7008203540ed89e71d3e0e0c3ba805f0fda366c0468b690522170c397885113d60f6431988cb146a08740278227137e0f9c3688bc280bf0ab410b86b3022501060d48311144224ba017cf27002a3bbc0008dd3085a379c378809105ae1f1c7b381c90352248c68b880703ae1f5401780ad044a03fc708898f160e02cc18283c7055a085c08d80010392248c01782d701fe2c1c4c78305042e02b46e98d17100e075c3ea842d1bce1bc411280b3078e384479380151dde02443e38f6700be07240568001085a379c6e9809900da176c5b98a21120e1c040208e11160e2da40c9406d8002374c0e489231a2e201c0eb87d5085a379c16b8e9f16e60e0c5e88bfb1c22204c3b487a90c71017e02f8b73011a2da403686b31e0615b41d985fd146a08740b9822f08aa0de406d406d83522e041a4837901b5017e7bc84ab14760004793809105ae1f1c7b3812500020724491809105ae1f1c7b381a917020ecc519805f146a15b4359806d131e0c1410b412594d6023a08dcb7b1ef605f45b9808d0f2a2da418885db0132044c359839882270f5c04740ff8f262dca059ce11160e0a345a440ad8002374c4918d17100e075c3ea842d1bce0b5c5e88bfb1c22204c3b487a907f502665b18761172219da047cf030ada0ecc2fe808e80db2174287404189021e9a017cb73039206a4036802f12260104036802f0392248c5108061131e2c1c18280990b06152204cc91306f22e7a020c04101ba03fa036c0011ba607244918d17100e075c3ea842d1bce1bc46c381b710262fec1128a211e4e005477782d7012213643e38f67092e127c0368b7b1ef2287c45484ab015a0184708898f160e2d24182808d078e19c41568ad916d218842ed818b01323a7c14840ad9246288404882d708161ea4550846702420ab42d08ad917ca00c4306402f800207244918a2105ae024426c802f015a00040e4892314420b5c04884d909ea01240208061131e2c1c182830305ea048433883630d960fe42a580b308c203ac09781350342052442640ad839231640008dd31246345c40381d70faa10b46f386f11b0e06dc4098bfb044a288479380151dde0b5c04884d90f8e3d9c0308e11131e2c1c5a483051b3602341e381210ce20ab43138363038a2da408988af064e2f7c42485db03062d8c32e81470d9e340c0e685550c6604641ec852d1ef23dec51a80db015a05ca017c40b0f522a842338121055a0d8c2d0802f17c902b60c283e68083024416b840b08ce1684285402f80621d2c306401593222c9c00781a9024a3a7c00a80dd121e2e04488883b182e300424b802f0159005600780150082125c51d802e80830724000801506f222b45b98991164e024416b87c7001e004c0d48b17161e046c5108b27181a2cec2f28041025625444d889f713de1c340cb894482372dec523857f154a285c0b28c0d13e2010206dc57f132d005600a8e110002374c4568d17100e075c3ea8bd10392049474f8eb316a61f1442d8b7313222c9c16b809109b210b46f387c703522c5c5878c0d03ee04ac4d889f713de25140c880db1322) (ReplayFast.packedGroup 6 0x2dda042ca4b0f7d00a6082802880e701cc0ee40018002008a03ac075004501f60118dd31a0216b40eb4073802e08ca037cb77113202da033cb790b821d54321406596fa00b600b8065000201cc045806f132200b416b856f0aba0204379806712b2244419d87530ba612a40778043007630b41a085f70a4202bc24b8625098e1e140d380a502ca1e9c60684f70f3232dc2424073802e2de43a9883910763032037c91318e1019601c85710049005e00b8b7c80c7066450a405f9132193a028c077095a2dca00bc68d002e01444d28b0b114d014600b8b7700a220ec41c8c4680a3005c5bb88990f822dca018c899172d005e00b8039143a2dc401880bb00a20f7c241809f0cbe009401b806507d6018c5bd8a3b167e23ac02f8ad90b2a312c43c809b0fc600ba028c0310196018c5bd8017004a28ec01c8a1d167e266c5b880090cbe01445bd8a3b0ed60dea028c09b04361c5444b8b7f138625343eb89e680630f3c00b83df00a2018c5bd8025147600e459f848316e620a401f8039143a2dc40128b7b094a027c476865f065207e410d809b0f021dac2b5868100621fbc4e1870680a317a40318b7b002e009451d8039143a2cfc4cd8b7107be279c1f582d308d2111424185c5079e134401b80510a8606b457180a0802f0f7c03984a5094e134c03788ed0146005c39a407387be120a037c0c70109018e1ef849b0245011650e85dc807b10a4039401786020adc18283df00fa0de4037803d002e018c5bc403d8002033435081650122119c1548c5306f2171415d81170d460fac39880450072000415482bb0b8a314c1f580910d4231bc4ea841918be059436d86dd01ee00f44bd856915f618ea022cb7b008a317c1a381f709862dcc57b861080fb033415482bb05fe044a00bc0cd060a266c17f8a1d13ce29ac1518ca908ce0adc1ef80010d42059416b8c530b8a02440568a6b143a0bb423382b705761714000809105ae097c03e83df0d4205946298b3f11360a244918303017e2dcc3c98be701261ff44f98a010db6309c36e87810d162be400b81b306d502b65bd849b0d522bec08d8b73143a0aec2eb812901ea142c0028101038a17ec390870b10cd01be51083df16e201e401c802502ce02b41d6806f167e23ac4a7878108221a0a089ca210b8a00fc65888690002119c04880a9022603e410f803b006e05745bc40cd85520adc15d830507be264408e806716e2275c1808cb10ce232a4379895901520334031891116f22c9c01b81a716e61aec60687570f7616dc3aa8342823b0f7c15b837900c62de42088b7b02d20c041ef82a90576275c5938b73183201b208dc839107624ba049c12901260cfc2ab835282270fd440f41078ac6041a082c34107ba17da051cb7705ae028a07fc83905e103e607b871b01d9028601280c1014103ce05a89910d42024416b83ef11521ba453a825b16f20a0414185d1001e01fc034846704ca317c07283db075e155c11f40698c060c3c517806881cb0704048826513aa0ce42698c8c81c73d9c5bc8b7b1ef203e2019c033007a03da004cad7001103764cd8b4081b7031c01b40bd80f62c5a056c1ef0071024e5b8809105ae05c4094407b8be60222017c84f05de00bc09682ca8097231c5bd8f790956046201bc04b00f600fc01c899b16fa2dc403381f5060e18141f584450daa00dc104407b80f6000416b8b31012217140258b7d08ce00ec02184d10dae12bc1f883390662025420f407b8002024402580c505ae314c2e2846701ee0474128833f16c1012e5be804b09361814091404b809628845be860500d201ec5be804b0c0a02b404980bd16e5033651084c4817b2dec56c8671147628842268349098a244c3c081a311be2194031895d15e205ec4a240ad96fa18140e582ea80f72df45bd800300f62b642f480ad0392072c0e388ed16e6099412584d10cd22f9c1998183060a1e3a056cb7b00f6012c5be80e305ae18145b9806d081603241754093860a22644c7407b809628845be860500d30b5c1df8b0680972df4302848316fa181401f8b71007228842d485b70b5e02b405e80df0006199c38a82ff0e1a12d4054806900f62dcc177823d012611a402540bd8c0a2dc401c8459015a16bc03c8b3f11d6266c51d80bd00f22b6205ecaed0d06060c3c083ad186a0c14225806904f608f40a040ad96e22884169406d95b219c444c8ca503d500fe011803e80d3070449588b280bf179c219405b860a226415f40538f02219c0d1876b0cb501060118b730c4e361c6e9842d00b500c603c80250f022dcc5be809b154623ec31e401796e6005c11d402f96e6033442740178d5223ec24b82f6802710b46f38dd3100e075c3ea8104801f288401786030bfe3c9c00a8eef0002374c2168de70de20b5c04884d909ea1f1c7b3800f0026119c0368e11115a345c40381d70faa2f441128041134a07dc3148e9f10b6005c35986710e0e1c3418286d11a0600c4000806d115a010400b89a516e607dc05e846701220b5c3e381a914762cfc02f816517b900c65bd8f7b148e05f46c3820f10262d243ba803116d202cc7c58f8d0a2e147434d80f3008601a2018cd8716f602343718581056a0c5a00bc671005e288402089a50c52179448981f7000201b445684670bfe0b5c04884d909ea005c18282b900a61c2436880f10062)))) (q (q (ReplayFast.packedGroup 6 0x278407b8a3b167e2dcc01a879111d619c456c8943170206ac35988cd0896011402385ed05c22df41808261014e11dc12684eb046a01042104047813619f43f18188808b00e403c802501ba2dc450e899b16e600d43c889e117021acc4a181ab1476042400489e713e62c841b5865f16fe034c41f404180b219ca01ac025007201e451d899b021200245b88a1d13ce27cc06e8b2116e60dac4f08035110e2e243eb8abd15a2250c0d84035804a00e403c8a3b133604240048b71143a279c4f980dd16422dcc1b589e1109e233c25086c9006a009401c8079147600ac5be899b021200245b88a1d13ce27cc06e8b2113522dcc1b58bd701ee2cfc18088eb014e010429783bb12f501060208079007223ac180802501ba28ec59f8a53129a04ec07e404183be293450b84ef129900d632f81211286034c073402f80f2009454e876b01f900ae015839516e100ae07b802516fa00e403c802b03820bfc0358b7d16e200ac17f81c101ee01e40128a3b00722cfc2c48041006a31ac01782c511d61f9c3f9867c80832dcc07b802b05fe2dc45be845b0f9200940e0864d008200e402980470e260112035ca290ce201ac03c8ad9004a28ec5be803916e231ac01780530fce027c0f9406b816e1fa427780a90fca1c1c03587f7020902de01c8079167e009456c80b711d628ec5b8809b0cfa1fdc0c4406580ca26443c986b9107620e46234017802e02f206ec01701b9023e00b808e8097005c025400f802e003a059c0170165048e00b826c809f005c0274109802e042208fc017091d047600b827e8237005c1e84119802e14a208bc017066d03a600b8c3c810b005c04240e3802e3092070c0170ea5037e00b899e81b7005c60040c1802e149a05cc0171629017600b8b0c80ab005c587403580722df407b8b7305fe2dc422d87c9004a0704326804100f228ec59f80350072266c17f8079167e00945b888eb15b2029c0c48c3509de1fdc4de4035806a026a023c079004a28ec01c8b3f013605fc27684e909de12d402380a916fa162401280790f02068c002805501fa1fdc0aa4053804a00e45b8821b0fda00ba020c079004a28ec01c80df01d2014c31e87f30ad605fc274827a8057009403c802b153a1dac07e402b96e6038c08b802b060a010401c821b16e1010603c8025147600e4514867108521c1c35886b30346324c05c402b802e044c0118dd300fa1b143ea80ff085a2fec1128e9f10b63bbc08a8f671a02032c1c180d7007e184c6cd80e3022e01041ec821d1b0e379c5b888bd0c2e345c070872f00f2036c0608e11029a01740b98f270055036e00b81130046374c03e86c50faa03fc2168bfb044a3a7c42d8eef022a3d9c68080cb0706035c6cd80e3022e01041ec821d1a2e361c30b8de7004a00e403c8b710bda036c7938781146a03f40b98c49005632cc7088204822f00d401f40e39d3e008c6e98b731a02032c6f3846f01c600e450e8b7102263bbc03e87d501fe10b45fd838307b2170c5b48e11192602ec2b240e3802e044c0118dd300fa1b143ea80ff085a2fec112885b1dde04547b38d0101960e0c06b821d01c63c9c51a4115822a26a401c4115822a009401c899b143a046452d8a5d12e6045a08cc017007201e406e8024822b005c07b8079004a28ec01c8b3f11d62b6408c868314aa045458b411996fa00fc0e0858104ad03de5be803901ee01e208bcb7d06f2008c2e983450aba320c3738171069a0c8208ac99b0071044e00b8039004a267c03c41058f0203f207fc0231ba634046c3820f1bce204a07ec079004a28ec01c8b3f081903e65ae803881ef244c1bc8bf281eb169c06b40299b0e00a206dca1d0cbd018e06a838280b71cb40b582e900e5014e07e875b00a500f670780d4806f02345b4402d82561c1a014c1b701a900766388911121e2df4016833b0f82226200acb7d16ee22b400a8b2b0c0a00dc06d805b034e00f200acb73144225a46818de71c2210b400a8b49019e361a00acb7d115a0d6c5bb87531476288407a8c711226007417f87bd0b2217cc044899103ee27dc2948063168e005426980c9018e2cec56c834f005204ac1c38217032e1fdc0738abd036224f41c48a4711f900a63388ad90eee303440c87550eda203c44b80e7071e2af40d8897f161200a42b0403d807a2dca00ec9910eee1d4c51d81f70b222cec2948ad90ce20d3c00e812b181a20643b3401d8b222cec4c88a3b0a52267c3a98b7d115a28844b4835b1d3e03d40fb8d9b1d66214c4fb8b7718e2244c00a84d30192031c70880751ba6345c40381d70faa2f445a986ef08ae379c78186171e4e085c44b87e1118e17246c387630e7600747bc8a4711f903d65be88ad16ee0b5c39982c9060a2dcc01e812b042d03be7b38a35043a02b67bc8b7b16f23d9c25580ac814b3c0c42f856d0736029206bceef076628ca037cb731b0e1e4c03740d59bce1fe2068c0f90229033616b850a817b0abc0d08ab30179032e5b98d8703b218e43138d9b078222d410340bf93360fbc32080388177034406a80d70b4902de3b58a9d147621da057c281063d029629680a4815b1cdc05640a58e6e0292056c6d300e5029636f807281472d8c00b811880c706540cd8062814327741b6409f804605d2039c073002e16d2017cc6b005d026e04d802481272e040a5408b81fe) (q (ReplayFast.packedGroup 6 0x2dcc002c7930f82018414d88450e4e0014036805f034607b45bd858306e2060c18885ed0071010600188990062006436786d110d61e7c18881f6807f170c1ec403d891215b422a821d0386016c793822e806701d4001803319660a0c04889a3134a1eec00c801316f214ac03880770a8a044413b40339132004c5bc8019006628ec5bd801316f2006408e85f3144219c4170403380060584048877900ed00be6e9800916e600643ec80ca804317c41308bce8033000c004883316e61e4c4c1801316f20244017801900420a0c03b80710a8a00cc01e85f30bda2dec51d811f00d900f6001883316e61e4c4c1802f00e20a0c6598276806700cc07d810104f900ce64d800308ce02445b987930602043428a8312805f000c5b98793107220ec510802f009202ec049402f96e61684001883b1072119c0488b730f26260c30080eb0062211401a8c468057247c001401396e6004c032802f16f6004c4c8857b03ee27d4015402f96f600bc0018b73002626445be855d14c6258401987930a062e2a019c19d034e2884045892e805f004c4c889f503ed00ae009899101022df42ae8b7b09162dcc3c9802b19522362015c00316fa157401380091966160c2be802b0c36244c29e854112460cf2015c5ed0ce20ac2013c0030bfe173c16f401d96e6189c6e98e0f00de2162009cb5d0005002600180b50012374c00e8d17100e075c3ea842d1bce1bc441c883b1b0e004c0db8225004e00ac4c88009107220ec623402b9dde024423389351e060ecc2fe83c7005600f2013cd87004e002441c883b005e2644623402f8006007468b81b7001202d400988391076374c777809108ce00bc0048839107624d2017c56d1702288405d89e50056383c06a83831d3e24e43e74027804e3c9c51a40278462009a015c003144202ec41c883b17020b5c3b4885d0656024a013c009107220ec606802b015a05fc0138009107220ec17385ed000602445108c470b4a0fbc33682e113a900ae004883b1072303407c8009107220ec49a40278006009c17f830516e6006c00c801d001220e441d8a2108ce16943cd866d0c320244384884510fd009e00180b516e600246e9801d1a2e201c0eb87d51bce20e441d842d004e2e0451084670056002441c883b126900ae7818f2718e2169405d8eef01f21e6c3368651012602441d9835f1d3e1f14537881317f6216c2fe80ef105a0e0c5a48e0f09620332013c4ff1965007e00182e3044604c4057401d803e000c00e8009061a1ef441c883b01220fbc4d18035062209443878c5f16e6000c3cd8467012219b41af86011305007e004883910762884497401d8012264441d8839188d0026017800902fe00741398cb2803b17b4004c003003e00740048b7316fa1e4c35c807f001e0aca00fc00316f600740048b730ee22df41bc84671476009c00f8339071602e444985b10f3a288465c89070ca2019c49881ce80132dcc5bd800902c601ec00180b516f600740708a3b00121de44d289a30f4e15146f38117139e007c0228b7d1e4e119c0488eef004e10b46e981a118be14ac0158a211a2e201c0eb87d5007e307c1c9876900fe003c019826501ca0eaa01fc80703ae3acc1d98f0301da29bc3b488131c1e2fec5a4816d101a013401f40098006007c0228b7b003a045c7938eb301c20ecc23380b501223c0c77780271ba600241f789a5134631b462f8b730f4e14ac0158d17100e075c020800316f60074070809108ce00244d289a3008a0fbc6368b7d16e61e9c3988c1f00fe003c0724041883229bc3b488d71c1e2f440b680408057000c300850d018a307a004c00316f6007408b8a3b0f0a04740708467016a0244398833916fa3c9c75983b31e063bbc013801f144218a474f87c50056260438285fd01de15b45b18b53008e345c02b8bb30011011e0098d86808b2dec00e8a3b003e00640228a2101761de44d280ab114d01160228003016a024451080bb134a0142022c02b0239010606a85fd101a00fe2b680ee803b2dec5b9801d00062d745bc401f80062df4020803516fa16040bf801f007e000c2f68467007101065bd8041007e2de42ae8341008a2dcc00e404581f2230c2ad80b1099501065b680358006119c01a403f8006038451d81508073000c04b8083092e03a402a85450122104c058809509f9007e00f801b16f20d040af403587de2644222402f8ee22dca015c9571125009e51d80e9022e03e2012c159092a2272011c003004e030a004c003033a19cc0434007918e03d2001c03915ce00e40018b7711322dc40038715073e1acc514800900062ddc01c808500f1002605d819e800f01e401c88eb167e2b640128a3b00062ddc5b882590f022a543b6811b0945000e03c8039167e2dc44cd8a1d005e00d401f88eb0ce22b6417f895d0046010401a803f004605fc03c8ad916fa00ac01c88eb0ce2257417f8b71143a266c4f389f3004a037459089731476042400489a90bfe180c07b800315d625f45c480e7000e086c053873d139a138427c833f09c60dd2020c7e509fe31e40548187138d008e01a8eb3007226a474f8023085a03fc03c8427004a28ec59f899b00ba28744f0890f067638445a4885300fa1f545fd8b53007e374c362822510b63c9c08a8f6702263bbc05b8999009500d60178b71007201e40128a1d1336) (ReplayFast.packedGroup 6 0x3a7c5a986f1044a290c0648f790ce60054001800101220bec0158020802b2de47b3801509563bbc00e401796f62ffc0018b7b16ee23f426940098006003c00440118006031c06482d7000205ba003cde7000600145bb8007001e0022003c003000a22b4489800d186e005c5cb867108ce2ddc16b80010d120244003857717fe15f40088003000a2ddc47e84d280230b2414d80f105ea2d4428d801a800f000c00288ad122600344838c37002e0ab45cb867108ce2ddc16b80010d1202442c18b7b00fe00940018005115a244c0068907186e005c6818f7916f60ab43388e1116ee00042168dd31a2e201c0eb810b17a21b141128e9f10b6119c04882d70c2e03242698f2713ce19cc19c8b731b0e0dbc0678b490eea001c001833916f60004048858305ae14e42978011066a1dcc2fb8b85064a25dc5bc820b09e5001e4598d9b085211343b18b8110921cbc50d802d000e013c19780da804b1ccc16486bd053603c417a830316e60674393851b089a0ce401281a2804f2de47b384ab0246028c06f8eee803717442ff801a804b0f0c191401f800600145bb800f0011005e0018005115a2e5c36881f6801b000c0028b7716fa00945bc800f001a2dec00b8003000a2ddc5be802516f200345bd800f188a134a00bc00316fa00145bb82d7059230dc03f8c45033a1af437e8a2d13cd003600180271ef2241c0068467000a2ddc16b80010d120244777802516f212ac51d8b7d001e3d9c489802f0e6601a405580c909a619cc2ce8339088a005c22181e1003e146a017c003000a2df4456890716ee000474f87c51c22374c68b880703ae1f545e8885b1bce0fec06a8775003b000c5be88ad1a2e3a7c5bb8001085a374c7088f27011a0072013c027000600145bb82d7004a2de45be800f0e6631142694027800600145be802516f22ddc00782d7004e0c145b9800315b200145be88ad0ce200945bc8c3708520c9c5c08a85005a0472013c2c9188a134a006c003001a00145be88ad122600945bc80270ce203045428a7314fe2cec0708a3b023230dc5bb82d7002a250c0178305112e0b24135800316fa00145bb80c70192291c0188003000a2ddc5eb88ad0ce2032406389e702b6291c5b9834f04d6285c0d84031995a2dcc40b845c805f200c0168145125d0036001800516fa22b4489802516f2009c33880c1150a29cc53f8b3b164e28ec08c8c3716ee0b5c17f87330382114427f80c9018e005414480a90f6e279c5238b7312861c343ef89f7142e306445f81b10019009e0018f79004a2de406085f301be2c9c2558a3b120e3a7c3e280051c222ddc0008dd316fa22b468b880703ae1f545e8885b1ece30dc30b8ad9004e02ac0448f2714b200545a68b731a06252460c888f0416361c06a8be304321dd442c802e804f000c0128b7901be12ac4838e9f0f8a00147088b770002374c5be88ad1a2e201c0eb87d517a2216c7b386171b360fec06a87750062000c56c80050ce200945bc80c1167628ec08c8c370066000c5bc8b27147630640028e1116ee00046e98b7d115a345c40381d70faa2f444838e9f07f603543ba8d9b0ce217cc06f80e109561f1442d8de71ece30dc216861703061dac0a187a317c62e04016812b0e1a326429982831a06361c5a681cd004d00ce1938897002a279c1358943069e2a5c47240319b123c9c5d1801510b21d1c017c72f0245009e7938122804b000c0028b7d115a241c61b891316ee0b5c5998b7311b2125c24a84930916134c5bd873305920c14181867115b210a41938b5d1702060c040802d0f6e009c3c2861b04ed008e0018f670a5a0b5c00086890ada28d4077805b0142049a010c2af110900665be85ff003100765b480b2803711ac001401980062df416b81068017001470880011ba6002c0f18103078d004e3208002801300945bc4005800a00244c98b728013000c04880050f42006400489110cde012429584670c01002600187a1122219bc02480190a5600c451086910d960184048846701d9001600c801316f200bc004899101c60014316800300262de400c8991023a17cc0d380e116f62dcc3c9852b042a000c0488b7d196601040be8272800b00145b9400980063bbc03a80910012366c6e982210faa379c216800b006600640098f6716f22df4010803916e61e4c2958d87003a076400780c50c72204c5fd8225078e00d44cd811708ce04745bd8f7b0be60984259801b13362864314401b9d3e14343ba801b179e3c9c05188531d66008c3398444806b3bbc78183b30bfa000c019803f169a031477780910032004c5bc84670a1a3c9c01a844502a200f40fb8673148a3a7c48c821307c501061f18962805f01d4017403f813a000a01ecf670a5a2de41c1856d01de28d4244805b1d660bca01ccb73000b000c0048cb1006204f42338a21113201040198019002600145bc402180060024019801900262de401c80210032309c5b940219dde01d46e982210faa379c216800b0032004c5bc8d031502204c5fd82250bb60f1c04c80d7008a000c23380750122006444c81610c0228842168dd304421f546f38d031502204c5fd85db0132004c7b38b79007a266c08b8f7b1e4e18a42968e9f007e000c7938a351706010c0b58b7300e600843e0404596f6045c2b68f2701dd00e6658803111322884233813d0082))) (q (q (ReplayFast.packedGroup 4 0xc00389a316fa00145bb82d70e660b241828b730852076a004c007000a2ddc7938009072a1af2004c00316fa00145bb82d70e660032003c00714422782003c003000a2ddc0008dd3000e26445be88ad1a2e201c0eb86c513360ecc7938eef1e06277c70887d517a208944838e9f10b617f4004800b1b0e15b40db80628017000c002899116fa2ddc048807f05ae119c05f80ef14c6134c0ce82c900161bf2006c0031322266c1d98eef1e0600147088b770002374c5be88ad1a2e201c0eb87d517a21b1411283fb01aa0f1c2fe8de7085a3a7c05f801907062de4011872f16d20232005c03b01a1001e001800d122600145bb8001085a374c16b8e1101221a245be88ad000e345c6f38305100e1bc416481d702163c9c5e88225002a000c0028e1116ee00042168b7d1bce374c4568d17100e075c0858bd105ae001c18282c91e4e00342c4857f07f62dec7bc881301aa002c00889071d3e184c3ba80270e5e00da00aceb31486241c2338e9f16a600242698d87067206dc06a8853002e005445985810b0e17fc2978f7903c20e942fb81bd01b2185401381fd015e283a00ac003000a2ddc0008dd31c2222b468b83fb01aa0b5c23382c91bce007c269801517fe23f200ac003000a38445bb8001085a374c4568d17100e075c0858bd11d66) (ReplayFast.packedGroup 3 0x3bbc4cd807f05ae05bc5bc8f6709560034001800516ee00042168dd31bce1bc470888ad1a2e201c0eb87d517a208941e380d514dd0036047800313222df40028b7700fe0b5c000816f16f228ec7088dd3115a345c40381d70faa2f4477783ef1bce10b4233861316c6003406a813f0706176c6818e9f16d2003c65c819d0672043c3ac850502ca03ca008ca43017e2de47b384ab00520292006c1b71b0d002e001800516ee01fc00480c9000e26445be83ef00262de40078a63033900260018007000a2ddc5be800900162dec006807f001e298c0ce400d932202fc5bc400b8006001c5be800516ee0b5c3998f27001a)) (q (ReplayFast.packedGroup 1 0x379c3788e11000e26445be88ad1a2e201c0eb87d517a20894777899b00162dec7bc80110006002c7bc8b7b000a2ddc0048f2701920004003899116fa) (ReplayFast.packedGroup 0 0x1800516ee3c9c000842d1ba6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40804000800800000408000840000000000000004a0200000a4100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40804000800800000408000840000000000000004a0200000a4100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40804000800800000408000840000000000000004a0200000a4100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 55, 77, 85, 87, 90, 154, 159, 175, 182, 207, 219, 234, 243, 250] 0x40804000800800000408000840000000000000004a0200000a4100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j8.mp hpred)
